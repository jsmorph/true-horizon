#include "Backend.h"
#include "Psram.h"
#include "wasm_export.h"
#include <stdlib.h>
#include <string.h>

namespace chooserShadow {
namespace {
#include "Images.inc"
// WAMR owns process-global state. Every module has a private writable image,
// instance and execution stack. Keep all allocations out of the frame loop.
constexpr uint32_t poolSize = (128 + (moduleCount-1)*32) * 1024, stackSize = 8192;
void* pool;
bool ready;
wasm_function_inst_t functions[operationCount];

struct Instance {
  uint8_t* image;
  wasm_module_t module;
  wasm_module_inst_t instance;
  wasm_exec_env_t env;

  bool load(const uint8_t* bytes, uint32_t size) {
    image = static_cast<uint8_t*>(wasm_runtime_malloc(size));
    if (!image) return false;
    memcpy(image, bytes, size);
    char error[160]{};
    module = wasm_runtime_load(image, size, error, sizeof error);
    if (module) instance = wasm_runtime_instantiate(module, stackSize, 0, error, sizeof error);
    if (instance) env = wasm_runtime_create_exec_env(instance, stackSize);
    return env != nullptr;
  }

  wasm_function_inst_t lookup(const Signature& sig) const {
    auto fn = wasm_runtime_lookup_function(instance, sig.name);
    if (!fn || wasm_func_get_param_count(fn, instance) != sig.args ||
        wasm_func_get_result_count(fn, instance) != sig.results) return nullptr;
    wasm_valkind_t types[maxArgs > maxResults ? maxArgs : maxResults];
    wasm_func_get_param_types(fn, instance, types);
    for (unsigned i = 0; i < sig.args; ++i) if (types[i] != WASM_I64) return nullptr;
    wasm_func_get_result_types(fn, instance, types);
    for (unsigned i = 0; i < sig.results; ++i) if (types[i] != WASM_I64) return nullptr;
    return fn;
  }

  void release() {
    if (env) wasm_runtime_destroy_exec_env(env);
    if (instance) wasm_runtime_deinstantiate(instance);
    if (module) wasm_runtime_unload(module);
    if (image) wasm_runtime_free(image);
    *this = {};
  }
};
Instance modules[moduleCount];
}  // namespace

bool Wasm::begin() {
  if (pool) return ready;
  pool = psram::take(poolSize);
  if (!pool) return false;
  RuntimeInitArgs args{};
  args.mem_alloc_type = Alloc_With_Pool;
  args.mem_alloc_option.pool = {pool, poolSize};
  if (!wasm_runtime_full_init(&args)) {
    free(pool);
    pool = nullptr;
    return false;
  }
  for (unsigned i = 0; i < moduleCount; ++i) {
    if (!modules[i].load(images[i].data, images[i].size)) {
      end();
      return false;
    }
  }
  for (unsigned i = 0; i < operationCount; ++i) {
    const auto& sig = signatures[i];
    functions[i] = modules[sig.module].lookup(sig);
    if (!functions[i]) {
      end();
      return false;
    }
  }
  return ready = true;
}

void Wasm::end() {
  if (!pool) return;
  ready = false;
  for (auto& m : modules) m.release();
  wasm_runtime_destroy();
  free(pool);
  pool = nullptr;
}

bool Wasm::execute(unsigned op, const uint64_t* in, uint64_t* out) {
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "WAMR cell order");
  if (!ready) return false;
  const auto& sig = signatures[op];
  alignas(8) uint32_t cells[2 * (maxArgs > maxResults ? maxArgs : maxResults)];
  memcpy(cells, in, sig.args * sizeof(uint64_t));
  if (!wasm_runtime_call_wasm(modules[sig.module].env, functions[op], 2*sig.args, cells)) {
    ready = false;
    return false;
  }
  memcpy(out, cells, sig.results * sizeof(uint64_t));
  return true;
}

uint32_t Wasm::peakPoolBytes() {
  mem_alloc_info_t info{};
  return ready && wasm_runtime_get_mem_alloc_info(&info) ? info.highmark_size : 0;
}
}  // namespace chooserShadow
