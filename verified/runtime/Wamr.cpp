#include "Backend.h"
#include "ChooserBytes.h"
#include "wasm_export.h"
#include <stdlib.h>
#include <string.h>

namespace chooserShadow {
namespace {
// WAMR owns process-global state. Only the panel task may use this instance.
constexpr uint32_t poolSize = 128 * 1024, stackSize = 8192;
void* pool;
alignas(8) uint8_t image[sizeof chooserBytes];  // WAMR may rewrite its input.
wasm_module_t module;
wasm_module_inst_t instance;
wasm_exec_env_t env;
wasm_function_inst_t offerFn, settleFn;
bool ready;

wasm_function_inst_t lookup(const char* name, unsigned args, unsigned results) {
  auto fn = wasm_runtime_lookup_function(instance, name);
  if (!fn || wasm_func_get_param_count(fn, instance) != args ||
      wasm_func_get_result_count(fn, instance) != results) return nullptr;
  wasm_valkind_t types[10];
  wasm_func_get_param_types(fn, instance, types);
  for (unsigned i = 0; i < args; ++i) if (types[i] != WASM_I64) return nullptr;
  wasm_func_get_result_types(fn, instance, types);
  for (unsigned i = 0; i < results; ++i) if (types[i] != WASM_I64) return nullptr;
  return fn;
}

bool call(wasm_function_inst_t fn, const uint64_t* in, unsigned args,
          uint64_t* out, unsigned results) {
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "WAMR cell order");
  if (!ready) return false;
  alignas(8) uint32_t cells[20];
  memcpy(cells, in, args * sizeof(uint64_t));
  if (!wasm_runtime_call_wasm(env, fn, 2 * args, cells)) {
    ready = false;  // Latch a trap until explicit teardown.
    return false;
  }
  memcpy(out, cells, results * sizeof(uint64_t));
  return true;
}
}  // namespace

bool Wasm::begin() {
  if (pool) return ready;
  pool = malloc(poolSize);
  if (!pool) return false;
  RuntimeInitArgs args{};
  args.mem_alloc_type = Alloc_With_Pool;
  args.mem_alloc_option.pool = {pool, poolSize};
  if (!wasm_runtime_full_init(&args)) {
    free(pool);
    pool = nullptr;
    return false;
  }
  char error[160]{};
  memcpy(image, chooserBytes, sizeof image);
  module = wasm_runtime_load(image, sizeof image, error, sizeof error);
  if (module) instance = wasm_runtime_instantiate(module, stackSize, 0, error, sizeof error);
  if (instance) env = wasm_runtime_create_exec_env(instance, stackSize);
  if (env) {
    offerFn = lookup("offer", 10, 1);
    settleFn = lookup("settle", 7, 3);
    ready = offerFn && settleFn;
  }
  if (!ready) end();
  return ready;
}

void Wasm::end() {
  if (!pool) return;
  ready = false;
  if (env) wasm_runtime_destroy_exec_env(env);
  if (instance) wasm_runtime_deinstantiate(instance);
  if (module) wasm_runtime_unload(module);
  wasm_runtime_destroy();
  env = nullptr;
  instance = nullptr;
  module = nullptr;
  offerFn = settleFn = nullptr;
  free(pool);
  pool = nullptr;
}

bool Wasm::offer(const uint64_t (&in)[10], uint64_t& out) {
  return call(offerFn, in, 10, &out, 1);
}

bool Wasm::settle(const uint64_t (&in)[7], uint64_t (&out)[3]) {
  return call(settleFn, in, 7, out, 3);
}

uint32_t Wasm::peakPoolBytes() {
  mem_alloc_info_t info{};
  return ready && wasm_runtime_get_mem_alloc_info(&info) ? info.highmark_size : 0;
}
}  // namespace chooserShadow
