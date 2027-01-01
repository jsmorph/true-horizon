#include "Backend.h"
#include <cassert>
#include <cstdio>
#include <cstring>

using namespace chooserShadow;

int main(int argc, char** argv) {
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "capture byte order");
  assert(argc == 2);
  FILE* file = fopen(argv[1], "rb");
  assert(file);
  Wasm reference;
  assert(reference.begin());
#ifdef WITH_NATIVE
  Native candidate;
  assert(candidate.begin());
#endif
  uint64_t in[maxArgs]{}, out[maxResults]{}, js[maxResults]{};
  unsigned counts[operationCount]{};
  unsigned total = 0;
  uint32_t op;
  // A failed call cannot consume a stale result or change the output buffer.
  assert(!reference.invoke(operationCount,in,0,out,0));
  assert(!reference.invoke(0,in,signatures[0].args+1,out,signatures[0].results));
  assert(!reference.invoke(0,in,signatures[0].args,out,0));
  while (true) {
    size_t bytes = fread(&op, 1, sizeof op, file);
    if (!bytes && feof(file)) break;
    assert(bytes == sizeof op && op < operationCount);
    const auto& sig = signatures[op];
    assert(fread(in, 8, sig.args, file) == sig.args);
    assert(fread(js, 8, sig.results, file) == sig.results);
    ++counts[op];
    ++total;
    if (!reference.invoke(op, in, sig.args, out, sig.results) ||
        memcmp(out, js, sig.results*8)) {
      fprintf(stderr, "WAMR mismatch at %s.%s #%u\n", moduleNames[sig.module], sig.name, counts[op]);
      return 1;
    }
#ifdef WITH_NATIVE
    uint64_t actual[maxResults]{};
    if (!candidate.invoke(op, in, sig.args, actual, sig.results) ||
        memcmp(actual, out, sig.results*8)) {
      fprintf(stderr, "Native mismatch at %s.%s #%u\n", moduleNames[sig.module], sig.name, counts[op]);
      return 1;
    }
#endif
  }
  fclose(file);
  unsigned missing = 0;
  for (unsigned i=0; i<operationCount; ++i) {
    if (!counts[i]) {
      const auto& sig = signatures[i];
      fprintf(stderr, "No cases for %s.%s\n", moduleNames[sig.module], sig.name);
      ++missing;
    }
  }
  printf("%u calls over %u/%u exports in %u modules, WAMR pool peak %u bytes\n",
         total, operationCount-missing, operationCount, moduleCount, reference.peakPoolBytes());
  reference.end();
  assert(!reference.invoke(0,in,signatures[0].args,out,signatures[0].results));
  return missing ? 1 : 0;
}
