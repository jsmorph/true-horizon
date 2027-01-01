#include "Backend.h"
#include "Shadow.h"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>

using namespace chooserShadow;
using Clock = std::chrono::steady_clock;

template<class F>
void measure(const char* name, F run) {
  constexpr unsigned samples = 20000;
  std::vector<long long> ns(samples);
  unsigned sum = 0;
  for (unsigned n = 0; n < samples + 500; ++n) {
    auto start = Clock::now();
    sum += run(n);
    auto elapsed = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start);
    if (n >= 500) ns[n-500] = elapsed.count();
  }
  std::sort(ns.begin(), ns.end());
  printf("%-12s median %6lld ns, p99 %6lld ns (checksum %u)\n",
         name, ns[samples/2], ns[samples*99/100], sum);
}

template<class Engine>
void bench(const char* label, Engine& engine, const glide::Result& r) {
  History h;
  measure(label, [&](unsigned n) {
    auto d = step(engine, h, r, n*250);
    assert(d.status == Status::ok && d.index >= 0);
    return d.index;
  });
}

int main() {
  Wasm wasm;
  Native native;
  assert(native.begin() && wasm.begin());
  glide::Result r{};
  r.valid = true;
  r.fieldCount = glide::fieldCapacity;
  for (int i = 0; i < r.fieldCount; ++i) {
    r.field[i].airport = i;
    r.field[i].spare.ft = 500 + 11*i;
  }
  printf("Desktop, one full %d-field update, 20000 warm samples\n", r.fieldCount);
  glide::Chooser stock;
  measure("Horizon", [&](unsigned n) { return stock.update(r, n*250); });
  bench("WAMR", wasm, r);
  bench("Generated C", native, r);
  wasm.end();
}
