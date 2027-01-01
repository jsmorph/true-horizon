#pragma once
#include "Catalog.h"
#include <stddef.h>

extern "C" {
bool shadow_init(void);
bool shadow_invoke(unsigned op, const uint64_t* in, uint64_t* out);
}

namespace chooserShadow {
// Single caller. Both backends take complete 64-bit words in export order.
template<class Engine>
struct Dispatch {
  bool invoke(unsigned op, const uint64_t* in, size_t n, uint64_t* out, size_t r) {
    if (op >= operationCount || !in || !out ||
        n != signatures[op].args || r != signatures[op].results) return false;
    return static_cast<Engine*>(this)->execute(op, in, out);
  }

  template<Op op>
  bool call(const uint64_t (&in)[signatures[unsigned(op)].args],
            uint64_t (&out)[signatures[unsigned(op)].results]) {
    return static_cast<Engine*>(this)->execute(unsigned(op), in, out);
  }

  bool offer(const uint64_t (&in)[10], uint64_t& out) {
    return invoke(unsigned(Op::chooser_offer), in, 10, &out, 1);
  }
  bool settle(const uint64_t (&in)[7], uint64_t (&out)[3]) {
    return call<Op::chooser_settle>(in, out);
  }
};

struct Wasm : Dispatch<Wasm> {
  bool begin();
  uint32_t peakPoolBytes();
  void end();
private:
  friend struct Dispatch<Wasm>;
  bool execute(unsigned op, const uint64_t* in, uint64_t* out);
};

struct Native : Dispatch<Native> {
  bool begin() { return ready = shadow_init(); }
  void end() { ready = false; }
private:
  friend struct Dispatch<Native>;
  bool ready = false;
  bool execute(unsigned op, const uint64_t* in, uint64_t* out) {
    return ready && (ready = shadow_invoke(op, in, out));
  }
};

// Run the candidate against exactly the same words, publishing only an
// agreeing WAMR result. A fault latches until explicit reinitialization.
struct Paired : Dispatch<Paired> {
  bool begin() {
    if (reference.begin() && candidate.begin()) return ready = true;
    end();
    return false;
  }
  void end() {
    ready = false;
    candidate.end();
    reference.end();
  }
private:
  friend struct Dispatch<Paired>;
  Wasm reference;
  Native candidate;
  bool ready = false;
  bool execute(unsigned op, const uint64_t* in, uint64_t* out) {
    if (!ready) return false;
    const auto& s = signatures[op];
    uint64_t expected[maxResults], actual[maxResults];
    if (!reference.invoke(op, in, s.args, expected, s.results) ||
        !candidate.invoke(op, in, s.args, actual, s.results)) return ready = false;
    for (unsigned i=0; i<s.results; ++i)
      if (expected[i] != actual[i]) return ready = false;
    for (unsigned i=0; i<s.results; ++i) out[i] = expected[i];
    return true;
  }
};
}  // namespace chooserShadow
