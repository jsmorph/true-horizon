#pragma once

// Every word between this entry and the dispatch call is checked after
// linking. Do not let the compiler substitute copies in the callers.
#ifdef __riscv
#define GLIDE_LINKED __attribute__((noipa, aligned(4), optimize("O2","no-optimize-sibling-calls"), target("arch=rv32imaf_zicsr_zifencei")))
#else
#define GLIDE_LINKED
#endif
extern "C" GLIDE_LINKED void horizon_notify(glide::Panel& panel, glide::Watch& w) {
  using namespace glideKernel;
  const U now = w.now;
  const U current = U(glide_levels(w.margin,0));
  const Pair timing = glide_pace(now,w.at,w.last,current);
  const Pair value = glide_filterStep(w.smooth,U(timing >> 32),w.rate,current,U(timing));
  const U m = U(value);
  w.smooth = m;
  w.rate = U(value >> 32);
  w.last = current;
  w.at = now;
  const Pair gates = glide_thresholds(m,1);
  const Pair sh = glide_hold(w.shortState,1-U(gates),U(gates >> 32),3000,10000,w.shortSince,now);
  w.shortState = U(sh)&3;
  w.shortSince = U(sh >> 32);
  const Pair forecast = glide_projection(m,U(value >> 32),w.seconds,(U(sh)>>1)&1);
  const Pair sr = glide_hold(w.shrinkState,U(forecast),U(forecast >> 32),8000,20000,w.shrinkSince,now);
  w.shrinkState = U(sr)&3;
  w.shrinkSince = U(sr >> 32);
  const Pair event = glide_alert(m,U(sh)&6,U(sr)&6);
  const U filtered = U(glide_levels(zero,m) >> 32);
  const U airport = glide_eligible(w.airport,w.other,filtered,U(event));
  dwell::dispatch(panel,now,uint16_t(airport),glide::Event(U(event >> 32)));
}
#undef GLIDE_LINKED
