#pragma once
// Simulation profile. The panel records receive time, not acquisition time.
// In shadow mode the worker still gets the normal unfiltered request.
namespace vsimHeight {
struct Ticket {
  VsimReceipt receipt{};
  uint32_t epoch=0, received=0;
  float ft=0;
};
struct Monitor {
  Vsim state{};
  Ticket latest{};
  uint32_t packet=0, serial=0, session=0, evidence=0;
  bool simulation=false, submit=false, usable=false;
  void put(int i, uint64_t t) {
    state.w[i]=uint32_t(t);
    state.w[i+1]=uint32_t(t>>32);
  }
  bool call(uint32_t kind, uint64_t now, uint32_t live) {
    auto w=state.w;
    w[VSIM_KIND]=kind;
    w[VSIM_EVENT]=++serial;
    put(VSIM_NOW,now);
    w[VSIM_CLOCK_OK]=1;  // Monotone within a single panel millis era.
    w[VSIM_EVIDENCE]=live;
    return vsim_step(&state)==1;
  }
  bool use(const Ticket& t, float ft, uint64_t now, uint32_t live) {
    static_assert(sizeof(VsimReceipt)==28);
    memcpy(&state.w[VSIM_RECEIPT],&t.receipt,sizeof t.receipt);
    return call(VSIM_USE,now,live) && t.ft==ft && isfinite(ft);
  }
  void observe(bool sim, uint32_t seq, uint32_t epoch, uint32_t received,
               float ft, uint32_t live, uint64_t now) {
    if (!session) {
      simulation=sim;
      session=sim?1:2;
      state.w[VSIM_BINDING]=session;
      vsim_init(&state);
    }
    // Mode changes, counter regression and conflicting copies require
    // a restart. No implicit rebinding while workers may still return.
    if (simulation!=sim || seq<packet || (seq && seq==packet &&
        (epoch!=latest.epoch || received!=latest.received ||
         (ft!=latest.ft && !(isnan(ft) && isnan(latest.ft))))))
      state.w[VSIM_BINDING]=0;
    evidence=live;
    if (seq!=packet) {
      packet=seq;
      latest={{},epoch,received,ft};
      auto w=state.w;
      w[VSIM_SEQ]=seq;
      uint64_t t=uint64_t(received)*1000;
      put(VSIM_LO,t);
      put(VSIM_HI,t);
      put(VSIM_ARRIVAL,t);
      put(VSIM_UNTIL,t+1500000);
      if (call(VSIM_SAMPLE,now,live))
        latest.receipt={session,w[VSIM_GENERATION],seq,{w[4],w[5]},{w[11],w[12]}};
    } else call(VSIM_TICK,now,live);
    submit=use(latest,ft,now,live);
  }
};
inline Monitor monitor;
} // namespace vsimHeight
