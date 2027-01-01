#pragma once
// Included inside the staged glide namespace after Result. The P4 entries
// are in Transfer.S. Desktop code is an independent executable specification.
static_assert(sizeof(Field) == 40 && offsetof(Field,airport) == 0 &&
              offsetof(Field,spare)+offsetof(Spare,code) == 24 &&
              offsetof(Field,surface) == 32 && offsetof(Field,length) == 36);
static_assert(offsetof(Result,field) == offsetof(Result,fieldCount)+4);
static_assert(offsetof(glideKernel::Selection,keys) == 248 &&
              offsetof(glideKernel::Selection,watch) == 196 &&
              offsetof(glideKernel::Watch,margin) == 4 && offsetof(glideKernel::Watch,seconds) == 16);

#ifdef __riscv
extern "C" {
uint32_t horizon_publish(uint32_t*,uint32_t);
uint32_t horizon_take(uint32_t*,uint32_t);
void horizon_fill(glideKernel::Selection*,const int*,uint32_t,uint32_t,uint32_t,uint32_t,uint32_t);
uint32_t horizon_target(glideKernel::Watch*,const Field*,uint32_t);
}
#else
inline uint32_t horizon_publish(uint32_t* middle, uint32_t owner) {
  return __atomic_exchange_n(middle,owner | 4u,__ATOMIC_ACQ_REL) & 3u;
}
inline uint32_t horizon_take(uint32_t* middle, uint32_t owner) {
  if (!(__atomic_load_n(middle,__ATOMIC_RELAXED) & 4u)) return 0;
  return __atomic_exchange_n(middle,owner,__ATOMIC_ACQ_REL);
}
inline uint32_t horizon_target(glideKernel::Watch* w,const Field* f,uint32_t seconds) {
  const uint32_t code = f->spare.code;
  bool ok = code >= 1800000125u && code <= 2400000000u && seconds <= 240;
  w->margin = ok ? code : 0;
  w->seconds = ok ? seconds : 0;
  return ok;
}
inline void horizon_fill(glideKernel::Selection* packet,const Result& r,uint32_t except,
                         uint32_t incumbent,uint32_t rival,uint32_t since,uint32_t now) {
  auto& w = packet->w;
  w[0] = unsigned(r.fieldCount) <= 12 ? r.fieldCount : 0;
  w[1] = w[2] = w[5] = w[36] = 0;
  w[18] = noAirport;
  w[3] = since;
  w[4] = now;
  for (unsigned j = 1; j <= w[0]; ++j) {
    const Field& f = r.field[j-1];
    uint32_t m = f.spare.code;
    w[5+j] = w[36+j] = packet->keys[j-1] = 0;
    w[18+j] = noAirport;
    if (f.airport >= noAirport || f.airport == except || m <= 1820000000u ||
        m > 2400000000u || f.surface > 2 || f.length > 3) continue;
    uint32_t rank[6] = {m,f.surface,f.length,uint32_t(f.airport == incumbent)};
    glideKernel::horizon_rank(rank);
    w[5+j] = rank[4];
    w[18+j] = f.airport;
    w[36+j] = m;
    packet->keys[j-1] = rank[5];
    if (f.airport == incumbent) w[1] = j;
    if (f.airport == rival) w[2] = j;
  }
}
#endif
inline void prepareSelection(glideKernel::Selection& packet,const Result& r,uint32_t except,
                             uint32_t incumbent,uint32_t rival,uint32_t since,uint32_t now) {
#ifdef __riscv
  horizon_fill(&packet,&r.fieldCount,except,incumbent,rival,since,now);
#else
  horizon_fill(&packet,r,except,incumbent,rival,since,now);
#endif
}
