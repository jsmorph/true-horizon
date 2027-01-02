// Desktop substitute for the panel-only asm-goto dispatcher, not VGC.
// The existing observe() compares this state with WAMR on every invocation.
void dispatch(glide::Panel& p, uint32_t now, uint16_t airport, glide::Event fallback) {
  using namespace glide;
  words.airport=airport;
  words.now=now;
  words.event=fallback;
  const uint16_t key=uint16_t(airport+1);
  const uint32_t mask=uint32_t(1)<<(key&31);
  if (!key || (words.reported[key>>5]&mask)) {
    words.pending=words.age=0;
  } else if (fallback==OutOfReach) {
    words.reported[key>>5]|=mask;
    words.pending=words.age=0;
  } else if (words.pending!=key) {
    words.pending=key;
    words.age=0;
  } else {
    const uint64_t age=uint64_t(words.age)+uint32_t(now-words.previous);
    if (age>=5000) {
      words.event=Better;
      words.reported[key>>5]|=mask;
      words.pending=words.age=0;
    } else words.age=uint32_t(age);
  }
  words.previous=now;
  observe(now,airport,fallback,Event(words.event));
  switch (words.event) {
  case Quiet: return;
  case Shrinking: glideSay("Margin shrinking",true); return;
  case OutOfReach:
    glideSay(p.another ? fmt("%s out of reach " DOT " %s is in reach",p.to.ident,airportIdent(p.other.airport))
                       : fmt("%s out of reach",p.to.ident),true); return;
  case Better:
    glideSay(fmt("%s is the better field " DOT " %s",airportIdent(p.other.airport),spareWords(p.other.spare.ft)),false); return;
  default: abort();
  }
}
} // namespace dwell
