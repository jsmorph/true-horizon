Pair glide_pace(U now,U at,U last,U current) {
  U dt = last ? std::clamp(now-at,200u,5000u) : 3000;
  return record("pace",{now,at,last,current},dt,last ? last : current);
}

// Exercise the same C++ entry used by the panel. Persist all eight state
// words across frames. Capture the call before any output device action.
struct TestWatch : staged::Watch {
  U clock = 0, pending = 0, age = 0, reported[2048]{};
  staged::Event update(float spare,float secondsToGo,uint16_t id,float alternative,
                       U time,uint16_t& candidate,U code=0,U otherCode=0) {
    margin = code ? code : lo(bounds(spare,2000,zero));
    airport = id;
    other = otherCode ? otherCode : id==65535 ? 0 : lo(bounds(alternative,2000,zero));
    now = time;
    seconds = hi(bounds(std::clamp(secondsToGo,0.f,240.f),1));
    return observe(*this,candidate);
  }
  staged::Event observe(staged::Watch& packet,uint16_t& candidate) {
    static staged::Panel panel;
    const U time = packet.now;
    dwell::receiver = nullptr;
    const staged::Watch before = packet;
    horizon_notify(panel,packet);
    std::printf("notify %u %u",unsigned(dwell::choice),unsigned(dwell::event));
    for (const staged::Watch& w : {before,packet}) {
      for (U x : {w.now,w.margin,w.airport,w.other,w.seconds,w.at,w.last,w.smooth,w.rate,
                  w.shortState,w.shortSince,w.shrinkState,w.shrinkSince}) std::printf(" %u",x);
    }
    U key = dwell::choice == 65535 ? 0 : dwell::choice + 1;
    U& bucket = reported[key >> 5];
    U mask = 1u << (key & 31);
    std::printf(" %u %u %u %u",clock,pending,age,bucket);
    uint64_t dt[1], y[3];
    assert(wasm.call<Op::phase_tick32>({clock,time},dt));
    assert(wasm.call<Op::better_betterDwell>({pending,age,dt[0],key,(bucket&mask)!=0,dwell::event==2},y));
    pending = U(y[0]);
    age = U(y[1]);
    clock = time;
    if (y[2]) bucket |= mask;
    std::printf(" %u %u %u %u\n",pending,age,bucket,y[2]==1 ? 3u : unsigned(dwell::event));
    assert(dwell::receiver == &panel && dwell::clock == time);
    candidate = dwell::choice;
    return dwell::event;
  }
};
// Deliberately use scalar control flow and wide intermediates in the oracles.
Pair glide_levels(U code,U value) {
  assert(1800000000 <= code && code <= 2400000000u && value <= 4800000);
  return record("levels",{code,value},(code-1800000000)/125,1800000000+value*125);
}
Pair glide_resolve(U along,U lateral) {
  int64_t a = int32_t(along), c = int32_t(lateral);
  assert(std::abs(a) <= 100000000 && std::abs(c) <= 100000000);
  U head = a < 0 ? (-a+9999)/10000 : 0;
  U tail = a > 0 ? a/10000 : 0;
  return record("resolve",{along,lateral},(head<<16)|tail,(std::abs(c)+9999)/10000);
}
Pair glide_thresholds(U m,U acquired) {
  return record("thresholds",{m,acquired},m >= (acquired ? 1600000u : 1601600u),m >= 1603200);
}
U glide_priority(U raw,U s,U l,U fav,U valid) {
  U a = raw+4000*fav, tier = 0;
  if (raw >= 1600000) tier = 1+12*std::min(3u,(a-1600000)/8000)+4*s+l;
  return record("priority",{raw,s,l,fav,valid},valid ? 1+tier*5000000+a : 0);
}
Pair glide_bestScan(U,U,U,U,U,U,U n,const U* keys) {
  U high = n ? *std::max_element(keys,keys+n) : 0;
  U index = high ? U(std::find(keys,keys+n,high)-keys)+1 : 0;
  std::printf("bestScan %u %u 0 0 0 0 0 0 %u",index,high,n);
  for (U i=0;i<n;++i) std::printf(" %u",keys[i]);
  std::puts("");
  return (Pair(high)<<32)|index;
}
Pair glide_settleChoice(U top,U mine,U best,U raw,U rival,U since,U now) {
  U picked = top, command = 0;
  if (top && mine && top != mine && !(raw < 1600000 && best >= 1600000)) {
    if (rival != top) command = 2;
    else if (now-since < 3000) command = 1;
    if (command) picked = mine;
  }
  // The reference uses a linear clock. Rebase this observation on the epoch.
  uint64_t ref[3];
  assert(wasm.settle({top,best >= 1600000 ? 1048576u : 0u,mine,raw >= 1600000 ? 1048576u : 0u,
                      rival,0,now-since},ref));
  assert(ref[0] == picked && ref[1] == (command ? top : 0));
  return record("settleChoice",{top,mine,best,raw,rival,since,now},picked,command);
}
Pair glide_hold(U state,U set,U clear,U on,U off,U since,U now) {
  glide::Held ref;
  ref.on = state >= 2;
  ref.timing = state%2;
  ref.since = since;
  bool rose = ref.update(set,clear,on,off,now);
  return record("hold",{state,set,clear,on,off,since,now},2*ref.on+ref.timing+4*rose,ref.since);
}
Pair glide_filterStep(U old,U last,U t,U m,U dt) {
  uint64_t s = std::min(dt,3000u);
  U filtered = (old*(3000-s)+m*s+(m > old ? 2999 : 0))/3000;
  int64_t decay = (int64_t(t)*(15000-dt)+65536ll*dt+7500)/15000;
  int64_t trend = (15*decay+4ll*m-4ll*last+7)/15;
  return record("filterStep",{old,last,t,m,dt},filtered,std::clamp<int64_t>(trend,0,131072));
}
Pair glide_projection(U m,U t,U sec,U active) {
  double margin = (int(m)-1600000)/16.;
  double rate = (int(t)-65536)/64.;
  double expected = margin+rate*sec;
  return record("projection",{m,t,sec,active},
                !active && margin >= 0 && rate < -1 && expected < 0,expected >= 300);
}
Pair glide_alert(U m,U a,U b) {
  return record("alert",{m,a,b},m < 1604800 || a >= 2 || b >= 2,a > 3 ? 2 : b > 3 ? 1 : 0);
}

void decisionCases() {
  for (U s : {0,1,2,3}) for (U set : {0,1}) for (U clear : {0,1})
    for (U dt : {0,2999,3000,3001,9999,10000,10001})
      glide_hold(s,set,clear,3000,10000,0xffffff00u,0xffffff00u+dt);
  for (U m : {0,1599999,1600000,1604799,1604800,4800000}) {
    for (U a : {0,1,2,3,6}) for (U b : {0,1,2,3,6}) glide_alert(m,a,b);
    for (U t : {0,65471,65472,65536,131072}) {
      for (U dt : {200,2999,3000,5000}) glide_filterStep(4800000-m,m/2,t,m,dt);
      for (U s : {0,240}) for (U h : {0,1}) glide_projection(m,t,s,h);
    }
  }
  for (U prior : {0,1,2}) for (U dt : {0,2999,3000,3001})
    glide_settleChoice(2,1,1600000,1600000,prior,0xfffffff0u,0xfffffff0u+dt);
  U a[] = {0,0,0,0};
  for (U n : {0,1,4}) assert(!glide_bestScan(0,0,0,0,0,0,n,a));
  a[1] = a[3] = UINT32_MAX;
  assert(lo(glide_bestScan(0,0,0,0,0,0,4,a)) == 2);
  // Check the actual WAMR policy, including short incumbents and exact bands.
  for (U i : {1599999,1600000,1603999,1604000,1607999,1608000,1624000})
    for (U j : {1599000,1600000,1616000,1624000}) for (U inc : {0,1,2}) {
      U x = glide_priority(i,0,3,inc==1,1), y = glide_priority(j,2,1,inc==2,1);
      uint64_t result;
      assert(wasm.offer({1,i-551424,0,3,2,j-551424,2,1,inc,0},result));
      assert((x>y) == (result==1));
    }
  glide_priority(4800000,2,3,1,1);
  glide_priority(1600000,0,0,0,0);
  // Locate two real table entries with equal runway ranks, using no flight data.
  uint16_t j = 1;
  while (j < navdata::airportCount &&
      (glide::surfaceRank(j)!=glide::surfaceRank(0) || glide::lengthRank(j)!=glide::lengthRank(0))) ++j;
  assert(j < navdata::airportCount);
  glide::Result old;
  staged::Result now;
  old.fieldCount = now.fieldCount = 2;
  for (U k=0;k<2;++k) {
    old.field[k].airport = now.field[k].airport = k ? j : 0;
    old.field[k].spare.ft = now.field[k].spare.ft = k ? 1 : -1;
  }
  staged::Panel panel;
  for (float m : {99.999f,100.f,0.f,-.001f,99.f,100.f,-99999.f,NAN}) {
    now.field[0].spare.ft = m;
    const bool expected = m >= (panel.reaches(0) ? 0 : 100);
    panel.noteReached(now);
    assert(panel.reaches(0) == expected);
  }
  now.field[0].spare.ft = -1;
  now.field[0].spare.code = zero-2000;
  now.field[1].spare.code = zero+2000;
  for (int a : {-100000000,-10001,-10000,-1,0,1,9999,10000,10001,100000000})
    for (int c : {-100000000,-1,0,1,100000000}) glide_resolve(a,c);
  for (U d : {0u,1u,124u,125u,199999999u,200000000u,600000000u})
    glide_levels(1800000000u+d,d/125);
  // A one-level negative input must be able to cross zero even at the
  // minimum time step. Conversely, recovery must cross the clear line.
  TestWatch boundary;
  uint16_t absent;
  boundary.update(0,10,staged::noAirport,0,0,absent,zero);
  U rises = 0;
  for (U i=1;i<=30;++i) {
    auto ev = boundary.update(-.0005f,10,staged::noAirport,0,i*200,absent,zero-1);
    if (ev == staged::OutOfReach) ++rises;
  }
  std::fprintf(stderr,"Repeated -1 tick from zero: %u short edges, filtered %.4f ft\n",
               rises,(int32_t(boundary.smooth)-1600000)/16.f);
  assert(rises == 1 && (int32_t(boundary.smooth)-1600000)/16.f < 0);
  boundary.smooth = boundary.last = 1603199;
  for (U i=31;i<=81;++i)
    boundary.update(200,10,staged::noAirport,0,i*200,absent,zero+400000);
  assert(boundary.shortState < 2 && boundary.smooth == 1603200);
  TestWatch exact;
  uint16_t id;
  exact.update(0,10,j,500,0,id,zero,zero+999999);
  assert(id == staged::noAirport);
  exact.update(0,10,j,500,1000,id,zero,zero+1000000);
  assert(id == j);
  for (U dt : {0u,199u,200u,2999u,3000u,4999u,5000u,5001u,UINT32_MAX}) {
    glide_pace(20,20-dt,1,123);
    glide_pace(20,20-dt,0,123);
  }
  assert(glide_eligible(1,2400000000u,2200000000u,1)==1);
  assert(glide_eligible(1,2400000000u,2200000001u,1)==65535);
  TestWatch alternate;
  for (U i=0;i<=16;++i) {
    U rival = i < 6 || i > 11 ? 0 : 32;
    alternate.update(0,60,rival,600,i*1000,id);
    assert(id == rival);
  }
  TestWatch wrap;
  for (U ms : {UINT32_MAX-999u,0u,1999u,2000u,7001u}) {
    auto event = wrap.update(-1,240,65534,500,ms,id);
    assert(event == (ms==2000 ? staged::OutOfReach : staged::Quiet));
    assert(id == 65534);
  }
  for (U margin : {1800000125u,2400000000u}) {
    TestWatch fresh;
    fresh.update(0,0,65534,0,0,id,margin,2400000000u);
    assert(fresh.last == (margin-1800000000)/125 && fresh.smooth == fresh.last);
    assert(fresh.rate == 65536);
  }
  glide::Chooser stock;
  staged::Chooser candidate;
  stock.airport = candidate.airport = 0;
  assert(stock.update(old,0)==0 && candidate.update(now,0)==1);
  assert(candidate.update(now,1,j)==0);
  std::fprintf(stderr,"Short incumbent -1 ft, reachable rival +1 ft: stock row 0, staged row 1\n");

  unsigned diffs = 0;
  for (int k=0;k<3;++k) {
    glide::Watch watch;
    TestWatch check;
    for (int i=0;i<40;++i) {
      float v = k == 0 ? -10.f : k == 1 ? 200.f-5*i : (i < 5 ? -.01f : 200.f);
      uint16_t other = 0;
      auto r = watch.update(v,120,glide::noAirport,0,i*1000);
      auto y = check.update(v,120,staged::noAirport,0,i*1000,other);
      assert(other == staged::noAirport);
      if (int(r) != int(y)) ++diffs;
      if (k==0) assert(int(y) == (i==3 ? 2 : 0));
    }
  }
  std::fprintf(stderr,"Stock/staged fallback event differences on 120 synthetic frames: %u\n",diffs);
}

// Exercise the compiled rank and chooser packet interfaces with deliberately
// different identifiers, slots, scores and incumbent/challenger positions.
void electionCases() {
  for (U n : {0,1,2,12}) for (U scenario = 0;scenario < 6;++scenario)
    for (U dt : {2999,3000,3001}) {
      Selection packet;
      auto& w = packet.w;
      U keys[12] = {};
      const U since = scenario == 5 ? 100u : 0xfffffff0u;
      w[0] = n;
      w[1] = n > 1 && scenario >= 2 ? 1 : 0;
      w[2] = scenario >= 3 ? n : 0;
      w[3] = since;
      w[4] = since+dt;
      for (U j=0;j<=12;++j) w[18+j] = 65535;
      for (U j=1;j<=n;++j) {
        if (!scenario || (scenario >= 2 && j != 1 && j != n)) continue;
        const U code = scenario == 1 ? 1800000000u :
          j == n ? 2400000000u : scenario == 4 ? 1999999999u : 2000000124u;
        U r[6] = {code,scenario==1 ? 0u : j%3,scenario==1 ? 0u : j%4,U(j == w[1])};
        horizon_rank(r);
        assert(r[4] == (code-1800000000u)/125);
        std::printf("rank");
        for (U a : r) std::printf(" %u",a);
        std::puts("");
        w[5+j] = r[4];
        w[36+j] = code;
        keys[j-1] = r[5];
        w[18+j] = j == 1 ? 0 : 65534-j;
      }
      packet.watch.margin = 0x12345678;
      horizon_choose(packet,n ? keys : nullptr);
      const auto& sent = packet.watch;
      bool pass = w[5+w[32]] >= 1600000;
      assert(sent.now == w[4] && sent.margin == 0x12345678);
      assert(sent.airport == (pass ? w[34] : 65535) && sent.other == (pass ? w[36+w[32]] : 0));
      const U best = !scenario || !n ? 0 : scenario == 1 ? 1 : n;
      const bool held = n > 1 && (scenario == 2 ||
        ((scenario == 3 || scenario == 5) && dt < 3000));
      assert(w[31] == best && w[32] == (held ? 1 : best));
      assert(w[33] == (held ? (scenario == 2 ? 2u : 1u) : 0u));
      assert(w[34] == (held ? 0u : w[18+best]) && w[35] == w[18+best]);
      std::printf("choose");
      for (U a : w) std::printf(" %u",a);
      for (U a : {sent.now,sent.margin,sent.airport,sent.other}) std::printf(" %u",a);
      for (U j=0;j<n;++j) std::printf(" %u",keys[j]);
      std::puts("");
    }
}
