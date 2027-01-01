// One synthetic track and three fields. Emit the actual packets in order
// so a second checker can compare producer and consumer memory, including
// a skipped middle row. The watch and dispatch history persist across calls.
void joinedCases() {
  TestWatch watch;
  Selection packet;
  U prior = 0, since = 0, mine = 0;
  for (U frame = 0;frame < 16;++frame) {
    U now = 0xfffff000u+frame*1000;
    U plane[15] = {binary32(5.f),binary32(2.f),binary32(1.f),binary32(0.f),
      binary32(90.f),binary32(10.f),binary32(3500.f),binary32(300.f),binary32(5.f),
      binary32(90.f),1};
    horizon_flight(plane);
    assert(plane[12] > 0);
    std::printf("flight");
    for (U x : plane) std::printf(" %u",x);
    std::puts("");
    auto& ballot = packet.w;
    for (U& word : ballot) word = 0;
    ballot[0] = 3;
    ballot[1] = mine;
    ballot[2] = prior;
    ballot[3] = since;
    ballot[4] = now;
    for (U j=0;j<=12;++j) ballot[18+j] = 65535;
    U keys[3] = {}, scores[4] = {};
    // Initially both challengers are short. Then slot 3 becomes reachable.
    // With both reachable a better slot 1 must wait for its rival timer.
    const U ground[] = {6553600+240000,6553600+(frame<8 ? 230000u : 1000u),
                        0,6553600+(frame<2 ? 250000u : 100000u)};
    for (U slot : {0,1,3}) {
      U samples[] = {6553600,6553600+slot*10000};
      // Exact integer tie at arrival and the second sample. The rational
      // loss rate makes the sample limiting instead of the destination.
      if (!slot) samples[1] = ground[0]+57700;
      U f[9] = {plane[11],plane[12],plane[14],1000,2750,3000,ground[slot]};
      horizon_field(f,samples);
      assert(f[7] >= 1800000125 && f[7] <= 2400000000u);
      std::printf("field");
      for (U x : f) std::printf(" %u",x);
      for (U x : samples) std::printf(" %u",x);
      std::puts("");
      scores[slot] = f[7];
      if (!slot) continue;
      U rank[6] = {f[7],2,3,U(mine==slot)};
      horizon_rank(rank);
      std::printf("rank");
      for (U x : rank) std::printf(" %u",x);
      std::puts("");
      keys[slot-1] = rank[5];
      ballot[5+slot] = rank[4];
      ballot[36+slot] = scores[slot];
      ballot[18+slot] = slot == 1 ? 0 : 412;
    }
    horizon_choose(packet,keys);
    const auto& sent = packet.watch;
    std::printf("choose");
    for (U x : ballot) std::printf(" %u",x);
    for (U x : {sent.now,sent.margin,sent.airport,sent.other}) std::printf(" %u",x);
    for (U x : keys) std::printf(" %u",x);
    std::puts("");
    mine = ballot[32];
    prior = ballot[33] ? ballot[31] : 0;
    if (ballot[33] == 2) since = now;
    assert(mine == (frame < 2 || frame >= 11 ? 1u : 3u));
    bool reachable = feet(scores[mine]) >= 0;
    uint16_t choice;
    assert(sent.airport == (reachable ? ballot[34] : staged::noAirport));
    assert(sent.other == (reachable ? scores[mine] : 0));
    packet.watch.margin = scores[0];
    packet.watch.seconds = 45;
    watch.observe(packet.watch,choice);
    assert(choice == staged::noAirport || (reachable && choice == ballot[34]));
  }
}
