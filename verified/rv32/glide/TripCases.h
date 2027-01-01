// One synthetic track and three fields. Emit the actual packets in order
// so a second checker can compare producer and consumer memory, including
// a skipped middle row. The watch and dispatch history persist across calls.
void joinedCases() {
  TestWatch watch;
  Selection packet;
  staged::Result data[3];
  U middle = 2, back = 0, front = 1;
  U prior = 0, since = 0, mine = 0;
  for (U frame = 0;frame < 16;++frame) {
    // From the change at frame 11, observe at 4,999 ms, then at 5,000
    // and once again with the same eligible airport and the bit already set.
    U now = 0xfffff000u+(frame == 13 ? 15999u : frame >= 14 ? (frame+2)*1000 : frame*1000);
    U plane[21] = {binary32(5.f),binary32(2.f),binary32(1.f),binary32(0.f),
      binary32(90.f),binary32(10.f),binary32(3500.f),binary32(300.f),binary32(5.f),
      binary32(90.f),1};
    horizon_flight(plane);
    assert(plane[13] > 0);
    std::printf("flight");
    for (U j=0;j<15;++j) std::printf(" %u",plane[j]);
    std::puts("");
    // Consume the flight output in place for the radial and then each field.
    U* ray = plane+12;
    ray[3] = 5000;
    ray[4] = glide_horizonEnd(ray[0],ray[1]);
    // A cell crosses both a tile row and the longitude seam. Use its
    // four actual output addresses to obtain the peak passed to the ray.
    U gridWords[18] = {256,1024,binary32(-.5f),binary32(-.5f),1024};
    horizon_grid(gridWords);
    assert(gridWords[5] == 255);
    std::printf("grid");
    for (U w : gridWords) std::printf(" %u",w);
    std::puts("");
    U corners[4] = {};
    for (U i=0;i<4;++i) {
      U* location = gridWords+6+3*i;
      U row = location[0]*256 + location[2]/256;
      U col = location[1]*256 + location[2]%256;
      assert(row == 255+i/2 && col == (i%2 ? 0u : 1023u));
      corners[i] = 32765+2*(row-255)+(col==0);
    }
    U sample = U(glide_peak(corners[0],corners[1],corners[2],corners[3]));
    assert(sample == 6553600);
    assert(glide_plan(ray[4],ray[3],ray[1]) == 1);
    horizon_ray(ray,&sample);
    assert(ray[5] == 5000);
    std::printf("ray");
    for (U j=0;j<6;++j) std::printf(" %u",ray[j]);
    std::printf(" %u\n",sample);
    auto& ballot = packet.w;
    for (U& word : ballot) word = 0xf1234567;
    for (U& word : packet.keys) word = 0xf1234567;
    auto& write = data[back];
    write.fieldCount = 3;
    write.field[1].airport = 102;
    write.field[1].spare.code = 2300000000; // valid score, explicitly excluded
    const auto id = [](U slot) { return slot == 1 ? 0u : slot == 3 ? 412u : 65535u; };
    U raw[3] = {};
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
      U* f = plane+12;
      f[3] = 1000;
      f[4] = 2750;
      f[5] = 3000;
      f[6] = ground[slot];
      horizon_field(f,samples);
      assert(f[7] >= 1800000125 && f[7] <= 2400000000u);
      std::printf("field");
      for (U j=0;j<9;++j) std::printf(" %u",f[j]);
      for (U x : samples) std::printf(" %u",x);
      std::puts("");
      scores[slot] = f[7];
      if (!slot) {
        write.toField.spare.code = f[7];
        continue;
      }
      auto& field = write.field[slot-1];
      field.airport = id(slot);
      field.spare.code = f[7];
      field.surface = 2;
      field.length = 3;
      U rank[6] = {f[7],2,3,U(mine==slot)};
      horizon_rank(rank);
      std::printf("rank");
      for (U x : rank) std::printf(" %u",x);
      std::puts("");
      keys[slot-1] = rank[5];
      raw[slot-1] = rank[4];
    }
    U old = middle, who = back;
    back = staged::horizon_publish(&middle,back);
    std::printf("publish %u %u %u %u\n",old,who,back,middle);
    old = middle;
    U take = staged::horizon_take(&middle,front);
    std::printf("take %u %u %u %u\n",old,front,take,middle);
    front = take & 3;
    assert(front == who && take == (front|4));
    const auto& read = data[front];
    staged::prepareSelection(packet,read,102,id(mine),id(prior),since,now);
    std::printf("fill 3 102 %u %u %u %u",id(mine),id(prior),since,now);
    for (auto& f:read.field) std::printf(" %u %u %u %u",f.airport,f.spare.code,f.surface,f.length);
    for (U x:ballot) std::printf(" %u",x);
    for (U x:packet.keys) std::printf(" %u",x);
    std::puts("");
    for (U i=0;i<3;++i) assert(ballot[6+i]==raw[i] && packet.keys[i]==keys[i]);
    horizon_choose(packet,packet.keys);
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
    U valid = staged::horizon_target(&packet.watch,&read.toField,45);
    assert(valid);
    std::printf("target %u 45 %u %u %u\n",read.toField.spare.code,valid,sent.margin,sent.seconds);
    watch.observe(packet.watch,choice);
    assert(choice == staged::noAirport || (reachable && choice == ballot[34]));
  }
}
