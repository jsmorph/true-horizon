// Included inside the host comparison namespace. Fold the original Wasm
// point results one at a time, independently of the native stream engine.
U glide_plan(U end, U stride, U rate) {
  U n = 0;
  while (uint64_t(n+1)*stride < end && uint64_t(n+1)*stride*rate <= 750000000) ++n;
  return record("plan",{end,stride,rate},n);
}
Pair stream(bool ray, U a, U v, U reserve, U stride, U start, U extra, U n, const U* data) {
  U val = ray ? 0 : start, aux = ray ? 1 : 0;
  for (U i = 0; i < n; ++i) {
    U d = (i+1)*stride;
    Pair p = glide_point(a,v,d,data[i],reserve,0,data[i] <= 20000000);
    if (ray) {
      Pair result = glide_advance(hi(p),d,val);
      val = lo(result);
      aux = hi(result);
      if (!aux) break;
    } else {
      Pair result = glide_limit(val,aux,hi(p) == 3 ? 0 : lo(p),d);
      val = lo(result);
      aux = hi(result);
    }
  }
  std::printf("%s %u %u",ray ? "rayScan" : "fieldScan",val,aux);
  for (U x : {a,v,reserve,stride,start,extra,n}) std::printf(" %u",x);
  for (U i=0;i<n;++i) std::printf(" %u",data[i]);
  std::puts("");
  return (Pair(aux)<<32)|val;
}
Pair glide_rayScan(U a,U v,U r,U s,U m,U e,U n,const U* data) {
  return stream(true,a,v,r,s,m,e,n,data);
}
Pair glide_fieldScan(U a,U v,U r,U s,U m,U e,U n,const U* data) {
  return stream(false,a,v,r,s,m,e,n,data);
}
