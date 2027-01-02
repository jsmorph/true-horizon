// The stock and staged comparisons have the same two strict tests.
// Keep the loaded operands live so the compiler cannot fold the witness.
#include <cmath>
#include <limits>

template<class Result>
static unsigned coordinateCases() {
  static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);
  constexpr double limit = 0x1.a36e2eb1c432dp-14;
  constexpr double inf = std::numeric_limits<double>::infinity();
  constexpr double nan = std::numeric_limits<double>::quiet_NaN();
  struct Case { double value, requested; bool near; };
  const Case cases[] = {
    {0, -0., true}, {limit, 0., false}, {-limit, 0., false},
    {0x1.a36e2eb1c432cp-14, 0., true}, {limit, 0x1p-67, true},
    {limit, 0x1.8p-68, false}, {-limit, -0x1.8p-68, false},
    {0x1p-1074, 0., true}, {nan, 0., false}, {inf, inf, false},
    {0., -inf, false}, {15., 15., true}};
  Result r{};
  unsigned count = 0;
  for (bool exists : {false,true}) {
    r.to = exists;
    for (const auto& a : cases) for (const auto& b : cases) {
      volatile double x = a.value, y = a.requested, u = b.value, v = b.requested;
      r.toLatitude = x;
      r.toLongitude = u;
      assert(r.toIs(y,v) == (exists && a.near && b.near));
      ++count;
    }
  }
  return count;
}

static void checkCoordinates() {
  assert(coordinateCases<glide::Result>() == 288);
  assert(coordinateCases<staged::Result>() == 288);
  std::fprintf(stderr, "288 two-axis coordinate comparisons passed in both stock and staged C++\n");
}
