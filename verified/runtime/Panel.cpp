// Run the regular desktop renderer, including its screen and guidance checks.
#include "tests/RenderScreens.cpp"

static bool reportShadow(const char* name, const chooserShadow::Stats& s) {
  printf("%s: %u frames, %u differences (%u after gaps), %u baseline misses, %u input errors, "
         "%u runtime errors, %u output errors\n",
         name, s.frames, s.different, s.afterGap, s.baselineMisses, s.badInput, s.failedCall, s.badOutput);
  return s.frames && !s.badInput && !s.failedCall && !s.badOutput;
}

int main(int argc, char** argv) {
  if (!chooserShadow::engine.begin()) return 2;
  const int code = runScreens(argc, argv);
  const bool first = reportShadow("Primary", chooserShadow::primary);
  const bool second = reportShadow("Alternate", chooserShadow::alternate);
  chooserShadow::engine.end();
  return code || !first || !second;
}
