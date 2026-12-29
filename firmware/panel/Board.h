#pragma once
// Which panel the build is for.
//   nothing set        the cabin unit v2: the 7-inch CrowPanel with its own sensors (libraries/CabinV2)
//   -DTH_CABIN2=0      a bare 7-inch CrowPanel on the bench, simulator only (Panel7.h)
//   -DTH_PANEL7=0      the 5-inch CrowPanel: end of life since 2026-12-29, no longer built or checked
#ifndef TH_PANEL7
#define TH_PANEL7 2
#endif
#ifndef TH_CABIN2
#define TH_CABIN2 (TH_PANEL7 == 2)
#endif
#if TH_CABIN2 && TH_PANEL7 != 2
#error "The cabin unit v2 draws at 1024 x 600: leave TH_PANEL7 out"
#endif
#define TH_BENCH7 (TH_PANEL7 && !TH_CABIN2)
// The bench build with the pod's and the phone's radios on, to measure what they cost: -DTH_BENCHRADIO=1.
#ifndef TH_BENCHRADIO
#define TH_BENCHRADIO 0
#endif
