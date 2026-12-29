#pragma once
// Which panel the build is for.
//   nothing set                    the 5-inch CrowPanel: the supported panel
//   -DTH_PANEL7=1 or 2             a bare 7-inch CrowPanel on the bench, simulator only (Panel7.h)
//   -DTH_PANEL7=2 -DTH_CABIN2=1    the cabin unit v2: the same 7-inch CrowPanel with its own sensors (libraries/CabinV2)
#ifndef TH_PANEL7
#define TH_PANEL7 0
#endif
#ifndef TH_CABIN2
#define TH_CABIN2 0
#endif
#if TH_CABIN2 && TH_PANEL7 != 2
#error "The cabin unit v2 draws at 1024 x 600: build it with -DTH_PANEL7=2 -DTH_CABIN2=1"
#endif
#define TH_BENCH7 (TH_PANEL7 && !TH_CABIN2)
// The bench build with the pod's and the phone's radios on, to measure what they cost: -DTH_BENCHRADIO=1.
#ifndef TH_BENCHRADIO
#define TH_BENCHRADIO 0
#endif
