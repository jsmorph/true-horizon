// Two possible physical worlds produce this same synthetic observation log.
// The pod reports level. The panel reports 25 degrees. No GPS arbiter.
#include "Arduino.h"
#include "Ahrs.h"
#include "CabinGps.h"
#include "GpsAttitude.h"
#include "ImuProcessing.h"
#include "AttitudeChain.h"
#include <cstdio>
uint32_t hostMillis = 0;

int main() {
    AttitudeChain chain;
    PodStatus pod{};
    pod.knownSensors = PodLink::Attitude;
    pod.attitude.flags = PodLink::AttitudeGood;
    pod.attitude.pose[3] = 32767;
    CabinImu panel{};
    panel.bank = 25;
    float a = 12.5f * DEG_TO_RAD;
    panel.rawPose = Rotation{sinf(a), 0, 0, cosf(a)};
    for (uint32_t i = 0; i <= 251; ++i) {
        uint32_t t = 10000 + i*20;
        pod.attitudeAt = t;
        ++pod.attitudeFrames;
        pod.attitude.rate[0] = int16_t(i%7);
        panel.poseAt = i == 251 ? 0 : t;
        auto shown = chain.step(pod, Mount{}, true, panel, Mount{}, NAN, NAN, 0, t);
        if (i >= 250) {
            if (chain.source != AttitudeChain::Pod || chain.differ != (i == 250) ||
                chain.podDoubted || chain.panelDoubted || !shown.poseAt ||
                !(fabsf(shown.bank) < .001f)) return 1;
            if (i == 250 && !(fabsf(chain.apart - 25) < .01f)) return 2;
            std::printf("%u pod level %s\n", i*20, chain.differ ? "disagree" : "alone");
        }
    }
    return 0;
}
