// Drive the fork's actual clock classifier and IMU detector with synthetic data.
#include "Arduino.h"
#include "TickWatch.h"
#include "ImuProcessing.h"
#include <cstdio>
uint32_t hostMillis = 0;

int main() {
    using namespace tickwatch;
    Clocks origin{};
    Clocks next{{500 * countsPerUs, 500 * countsPerUs}, 1000};
    if (jumped(origin, next) != RefJumped) return 1;
    std::puts("RefJumped");

    // Original 321-report repeat vector from verified/checks/Sensors.cpp.
    ImuProcessor p{};
    float gyro[] = {1, 2, 3}, accel[] = {4, 5, 6};
    for (int i = 0; i <= 320; ++i) {
        if (i == 110) gyro[1] += 1;
        if (i == 215) accel[0] += 1;
        p.reported(gyro, accel);
        std::printf("%d %d\n", i, int(p.repeating()));
    }
    // One axis never changes, other raw codes move each sample.
    ImuProcessor single{};
    for (int i = 0; i <= 120; ++i) {
        gyro[0] = 42;
        gyro[1] = 500 + i;
        gyro[2] = 700 - i;
        accel[2] = 800 + i;
        single.reported(gyro, accel);
        if (single.repeating()) return 2;
    }
    std::puts("single-axis-unflagged");
}
