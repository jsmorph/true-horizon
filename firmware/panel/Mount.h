#pragma once
#include <math.h>
#include <stdint.h>

// Sensor-to-world rotation and aircraft-to-sensor mounting rotations, scalar last.
struct Rotation {
  float x = 0, y = 0, z = 0, w = 1;
  Rotation inverse() const { return {-x, -y, -z, w}; }
  Rotation operator*(const Rotation& b) const {
    return {w * b.x + x * b.w + y * b.z - z * b.y, w * b.y + y * b.w + z * b.x - x * b.z,
            w * b.z + z * b.w + x * b.y - y * b.x, w * b.w - x * b.x - y * b.y - z * b.z};
  }
  static Rotation aroundZ(float angle) { return {0, 0, sinf(angle / 2), cosf(angle / 2)}; }
  // First column of the aircraft-to-world matrix: the calibrated nose.
  Rotation nose() const { return {1 - 2 * (y * y + z * z), 2 * (x * y + w * z), 2 * (x * z - w * y), 0}; }
};
// An attitude held steady, though a hand shakes: which way is up, averaged for as long as it stays within
// `withinDeg` of that average. Further off, the measuring starts again from there. Judged by the gyro (under
// 3 degrees a second for a second, until 25 December 2026) a hand took the level one tap in four.
struct SteadyPose {
  static constexpr float withinDeg = 2.5f;
  float up[3]{};
  uint32_t since = 0;  // When this measuring started; 0 for none.
  void clear() { since = 0; }
  // Milliseconds it has been steady. `q`: sensor to world.
  uint32_t add(const Rotation& q, uint32_t now) {
    const float u[3] = {2 * (q.x * q.z - q.w * q.y), 2 * (q.y * q.z + q.w * q.x), 1 - 2 * (q.x * q.x + q.y * q.y)};
    if (since && (u[0] * up[0] + u[1] * up[1] + u[2] * up[2]) < cosf(withinDeg * .01745329f) * length()) since = 0;
    if (!since) up[0] = up[1] = up[2] = 0, since = now ? now : 1;
    for (int i = 0; i < 3; i++) up[i] += u[i];
    return now - since;
  }
  float length() const { return sqrtf(up[0] * up[0] + up[1] * up[1] + up[2] * up[2]); }
  // The attitude with that average up; its yaw is of no meaning, and Mount::level takes none from it.
  Rotation pose() const {
    float n = length(), w = 1 + up[2] / n;
    if (!(w > 1e-6f)) return {1, 0, 0, 0};
    Rotation q{up[1] / n, -up[0] / n, 0, w};
    float size = sqrtf(q.x * q.x + q.y * q.y + q.w * q.w);
    return {q.x / size, q.y / size, 0, q.w / size};
  }
};
struct Mount {
  Rotation trim;
  uint8_t edge = 0, leveled = 0, front = 0;
  Rotation correction() const { return trim * Rotation::aroundZ(edge * 1.570796327f); }
  static int liftedEdge(float forward, float left) {
    bool lateral = fabsf(left) > fabsf(forward);
    float primary = lateral ? left : forward, secondary = lateral ? forward : left;
    if (fabsf(primary) < 15 || fabsf(secondary) > fabsf(primary) * .55f) return -1;
    return (lateral ? 1 : 0) + (primary < 0 ? 2 : 0);
  }
  void level(Rotation q) {
    float az = atan2f(2 * (q.x * q.y + q.w * q.z), 1 - 2 * (q.y * q.y + q.z * q.z));
    trim = q.inverse() * Rotation::aroundZ(az);
    leveled = 1;
  }
  bool valid() const {
    float n = trim.x * trim.x + trim.y * trim.y + trim.z * trim.z + trim.w * trim.w;
    return fabsf(n - 1) < .005f && edge < 4 && leveled <= 1 && front <= 1;
  }
};
