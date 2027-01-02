#ifndef VERIFIED_VSIM_SELECTION_H
#define VERIFIED_VSIM_SELECTION_H
#include <stdint.h>

/* ABI 1. One exclusive context per selector session. Change only event words
 * 25..78 between calls. Each time occupies two words, microseconds, low first.
 * A nonzero return authorizes exactly one immutable bundle for this use. */
enum {
  VS_ABI = 1, VS_WORDS = 119, VS_SOURCE = 0, VS_REASONS = 1, VS_BUNDLE = 2,
  VS_EPOCH = 3, VS_MODE = 4, VS_COMPARISON = 5, VS_LOCKED = 6, VS_SESSION = 7,
  VS_SERIAL = 8, VS_LAST = 9, VS_SESSIONS = 11, VS_HIGH = 16, VS_ALIVE = 18,
  VS_UNRESOLVED = 20, VS_ON_BACKUP = 21, VS_WAITING = 22, VS_SINCE = 23,
  VS_BINDING = 25, VS_INIT_SESSIONS = 26, VS_NEXT = 26, VS_NOW = 27,
  VS_CLOCK_VALID = 29, VS_BASIS = 30, VS_A = 31, VS_B = 40, VS_PORTS = 49,
  VS_SCRATCH = 79
};
/* Relative to VS_A or VS_B. Bounds are offset unsigned centidegrees. */
enum { VS_GENERATION = 0, VS_REALIGN = 1, VS_PREDICTION = 2, VS_OBSERVATION = 3,
       VS_CORRECTION = 4, VS_BANK = 5, VS_PITCH = 7 };
/* Six five-word reports, gyro / acceleration / aiding for A then B.
 * Copy the verdict, session, kind (3) and time from fresh use queries. */
enum { VS_PORT_WORDS = 5, VS_VERDICT = 0, VS_GATE_SESSION = 1, VS_KIND = 2, VS_TIME = 3 };
enum { VS_NONE = 0, VS_PREFERRED = 1, VS_BACKUP = 2 };
enum { VS_ABSENT = 0, VS_REJECTED = 1, VS_ACCEPTED = 2 };
enum { VS_UNKNOWN = 0, VS_COMPARABLE = 1, VS_EXCLUDE_A = 2, VS_EXCLUDE_B = 3 };
enum { VS_SINGLE_OR_NONE = 0, VS_AGREE = 1, VS_DISAGREE = 2, VS_INCONCLUSIVE = 4 };
enum {
  VS_LOCK = 1, VS_GAP = 2, VS_BROKEN_A = 4, VS_BROKEN_B = 8, VS_BOUNDS_A = 16,
  VS_BOUNDS_B = 32, VS_FAR = 64, VS_UNCERTAIN = 128, VS_BLOCKED = 256, VS_WAIT = 512,
  VS_ISOLATED_A = 1024, VS_ISOLATED_B = 2048, VS_GYRO_A = 4096, VS_ACCEL_A = 8192,
  VS_GYRO_B = 16384, VS_ACCEL_B = 32768, VS_AID_A = 65536, VS_AID_B = 131072
};
typedef struct { uint32_t w[VS_WORDS]; } VsimSelection;
#ifdef __cplusplus
extern "C" {
#endif
/* Init always returns zero. Supply one binding and five distinct nonzero
 * gate sessions in order A gyro, A acceleration, B gyro, B acceleration,
 * shared aiding. Discard previous work before starting a new session. */
uint32_t vsim_selection_init(VsimSelection *state);
uint32_t vsim_selection_step(VsimSelection *state);
#ifdef __cplusplus
}
#endif
#endif
