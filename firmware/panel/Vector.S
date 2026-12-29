// The vector loops of Vector.h, for the ESP32-P4's vector unit. Its registers belong to whoever calls: nothing
// the compiler makes uses them, and the scheduler keeps each task's.
#if defined(ESP_PLATFORM) || defined(ARDUINO_ARCH_ESP32)
#include "sdkconfig.h"
#endif
#if defined(CONFIG_IDF_TARGET_ESP32P4)
        .section .iram1.th_vec, "ax"
        .align  4

// q0 q1 q2: red, green and blue of the block. q3 q4: the red and green fields. q5: 64. Leaves the pixels in q6.
// t4 points at the last two constants.
        .macro  COMPOSE
        esp.vld.128.ip  q7, t4, 16
        esp.vmul.u16    q6, q0, q7
        esp.vmul.u16    q7, q1, q5
        esp.andq        q6, q6, q3
        esp.andq        q7, q7, q4
        esp.orq         q6, q6, q7
        esp.vld.128.ip  q7, t4, -16
        esp.vmul.u16    q7, q2, q7
        esp.orq         q6, q6, q7
        .endm
// To the next block. a2 points at its steps.
        .macro  STEP
        esp.vldbc.16.ip q7, a2, 4
        esp.vadd.s16    q0, q0, q7
        esp.vldbc.16.ip q7, a2, 4
        esp.vadd.s16    q1, q1, q7
        esp.vldbc.16.ip q7, a2, -8
        esp.vadd.s16    q2, q2, q7
        .endm

// a0 out, a1 blocks, a2 run, a3 the row's dither, a4 first mask, a5 last mask, a6 constants
        .global th_vec_run
        .type   th_vec_run, @function
th_vec_run:
        mv              t4, a6
        li              t5, 9
        mv              t3, a3
        esp.movx.w.sar  t5
        esp.vldbc.16.ip q0, a2, 4
        esp.vldbc.16.ip q1, a2, 4
        esp.vldbc.16.ip q2, a2, 4
        esp.vld.128.ip  q7, t4, 16
        esp.vldbc.16.ip q3, a2, 4
        esp.vldbc.16.ip q4, a2, 4
        esp.vldbc.16.ip q5, a2, 4
        esp.vmul.s16    q3, q3, q7
        esp.vmul.s16    q4, q4, q7
        esp.vmul.s16    q5, q5, q7
        esp.vadd.s16    q0, q0, q3
        esp.vadd.s16    q1, q1, q4
        esp.vadd.s16    q2, q2, q5
        esp.vld.128.ip  q6, t3, 16
        esp.vld.128.ip  q7, t3, 16
        esp.vadd.s16    q0, q0, q6
        esp.vadd.s16    q2, q2, q6
        esp.vadd.s16    q1, q1, q7
        esp.vld.128.ip  q3, t4, 16
        esp.vld.128.ip  q4, t4, 16
        esp.vld.128.ip  q5, t4, 16
        COMPOSE
        // The first block, over what is there.
        esp.vld.128.ip  q7, a0, 0
        esp.xorq        q6, q6, q7
        esp.vld.128.ip  q7, a4, 0
        esp.andq        q6, q6, q7
        addi            a1, a1, -1
        beqz            a1, 3f
        esp.vld.128.ip  q7, a0, 0
        esp.xorq        q6, q6, q7
        esp.vst.128.ip  q6, a0, 16
        STEP
        addi            a1, a1, -1
        beqz            a1, 2f
1:      COMPOSE
        esp.vst.128.ip  q6, a0, 16
        STEP
        addi            a1, a1, -1
        bnez            a1, 1b
2:      COMPOSE
        esp.vld.128.ip  q7, a0, 0
        esp.xorq        q6, q6, q7
3:      esp.vld.128.ip  q7, a5, 0
        esp.andq        q6, q6, q7
        esp.vld.128.ip  q7, a0, 0
        esp.xorq        q6, q6, q7
        esp.vst.128.ip  q6, a0, 0
        ret
        .size   th_vec_run, .-th_vec_run

// The rows of a triangle (Rows, Vector.h, whose offsets these are).
// a0 rows, a1 bytes a line, a2 constants, a3 dither, a4 first masks, a5 last masks
        .global th_vec_rows
        .type   th_vec_rows, @function
th_vec_rows:
        lw              t6, 132(a0)
        blez            t6, 9f
        addi            sp, sp, -64
        sw              s0, 0(sp)
        sw              s1, 4(sp)
        sw              s2, 8(sp)
        sw              s3, 12(sp)
        sw              s4, 16(sp)
        sw              s5, 20(sp)
        sw              s6, 24(sp)
        sw              s7, 28(sp)
        sw              s8, 32(sp)
        sw              s9, 36(sp)
        sw              s10, 40(sp)
        sw              s11, 44(sp)
        sw              a4, 48(sp)
        sw              a5, 52(sp)
        // Each lane's step from its block's start, once.
        li              t3, 9
        esp.movx.w.sar  t3
        mv              t4, a2
        esp.vld.128.ip  q7, t4, 16
        addi            t5, a0, 56
        esp.vldbc.16.ip q3, t5, 4
        esp.vldbc.16.ip q4, t5, 4
        esp.vldbc.16.ip q5, t5, 4
        esp.vmul.s16    q3, q3, q7
        esp.vmul.s16    q4, q4, q7
        esp.vmul.s16    q5, q5, q7
        mv              t5, a0
        esp.vst.128.ip  q3, t5, 16
        esp.vst.128.ip  q4, t5, 16
        esp.vst.128.ip  q5, t5, 16
        esp.vld.128.ip  q3, t4, 16
        esp.vld.128.ip  q4, t4, 16
        esp.vld.128.ip  q5, t4, 16              // t4 stays at the last two constants.
        lw              s2, 72(a0)              // left
        lw              s3, 80(a0)              // right
        lw              s4, 88(a0)              // r g b
        lw              s5, 92(a0)
        lw              s6, 96(a0)
        lw              s7, 124(a0)             // line
        lw              a7, 128(a0)             // y
        slli            a7, a7, 5
        lw              s10, 136(a0)            // from
        lw              s11, 140(a0)            // to
1:      // A row.
        addi            t0, s2, 2047
        addi            t1, s3, 2047
        srai            t0, t0, 12              // x0
        srai            t1, t1, 12              // x1
        blt             t0, s10, 5f             // Held between the columns asked for, out of the way.
51:     bgt             t1, s11, 6f
61:
        bge             t0, t1, 8f
        addi            t1, t1, -1              // Its last pixel.
        andi            t2, t0, -8              // The first block's first.
        lw              a4, 100(a0)
        lw              a5, 104(a0)
        lw              a6, 108(a0)
        mul             a4, a4, t2
        mul             a5, a5, t2
        mul             a6, a6, t2
        add             a4, a4, s4
        add             a5, a5, s5
        add             a6, a6, s6
        srai            a4, a4, 7
        srai            a5, a5, 8
        srai            a6, a6, 7
        sh              a4, 48(a0)
        sh              a5, 50(a0)
        sh              a6, 52(a0)
        lw              s8, 48(sp)
        lw              s9, 52(sp)
        andi            t0, t0, 7
        slli            t0, t0, 4
        add             s8, s8, t0              // The first block's mask,
        andi            t0, t1, 7
        slli            t0, t0, 4
        add             s9, s9, t0              // and the last's.
        srai            t1, t1, 3
        srai            t0, t2, 3
        sub             t1, t1, t0              // Blocks after the first.
        slli            t2, t2, 1
        add             a5, s7, t2              // Where it goes.
        andi            t0, a7, 96
        add             a4, a3, t0              // The row's dither.
        addi            t3, a0, 48
        mv              t5, a0
        esp.vldbc.16.ip q0, t3, 4
        esp.vld.128.ip  q6, t5, 16
        esp.vldbc.16.ip q1, t3, 4
        esp.vld.128.ip  q7, t5, 16
        esp.vldbc.16.ip q2, t3, 4
        esp.vadd.s16    q0, q0, q6
        esp.vld.128.ip  q6, t5, 16
        esp.vadd.s16    q1, q1, q7
        esp.vld.128.ip  q7, a4, 16
        esp.vadd.s16    q2, q2, q6
        esp.vld.128.ip  q6, a4, 16
        esp.vadd.s16    q0, q0, q7
        esp.vadd.s16    q2, q2, q7
        esp.vadd.s16    q1, q1, q6
        COMPOSE
        esp.vld.128.ip  q7, a5, 0
        esp.xorq        q6, q6, q7
        esp.vld.128.ip  q7, s8, 0
        esp.andq        q6, q6, q7
        beqz            t1, 4f
        esp.vld.128.ip  q7, a5, 0
        esp.xorq        q6, q6, q7
        esp.vst.128.ip  q6, a5, 16
        addi            t3, a0, 64              // The steps a block.
2:      esp.vldbc.16.ip q7, t3, 4
        esp.vadd.s16    q0, q0, q7
        esp.vldbc.16.ip q7, t3, 4
        esp.vadd.s16    q1, q1, q7
        esp.vldbc.16.ip q7, t3, -8
        esp.vadd.s16    q2, q2, q7
        COMPOSE
        addi            t1, t1, -1
        beqz            t1, 3f
        esp.vst.128.ip  q6, a5, 16
        j               2b
3:      esp.vld.128.ip  q7, a5, 0
        esp.xorq        q6, q6, q7
4:      esp.vld.128.ip  q7, s9, 0
        esp.andq        q6, q6, q7
        esp.vld.128.ip  q7, a5, 0
        esp.xorq        q6, q6, q7
        esp.vst.128.ip  q6, a5, 0
8:      lw              t0, 76(a0)
        lw              t1, 84(a0)
        lw              t2, 112(a0)
        lw              a4, 116(a0)
        lw              a5, 120(a0)
        add             s2, s2, t0
        add             s3, s3, t1
        add             s4, s4, t2
        add             s5, s5, a4
        add             s6, s6, a5
        add             s7, s7, a1
        addi            a7, a7, 32
        addi            t6, t6, -1
        bnez            t6, 1b
        srai            a7, a7, 5
        sw              s2, 72(a0)
        sw              s3, 80(a0)
        sw              s4, 88(a0)
        sw              s5, 92(a0)
        sw              s6, 96(a0)
        sw              s7, 124(a0)
        sw              a7, 128(a0)
        sw              zero, 132(a0)
        lw              s0, 0(sp)
        lw              s1, 4(sp)
        lw              s2, 8(sp)
        lw              s3, 12(sp)
        lw              s4, 16(sp)
        lw              s5, 20(sp)
        lw              s6, 24(sp)
        lw              s7, 28(sp)
        lw              s8, 32(sp)
        lw              s9, 36(sp)
        lw              s10, 40(sp)
        lw              s11, 44(sp)
        addi            sp, sp, 64
9:      ret
5:      mv              t0, s10
        j               51b
6:      mv              t1, s11
        j               61b
        .size   th_vec_rows, .-th_vec_rows

// a0 out, a1 blocks (one or more), a2 the block
        .global th_vec_fill
        .type   th_vec_fill, @function
th_vec_fill:
        esp.vld.128.ip  q0, a2, 0
1:      esp.vst.128.ip  q0, a0, 16
        addi            a1, a1, -1
        bnez            a1, 1b
        ret
        .size   th_vec_fill, .-th_vec_fill
#endif
