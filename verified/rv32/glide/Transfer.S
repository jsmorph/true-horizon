// Native entry points used only by the staged glide panel. Preserve exact
// instruction boundaries for the checks against the linked application.
.option push
.option norvc
.option norelax
.macro begin name
.section .text.horizon_\name,"ax",@progbits
.balign 4
.global horizon_\name
.type horizon_\name,@function
horizon_\name:
.endm
.macro end name
.size horizon_\name, .-horizon_\name
.endm

// a0 points to the shared token. Owner-private slots are passed by value.
// Only an exchange transfers ownership. The initial load is a hint.
begin publish
  ori a1,a1,4
  amoswap.w.aqrl a0,a1,(a0)
  andi a0,a0,3
  ret
end publish

begin take
  lw t0,0(a0)
  andi t0,t0,4
  beq t0,zero,.Lempty
  amoswap.w.aqrl a0,a1,(a0)
  ret
.Lempty:
  li a0,0
  ret
end take

// a0 is Watch*, a1 is the actual published Field*, a2 is bounded seconds.
// Range test uses unsigned subtraction, so undershoots fail too.
begin target
  lw t0,24(a1)
  li t1,1800000125
  sub t1,t0,t1
  li t2,599999876
  sltu t1,t1,t2
  sltiu t2,a2,241
  and t1,t1,t2
  mul t0,t0,t1
  mul a2,a2,t1
  sw t0,4(a0)
  sw a2,16(a0)
  mv a0,t1
  ret
end target

// Selection*, &Result.fieldCount, excluded, incumbent, rival, since, now.
// s0 = packet base, s1 = slot cursor, s2 = count/field cursor.
// Slot 0 is permanently absent. The stack contains a six-word rank packet.
begin fill
  addi sp,sp,-80
  sw ra,24(sp)
  sw s0,28(sp)
  sw s1,32(sp)
  sw s2,36(sp)
  sw s3,40(sp)
  sw s4,44(sp)
  sw s5,48(sp)
  sw s6,52(sp)
  sw s7,56(sp)
  sw s8,60(sp)
  sw s9,64(sp)
  sw s10,68(sp)
  sw s11,72(sp)
  mv s0,a0
  mv s1,a0
  mv s2,a1
  mv s3,a2
  mv s4,a3
  mv s5,a4
  lw s6,0(s2)
  sltiu t0,s6,13
  mul s6,s6,t0
  li s7,0
  li s10,0
  li s11,0
  sw s6,0(s0)
  sw a5,12(s0)
  sw a6,16(s0)
  sw zero,20(s0)
  li t0,65535
  sw t0,72(s0)
  sw zero,144(s0)
.Lnext:
  beq s7,s6,.Ldone
  addi s7,s7,1
  addi s1,s1,4
  lw s8,4(s2)
  lw s9,28(s2)
  lw a1,36(s2)
  lw a2,40(s2)
  addi s2,s2,40
  li t0,65535
  sltu t0,s8,t0
  sub t1,s8,s3
  sltu t1,zero,t1
  and t0,t0,t1
  li t1,1820000001
  sub t1,s9,t1
  li t2,580000000
  sltu t1,t1,t2
  and t0,t0,t1
  sltiu t1,a1,3
  and t0,t0,t1
  sltiu t1,a2,4
  and t0,t0,t1
  beq t0,zero,.Lskip
  sub t0,s8,s4
  sltiu t0,t0,1
  sub t1,s7,s10
  mul t1,t1,t0
  add s10,s10,t1
  sub t1,s8,s5
  sltiu t1,t1,1
  sub t2,s7,s11
  mul t2,t2,t1
  add s11,s11,t2
  sw s9,0(sp)
  sw a1,4(sp)
  sw a2,8(sp)
  sw t0,12(sp)
  mv a0,sp
  jal ra,horizon_rank
  lw t0,16(sp)
  lw t1,20(sp)
  sw t0,20(s1)
  sw s8,72(s1)
  sw s9,144(s1)
  sw t1,244(s1)
  j .Lnext
.Lskip:
  sw zero,20(s1)
  li t0,65535
  sw t0,72(s1)
  sw zero,144(s1)
  sw zero,244(s1)
  j .Lnext
.Ldone:
  sw s10,4(s0)
  sw s11,8(s0)
  lw ra,24(sp)
  lw s0,28(sp)
  lw s1,32(sp)
  lw s2,36(sp)
  lw s3,40(sp)
  lw s4,44(sp)
  lw s5,48(sp)
  lw s6,52(sp)
  lw s7,56(sp)
  lw s8,60(sp)
  lw s9,64(sp)
  lw s10,68(sp)
  lw s11,72(sp)
  addi sp,sp,80
  ret
end fill
.option pop
