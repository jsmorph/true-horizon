#pragma once
// Desktop-only test interpreter. Not part of the VGC archive or proof boundary.
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>

namespace vgcSim {
using Word = uint32_t;
struct Routine { const char* name; Word pc; const Word* code; size_t size; bool scalar, array; unsigned argc; };
inline uint64_t calls = 0, instructions = 0;
inline Word signExtend(Word v, unsigned n) { return (v ^ (Word(1) << (n-1))) - (Word(1) << (n-1)); }
inline uint64_t execute(const Routine& fun, std::array<Word,8> args,
                        const Word* data = nullptr, size_t size = 0) {
  constexpr Word base = 0x80000000, ret = 0x10000002;
  auto bad = [&](const char* why) {
    fprintf(stderr, "VGC simulator: %s: %s\n", fun.name, why);
    throw std::runtime_error(why);
  };
  if (size > 80000 || (size && !data) || (!fun.array && size)) bad("invalid read-only array");
  std::array<Word,32> x{};
  for (unsigned i=1;i<32;++i) x[i]=0x71c0ffeeu+i;
  x[1]=ret;
  for (unsigned i=0;i<8;++i) x[10+i]=args[i];
  if (fun.array) {
    if (args[6]!=size) bad("array count disagreement");
    x[17]=base;
  }
  const auto initial=x;
  Word pc=fun.pc;
  const size_t fuel=fun.size*(size+2);
  ++calls;
  for (size_t step=0;step<fuel;++step) {
    if (pc<fun.pc || (pc-fun.pc)%4 || (pc-fun.pc)/4>=fun.size) bad("PC outside routine");
    const Word insn=fun.code[(pc-fun.pc)/4];
    ++instructions;
    const Word opcode=insn&127, rd=insn>>7&31, f3=insn>>12&7, rs1=insn>>15&31, rs2=insn>>20&31, f7=insn>>25;
    const Word a=x[rs1], b=x[rs2];
    Word value=0, next=pc+4;
    bool write=true;
    switch (opcode) {
    case 0x37: value=insn&0xfffff000u; break; // LUI
    case 0x13: // ADDI
      if (f3!=0) bad("unsupported OP-IMM");
      value=a+signExtend(insn>>20,12); break;
    case 0x33:
      if (f7==0 && f3==0) value=a+b;
      else if (f7==32 && f3==0) value=a-b;
      else if (f7==0 && f3==1) value=a<<(b&31);
      else if (f7==0 && f3==3) value=a<b;
      else if (f7==1 && f3==0) value=a*b;
      else if (f7==1 && f3==5) value=b?a/b:UINT32_MAX;
      else if (f7==1 && f3==7) value=b?a%b:a;
      else bad("unsupported OP");
      break;
    case 0x03: { // LW, only within the supplied read-only array.
      if (f3!=2 || !fun.array) bad("unsupported LOAD");
      Word addr=a+signExtend(insn>>20,12);
      if (addr<base || (addr-base)%4 || (addr-base)/4>=size) bad("read outside array");
      value=data[(addr-base)/4]; break;
    }
    case 0x63: { // BEQ/BNE
      if (f3>1) bad("unsupported BRANCH");
      Word imm=((insn>>31)<<12)|((insn>>7&1)<<11)|((insn>>25&63)<<5)|((insn>>8&15)<<1);
      if ((a==b)==(f3==0)) next=pc+signExtend(imm,13);
      write=false; break;
    }
    case 0x67: // RET: no indirect calls are supported.
      if (insn!=0x00008067u || a!=ret) bad("unsupported JALR");
      for (unsigned i: {1u,2u,3u,4u,8u,9u,18u,19u,20u,21u,22u,23u,24u,25u,26u,27u})
        if (x[i]!=initial[i]) bad("callee-saved register changed");
      return uint64_t(x[11])<<32 | x[10];
    default: bad("unsupported instruction");
    }
    if (write && rd) x[rd]=value;
    pc=next;
  }
  bad("instruction fuel exhausted");
  return 0;
}
void report();
} // namespace vgcSim
