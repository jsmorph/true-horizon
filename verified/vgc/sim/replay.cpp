// Differential tests for the desktop interpreter against recorded reference outputs.
#include "VgcImage.h"
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <unordered_map>

int main() {
  std::string line;
  std::unordered_map<std::string, unsigned> seen;
  unsigned total=0;
  while (std::getline(std::cin,line)) {
    std::istringstream row(line);
    std::string name;
    uint64_t low,high,v;
    if (!(row>>name>>low>>high) || low>UINT32_MAX || high>UINT32_MAX) return 1;
    const vgcSim::Routine* fun=nullptr;
    for (auto& f:vgcSim::routines) if (name==f.name) fun=&f;
    if (!fun) return 2;
    std::vector<uint32_t> xs;
    while (row>>v) { if (v>UINT32_MAX) return 3; xs.push_back(v); }
    if (!row.eof()) return 3;
    const size_t prefix=fun->array?7:fun->argc;
    if (xs.size()<prefix || (!fun->array && xs.size()!=prefix) ||
        (fun->array && xs[6]!=xs.size()-prefix)) return 4;
    std::array<uint32_t,8> args{};
    for (size_t i=0;i<prefix;++i) args[i]=xs[i];
    try {
      const auto actual=vgcSim::execute(*fun,args,fun->array?xs.data()+7:nullptr,fun->array?xs.size()-7:0);
      if (uint32_t(actual)!=low || (!fun->scalar && uint32_t(actual>>32)!=high)) {
        std::cerr << "Mismatch " << line << " got " << uint32_t(actual) << " " << uint32_t(actual>>32) << '\n';
        return 5;
      }
    } catch (...) { return 6; }
    ++seen[name]; ++total;
  }
  for (auto& f:vgcSim::routines) { if (!seen[f.name]) return 7; std::cout<<f.name<<": "<<seen[f.name]<<"\n"; }
  std::cout<<total<<" interpreter reference rows agree; "<<vgcSim::instructions<<" RV32 instructions\n";
}
