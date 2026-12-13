#include "SeedCatalogue.h"

int main(int argc,char** argv) {
  const std::string input=argc>1?argv[1]:"../FCExact/.build";
  const char* output=argc>2?argv[2]:".build/four-seed-screen9.txt";
  regular_seed::Allowed allowed;
  auto fours=regular_seed::load(input+"/o8_8.txt",4,4,allowed);
  auto fives=regular_seed::load(input+"/o8_7.txt",5,4,allowed);
  std::ofstream dest(output);
  if (!dest) throw std::runtime_error("cannot open candidate catalogue");
  regular_seed::enumerate(fours,4,allowed,dest);
  regular_seed::enumerate(fives,5,allowed,dest);
}
