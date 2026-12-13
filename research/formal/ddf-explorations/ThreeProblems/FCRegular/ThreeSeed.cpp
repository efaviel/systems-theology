#include "SeedCatalogue.h"

int main(int argc,char** argv) {
  const char* input=argc>1?argv[1]:"../FCExact/.build/o8_7.txt";
  const char* output=argc>2?argv[2]:".build/seed9_12.txt";
  regular_seed::Allowed allowed;
  auto seeds=regular_seed::load(input,5,3,allowed);
  std::ofstream dest(output);
  if (!dest) throw std::runtime_error("cannot open candidate catalogue");
  regular_seed::enumerate(seeds,5,allowed,dest);
}
