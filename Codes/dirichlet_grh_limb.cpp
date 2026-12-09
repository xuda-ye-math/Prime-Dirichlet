#include "mtm_limb_tape.hpp"

#include <chrono>
#include <cstdio>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
  if (argc < 3) {
    std::cerr << "Usage: " << argv[0] << " <N_decimal> <k_decimal>\n";
    return 1;
  }
  std::string N_dec = argv[1];
  std::string k_dec = argv[2];

  auto t0 = std::chrono::steady_clock::now();
  mtm64::MTMLimbDirichletMachine machine;
  auto res = machine.run_algorithm1(N_dec, k_dec);
  auto t1 = std::chrono::steady_clock::now();
  double time_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

  // CSV line:
  // N,k,M,p,t_star,H_final,pi_H,total_steps,arith_steps,sieve_steps,control_steps,work_space_bits,total_space_bits,time_ms
  std::printf("%s,%s,%llu,%s,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%.4f\n",
              N_dec.c_str(),
              k_dec.c_str(),
              static_cast<unsigned long long>(res.M_bits),
              res.prime_dec.c_str(),
              static_cast<unsigned long long>(res.t_star),
              static_cast<unsigned long long>(res.H_final),
              static_cast<unsigned long long>(res.pi_H_final),
              static_cast<unsigned long long>(res.total_steps),
              static_cast<unsigned long long>(res.arith_steps),
              static_cast<unsigned long long>(res.sieve_steps),
              static_cast<unsigned long long>(res.control_steps),
              static_cast<unsigned long long>(res.work_space_bits),
              static_cast<unsigned long long>(res.total_space_bits),
              time_ms);
  return 0;
}
