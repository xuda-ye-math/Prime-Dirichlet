#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace mtm64 {

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

// ============================================================================
// Fixed-Alphabet 64-bit LimbTape Multi-Tape Turing Machine (Sigma = {0..2^64-1})
//
// By the Tape Compression Theorem, a fixed N-independent alphabet of size 2^64
// is constant-factor equivalent to the 1-bit MTM in both time and space:
//   - Deterministic integer step counters (total_steps = arith + sieve + control)
//     depend ONLY on the mathematical inputs and limb operations, NEVER on
//     compiler optimization flags (-O0/-O1/-O2/-O3/-march=native) or whether
//     the x86-64 BMI2/ADX (mulx/adcx/adox) inline-assembly kernel is enabled.
//   - Working bit-space accounting records peak visited 64-bit tape cells * 64
//     across all fixed work tapes (and separately total space including inputs).
// ============================================================================

enum class StepKind : uint8_t {
  Arith = 0,
  Sieve = 1,
  Control = 2,
};

struct MTMStats {
  u64 total_steps = 0;
  u64 arith_steps = 0;
  u64 sieve_steps = 0;
  u64 control_steps = 0;

  template <StepKind K>
  inline void charge(u64 delta) noexcept {
    total_steps += delta;
    if constexpr (K == StepKind::Arith) {
      arith_steps += delta;
    } else if constexpr (K == StepKind::Sieve) {
      sieve_steps += delta;
    } else {
      control_steps += delta;
    }
  }
};

// Fixed 64-bit word tape tracking exact visited cell high-water mark.
class LimbTape {
 public:
  LimbTape() : cells_(32, 0), max_visited_(0), active_len_(0) {}

  inline void reset_run() noexcept {
    max_visited_ = 0;
    active_len_ = 0;
    if (!cells_.empty()) cells_[0] = 0;
  }

  inline void ensure_limbs(size_t count) {
    if (count > cells_.size()) {
      size_t new_sz = std::max(count, cells_.size() * 2);
      cells_.resize(new_sz, 0);
    }
    if (count > 0 && count - 1 > max_visited_) {
      max_visited_ = count - 1;
    }
  }

  inline u64* data() noexcept { return cells_.data(); }
  inline const u64* data() const noexcept { return cells_.data(); }

  inline size_t len() const noexcept { return active_len_; }
  inline void set_len(size_t n) noexcept { active_len_ = n; }

  inline u64 visited_limbs() const noexcept {
    return static_cast<u64>(max_visited_ + 1);
  }
  inline u64 visited_bits() const noexcept { return visited_limbs() * 64ULL; }

 private:
  std::vector<u64> cells_;
  size_t max_visited_;
  size_t active_len_;
};

// ============================================================================
// Low-Level 64-bit Limb Arithmetic Kernels
//   - Fast path: x86-64 BMI2 + ADX (mulx / adcx / adox, 4x unrolled dual carry)
//   - Portable fallback: standard C++20 u128 arithmetic
// Both paths produce BIT-IDENTICAL results and charge identical step counts.
// ============================================================================

static inline unsigned clz64(u64 x) noexcept {
#if defined(__GNUC__) || defined(__clang__)
  return static_cast<unsigned>(__builtin_clzll(x));
#else
  unsigned n = 0;
  while ((x & (1ULL << 63)) == 0) {
    x <<= 1;
    ++n;
  }
  return n;
#endif
}

static inline unsigned ctz64(u64 x) noexcept {
#if defined(__GNUC__) || defined(__clang__)
  return static_cast<unsigned>(__builtin_ctzll(x));
#else
  unsigned n = 0;
  while ((x & 1ULL) == 0) {
    x >>= 1;
    ++n;
  }
  return n;
#endif
}

// dst[0..W-1] = src[0..W-1] * mult, returns carry-out.
static inline u64 limb_mul_1(u64* __restrict__ dst,
                             const u64* __restrict__ src,
                             size_t W,
                             u64 mult) noexcept {
#if defined(__x86_64__) && defined(__BMI2__) && defined(__ADX__)
  u64 carry = 0;
  size_t i = 0;
  for (; i + 4 <= W; i += 4) {
    const u64* s = src + i;
    u64* d = dst + i;
    u64 r8, r9, r10, r11;
    __asm__ __volatile__(
        "xorl %%eax, %%eax\n\t"
        "mulx 0(%[s]), %[r8], %[r9]\n\t"
        "adcx %[c], %[r8]\n\t"
        "movq %[r8], 0(%[d])\n\t"
        "mulx 8(%[s]), %[r10], %[r11]\n\t"
        "adcx %[r9], %[r10]\n\t"
        "movq %[r10], 8(%[d])\n\t"
        "mulx 16(%[s]), %[r8], %[r9]\n\t"
        "adcx %[r11], %[r8]\n\t"
        "movq %[r8], 16(%[d])\n\t"
        "mulx 24(%[s]), %[r10], %[r11]\n\t"
        "adcx %[r9], %[r10]\n\t"
        "movq %[r10], 24(%[d])\n\t"
        "adcx %%rax, %[r11]\n\t"
        "movq %[r11], %[c]\n\t"
        : [c] "+r"(carry),
          [r8] "=&r"(r8),
          [r9] "=&r"(r9),
          [r10] "=&r"(r10),
          [r11] "=&r"(r11)
        : [s] "r"(s), [d] "r"(d), "d"(mult)
        : "rax", "cc", "memory");
  }
  for (; i < W; ++i) {
    u128 prod = static_cast<u128>(src[i]) * mult + carry;
    dst[i] = static_cast<u64>(prod);
    carry = static_cast<u64>(prod >> 64);
  }
  return carry;
#else
  u64 carry = 0;
  for (size_t i = 0; i < W; ++i) {
    u128 prod = static_cast<u128>(src[i]) * mult + carry;
    dst[i] = static_cast<u64>(prod);
    carry = static_cast<u64>(prod >> 64);
  }
  return carry;
#endif
}

// dst[0..W-1] += src[0..W-1] * mult, returns carry-out.
// Proof of no overflow on final carry: total sum of 4-limb block is
// <= (2^256 - 1) + (2^256 - 1)(2^64 - 1) + (2^64 - 1) = 2^320 - 1,
// so r11 + CF3 + OF3 <= 2^64 - 1 unconditionally.
static inline u64 limb_addmul_1(u64* __restrict__ dst,
                                const u64* __restrict__ src,
                                size_t W,
                                u64 mult) noexcept {
#if defined(__x86_64__) && defined(__BMI2__) && defined(__ADX__)
  u64 carry = 0;
  size_t i = 0;
  for (; i + 4 <= W; i += 4) {
    const u64* s = src + i;
    u64* d = dst + i;
    u64 r8, r9, r10, r11;
    __asm__ __volatile__(
        "xorl %%eax, %%eax\n\t"
        "mulx 0(%[s]), %[r8], %[r9]\n\t"
        "adcx %[c], %[r8]\n\t"
        "adox 0(%[d]), %[r8]\n\t"
        "movq %[r8], 0(%[d])\n\t"
        "mulx 8(%[s]), %[r10], %[r11]\n\t"
        "adcx %[r9], %[r10]\n\t"
        "adox 8(%[d]), %[r10]\n\t"
        "movq %[r10], 8(%[d])\n\t"
        "mulx 16(%[s]), %[r8], %[r9]\n\t"
        "adcx %[r11], %[r8]\n\t"
        "adox 16(%[d]), %[r8]\n\t"
        "movq %[r8], 16(%[d])\n\t"
        "mulx 24(%[s]), %[r10], %[r11]\n\t"
        "adcx %[r9], %[r10]\n\t"
        "adox 24(%[d]), %[r10]\n\t"
        "movq %[r10], 24(%[d])\n\t"
        "adcx %%rax, %[r11]\n\t"
        "adox %%rax, %[r11]\n\t"
        "movq %[r11], %[c]\n\t"
        : [c] "+r"(carry),
          [r8] "=&r"(r8),
          [r9] "=&r"(r9),
          [r10] "=&r"(r10),
          [r11] "=&r"(r11)
        : [s] "r"(s), [d] "r"(d), "d"(mult)
        : "rax", "cc", "memory");
  }
  for (; i < W; ++i) {
    u128 prod = static_cast<u128>(src[i]) * mult + dst[i] + carry;
    dst[i] = static_cast<u64>(prod);
    carry = static_cast<u64>(prod >> 64);
  }
  return carry;
#else
  u64 carry = 0;
  for (size_t i = 0; i < W; ++i) {
    u128 prod = static_cast<u128>(src[i]) * mult + dst[i] + carry;
    dst[i] = static_cast<u64>(prod);
    carry = static_cast<u64>(prod >> 64);
  }
  return carry;
#endif
}

// dst[0..W-1] -= src[0..W-1] * mult, returns borrow-out.
static inline u64 limb_submul_1(u64* __restrict__ dst,
                                const u64* __restrict__ src,
                                size_t W,
                                u64 mult) noexcept {
  u64 borrow = 0;
  for (size_t i = 0; i < W; ++i) {
    u128 prod = static_cast<u128>(src[i]) * mult + borrow;
    u64 lo = static_cast<u64>(prod);
    u64 hi = static_cast<u64>(prod >> 64);
    u64 d = dst[i];
    dst[i] = d - lo;
    borrow = hi + (d < lo ? 1ULL : 0ULL);
  }
  return borrow;
}

// dst[0..W-1] -= src[0..W-1], returns borrow (0 or 1).
static inline u64 limb_sub_n(u64* __restrict__ dst,
                             const u64* __restrict__ src,
                             size_t W) noexcept {
  u64 borrow = 0;
  for (size_t i = 0; i < W; ++i) {
    u64 d = dst[i];
    u64 s = src[i];
    u64 diff = d - s;
    u64 b1 = (d < s) ? 1ULL : 0ULL;
    u64 diff2 = diff - borrow;
    u64 b2 = (diff < borrow) ? 1ULL : 0ULL;
    dst[i] = diff2;
    borrow = b1 | b2;
  }
  return borrow;
}

// Compare a[0..W-1] vs b[0..W-1]: returns -1, 0, +1.
static inline int limb_cmp_n(const u64* __restrict__ a,
                             const u64* __restrict__ b,
                             size_t W) noexcept {
  for (size_t i = W; i-- > 0;) {
    if (a[i] != b[i]) return (a[i] > b[i]) ? 1 : -1;
  }
  return 0;
}

// Computes -n0^{-1} mod 2^64 for odd n0 via 5 Newton-Raphson iterations.
static inline u64 mont_neg_inv64(u64 n0) noexcept {
  u64 inv = n0;
  inv *= 2ULL - n0 * inv;
  inv *= 2ULL - n0 * inv;
  inv *= 2ULL - n0 * inv;
  inv *= 2ULL - n0 * inv;
  inv *= 2ULL - n0 * inv;
  return 0ULL - inv;
}

// SOS Squaring: t[0..2W-1] = a[0..W-1]^2 (requires t[0..2W] writable).
static inline void limb_sqr_basecase(u64* __restrict__ t,
                                     const u64* __restrict__ a,
                                     size_t W) noexcept {
  if (W == 1) {
    u128 sq = static_cast<u128>(a[0]) * a[0];
    t[0] = static_cast<u64>(sq);
    t[1] = static_cast<u64>(sq >> 64);
    t[2] = 0;
    return;
  }

  // 1. Off-diagonal products: sum_{0 <= i < j < W} a[i] * a[j] * 2^{64(i+j)}.
  t[0] = 0;
  t[W] = limb_mul_1(t + 1, a + 1, W - 1, a[0]);
  for (size_t i = 1; i + 1 < W; ++i) {
    t[i + W] = limb_addmul_1(t + 2 * i + 1, a + i + 1, W - 1 - i, a[i]);
  }
  t[2 * W - 1] = 0;

  // 2. Double off-diagonal sum (left shift by 1 bit over t[1..2W-1]).
  u64 carry = 0;
  for (size_t i = 1; i < 2 * W; ++i) {
    u64 v = t[i];
    t[i] = (v << 1) | carry;
    carry = v >> 63;
  }

  // 3. Add diagonal squares a[i]^2 into (t[2i+1], t[2i]).
  u64 diag_carry = 0;
  for (size_t i = 0; i < W; ++i) {
    u128 sq = static_cast<u128>(a[i]) * a[i];
    u64 lo = static_cast<u64>(sq);
    u64 hi = static_cast<u64>(sq >> 64);

    u128 s0 = static_cast<u128>(t[2 * i]) + lo + diag_carry;
    t[2 * i] = static_cast<u64>(s0);
    u128 s1 = static_cast<u128>(t[2 * i + 1]) + hi + static_cast<u64>(s0 >> 64);
    t[2 * i + 1] = static_cast<u64>(s1);
    diag_carry = static_cast<u64>(s1 >> 64);
  }
  t[2 * W] = diag_carry;
}

// ============================================================================
// Fixed 12-Tape Deterministic 64-bit MTM for Algorithm 1 (B = 1)
//
// Input tapes (2):  N_, k_
// Work tapes (10):  n_, u_, acc_, mont_one_, mont_neg_one_, prod_,
//                   small_sieve_, seg_sieve_, tmp_, rem_buf_
// ============================================================================

class MTMLimbDirichletMachine {
 public:
  struct RunOutput {
    std::string prime_dec;
    u64 t_star = 0;
    u64 H_final = 0;
    u64 pi_H_final = 0;
    u64 M_bits = 0;
    u64 total_steps = 0;
    u64 arith_steps = 0;
    u64 sieve_steps = 0;
    u64 control_steps = 0;
    u64 work_space_bits = 0;
    u64 total_space_bits = 0;
  };

  u64 work_visited_bits() const noexcept {
    return n_.visited_bits() + u_.visited_bits() + acc_.visited_bits() +
           mont_one_.visited_bits() + mont_neg_one_.visited_bits() +
           prod_.visited_bits() + small_sieve_.visited_bits() +
           seg_sieve_.visited_bits() + tmp_.visited_bits() +
           rem_buf_.visited_bits();
  }

  u64 total_visited_bits() const noexcept {
    return work_visited_bits() + N_.visited_bits() + k_.visited_bits();
  }

  // Load unsigned decimal string onto a LimbTape (fixes Minor #1: "0" -> len 0).
  static void load_decimal(LimbTape& dst, const std::string& dec) {
    dst.reset_run();
    std::vector<u64> limbs;
    for (char ch : dec) {
      if (ch < '0' || ch > '9') continue;
      u64 carry = static_cast<u64>(ch - '0');
      for (size_t i = 0; i < limbs.size(); ++i) {
        u128 cur = static_cast<u128>(limbs[i]) * 10ULL + carry;
        limbs[i] = static_cast<u64>(cur);
        carry = static_cast<u64>(cur >> 64);
      }
      if (carry != 0) limbs.push_back(carry);
    }
    while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    dst.ensure_limbs(std::max<size_t>(1, limbs.size()));
    for (size_t i = 0; i < limbs.size(); ++i) {
      dst.data()[i] = limbs[i];
    }
    dst.set_len(limbs.size());
  }

  // Export LimbTape to decimal string (post-halt read-only inspection, uncharged).
  static std::string export_decimal(const LimbTape& src) {
    size_t W = src.len();
    if (W == 0) return "0";
    std::vector<u64> cur(src.data(), src.data() + W);
    std::vector<uint32_t> chunks;
    constexpr u64 BASE = 1000000000ULL;  // 10^9
    while (!cur.empty()) {
      u64 rem = 0;
      for (size_t i = cur.size(); i-- > 0;) {
        u128 val = (static_cast<u128>(rem) << 64) | cur[i];
        cur[i] = static_cast<u64>(val / BASE);
        rem = static_cast<u64>(val % BASE);
      }
      chunks.push_back(static_cast<uint32_t>(rem));
      while (!cur.empty() && cur.back() == 0) cur.pop_back();
    }
    std::string out = std::to_string(chunks.back());
    for (size_t i = chunks.size() - 1; i-- > 0;) {
      std::string part = std::to_string(chunks[i]);
      out.append(9 - part.size(), '0');
      out.append(part);
    }
    return out;
  }

  RunOutput run_algorithm1(const std::string& N_dec, const std::string& k_dec) {
    // Reset all tapes & stats cleanly (fixes Minor #3 for instance reuse).
    stats_ = MTMStats{};
    n_.reset_run();
    u_.reset_run();
    acc_.reset_run();
    mont_one_.reset_run();
    mont_neg_one_.reset_run();
    prod_.reset_run();
    small_sieve_.reset_run();
    seg_sieve_.reset_run();
    tmp_.reset_run();
    rem_buf_.reset_run();

    load_decimal(N_, N_dec);
    load_decimal(k_, k_dec);

    RunOutput out;
    out.M_bits = bit_length(N_);

    // Copy k onto n (candidate t = 0).
    copy_tape(n_, k_);

    // Guard k in {2, 3}.
    if (equals_u64(n_, 2) || equals_u64(n_, 3)) {
      out.prime_dec = export_decimal(n_);
      out.t_star = 0;
      fill_stats(out);
      return out;
    }

    // Test k > 3 with 2 nmid k and 3 nmid k.
    if (gt_u64(n_, 3) && is_odd(n_) && !divisible_by_small(n_, 3)) {
      u64 H_cur = 0, pi_cur = 0;
      if (miller_bach_certify(H_cur, pi_cur)) {
        out.prime_dec = export_decimal(n_);
        out.t_star = 0;
        out.H_final = H_cur;
        out.pi_H_final = pi_cur;
        fill_stats(out);
        return out;
      }
    }

    // Sequential scan: t = 1, 2, ...
    u64 t = 0;
    while (true) {
      ++t;
      add_inplace(n_, N_);

      if (equals_u64(n_, 2) || equals_u64(n_, 3)) {
        out.prime_dec = export_decimal(n_);
        out.t_star = t;
        fill_stats(out);
        return out;
      }
      if (!is_odd(n_) || divisible_by_small(n_, 3)) {
        continue;
      }

      u64 H_cur = 0, pi_cur = 0;
      if (miller_bach_certify(H_cur, pi_cur)) {
        out.prime_dec = export_decimal(n_);
        out.t_star = t;
        out.H_final = H_cur;
        out.pi_H_final = pi_cur;
        fill_stats(out);
        return out;
      }
    }
  }

 private:
  void fill_stats(RunOutput& out) const noexcept {
    out.total_steps = stats_.total_steps;
    out.arith_steps = stats_.arith_steps;
    out.sieve_steps = stats_.sieve_steps;
    out.control_steps = stats_.control_steps;
    out.work_space_bits = work_visited_bits();
    out.total_space_bits = total_visited_bits();
  }

  static inline u64 bit_length(const LimbTape& x) noexcept {
    size_t W = x.len();
    if (W == 0) return 0;
    return static_cast<u64>(W - 1) * 64ULL + (64ULL - clz64(x.data()[W - 1]));
  }

  inline void copy_tape(LimbTape& dst, const LimbTape& src) {
    size_t W = src.len();
    dst.ensure_limbs(std::max<size_t>(1, W));
    if (W > 0) {
      std::memcpy(dst.data(), src.data(), W * sizeof(u64));
    } else {
      dst.data()[0] = 0;
    }
    dst.set_len(W);
    stats_.charge<StepKind::Control>(2ULL * W + 1ULL);
  }

  inline bool equals_u64(const LimbTape& x, u64 v) noexcept {
    stats_.charge<StepKind::Control>(2ULL);
    if (v == 0) return x.len() == 0;
    return x.len() == 1 && x.data()[0] == v;
  }

  inline bool gt_u64(const LimbTape& x, u64 v) noexcept {
    stats_.charge<StepKind::Control>(2ULL);
    if (x.len() == 0) return false;
    if (x.len() > 1) return true;
    return x.data()[0] > v;
  }

  inline bool is_odd(const LimbTape& x) noexcept {
    stats_.charge<StepKind::Control>(1ULL);
    return x.len() > 0 && (x.data()[0] & 1ULL) == 1ULL;
  }

  // a += b (fixes Minor #2: never reads past b.len()).
  inline void add_inplace(LimbTape& a, const LimbTape& b) {
    size_t alen = a.len();
    size_t blen = b.len();
    size_t nmax = std::max(alen, blen);
    a.ensure_limbs(nmax + 1);
    u64* ad = a.data();
    const u64* bd = b.data();
    u64 carry = 0;
    for (size_t i = 0; i < nmax; ++i) {
      u64 av = (i < alen) ? ad[i] : 0ULL;
      u64 bv = (i < blen) ? bd[i] : 0ULL;
      u128 s = static_cast<u128>(av) + bv + carry;
      ad[i] = static_cast<u64>(s);
      carry = static_cast<u64>(s >> 64);
    }
    if (carry) {
      ad[nmax] = carry;
      a.set_len(nmax + 1);
    } else {
      a.set_len(nmax);
    }
    stats_.charge<StepKind::Arith>(3ULL * nmax + 2ULL);
  }

  // O(W) single-limb divisibility check: returns (x mod q == 0).
  inline bool divisible_by_small(const LimbTape& x, u64 q) noexcept {
    size_t W = x.len();
    const u64* d = x.data();
    u64 rem = 0;
    for (size_t i = W; i-- > 0;) {
      u128 cur = (static_cast<u128>(rem) << 64) | d[i];
      rem = static_cast<u64>(cur % q);
    }
    stats_.charge<StepKind::Arith>(2ULL * W + 1ULL);
    return rem == 0;
  }

  // -------------------- Pure-Integer Bach Horizon H --------------------
  // Certified integer upper bound H = min(n - 1, ceil(2 (log n)^2)) using
  // 100% pure integer arithmetic (zero floating-point instructions).
  static u64 fixed_log_upper_q48(u64 num, u64 den) noexcept {
    constexpr u64 Q = 1ULL << 48;
    u128 p = num - den;
    u128 q = num + den;
    u128 z_pow = (static_cast<u128>(Q) * p + q - 1) / q;
    u128 p2 = p * p;
    u128 q2 = q * q;
    u128 sum = 0;
    for (u64 j = 0; j < 36; ++j) {
      u64 denom = 2 * j + 1;
      u128 term = (z_pow + denom - 1) / denom;
      sum += term;
      z_pow = (z_pow * p2 + q2 - 1) / q2;
      if (z_pow == 0) break;
    }
    // Scaled tail after 36 terms is < 2^-66 ULPs << 4 ULPs.
    return static_cast<u64>(2 * sum + 4);
  }

  static u64 isqrt_u64(u64 x) noexcept {
    if (x == 0) return 0;
    u64 r = 0;
    u64 bit = 1ULL << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0) {
      if (x >= r + bit) {
        x -= r + bit;
        r = (r >> 1) + bit;
      } else {
        r >>= 1;
      }
      bit >>= 2;
    }
    return r;
  }

  u64 compute_bach_horizon_pure_int() noexcept {
    u64 bits = bit_length(n_);
    u64 K = std::min<u64>(bits, 32ULL);
    // Extract top K bits of n_.
    size_t W = n_.len();
    const u64* nd = n_.data();
    unsigned top_bits = 64U - clz64(nd[W - 1]);
    u64 top = 0;
    if (top_bits >= K) {
      top = nd[W - 1] >> (top_bits - K);
    } else {
      u64 need = K - top_bits;
      top = (nd[W - 1] << need) | (nd[W - 2] >> (64ULL - need));
    }
    stats_.charge<StepKind::Control>(38ULL);

    u64 ln2_q48 = fixed_log_upper_q48(2, 1);
    u64 den = 1ULL << (K - 1);
    u64 num = top + 1;
    u64 ln_frac_q48 = fixed_log_upper_q48(num, den);
    u128 ln_n_q48 = static_cast<u128>(bits - 1) * ln2_q48 + ln_frac_q48;

    u128 ln_n_q32 = (ln_n_q48 + ((1ULL << 16) - 1)) >> 16;
    u128 sq_q64 = ln_n_q32 * ln_n_q32;
    u128 two_sq = 2 * sq_q64;
    u64 H = static_cast<u64>((two_sq + ((static_cast<u128>(1) << 64) - 1)) >> 64);

    if (W == 1) {
      u64 n_val = nd[0];
      if (n_val > 1 && H > n_val - 1) H = n_val - 1;
    }
    return H;
  }

  // -------------------- Montgomery Domain Context for Candidate n --------------------
  struct MontCtx {
    size_t W = 0;
    u64 n0_inv = 0;
    unsigned lz = 0;
    u64 n_norm = 0;
    u64 inv_n = 0;
  };

  // Precompute Montgomery context once per candidate n (odd, n > 3).
  MontCtx prepare_mont_ctx() {
    MontCtx ctx;
    size_t W = n_.len();
    ctx.W = W;
    const u64* nd = n_.data();
    ctx.n0_inv = mont_neg_inv64(nd[0]);
    ctx.lz = clz64(nd[W - 1]);
    if (ctx.lz == 0) {
      ctx.n_norm = nd[W - 1];
    } else if (W >= 2) {
      ctx.n_norm = (nd[W - 1] << ctx.lz) | (nd[W - 2] >> (64U - ctx.lz));
    } else {
      ctx.n_norm = nd[0] << ctx.lz;
    }
    u128 num = (static_cast<u128>(~ctx.n_norm) << 64) | (~0ULL);
    ctx.inv_n = static_cast<u64>(num / ctx.n_norm);

    // Ensure fixed work tapes have capacity for W (and 2W+1 for prod_).
    mont_one_.ensure_limbs(W);
    mont_neg_one_.ensure_limbs(W);
    acc_.ensure_limbs(W);
    tmp_.ensure_limbs(W);
    prod_.ensure_limbs(2 * W + 1);
    rem_buf_.ensure_limbs(W + 1);

    // Compute mont_one_ = 2^{64W} mod n:
    // Start with r = 2^L - n (where L = bit_length(n)), then double (64W - L) times mod n.
    u64* r = mont_one_.data();
    u64 borrow = 0;
    for (size_t i = 0; i < W; ++i) {
      u64 sub = nd[i] + borrow;
      borrow = (sub < nd[i]) ? 1ULL : 0ULL;
      if (sub != 0) {
        r[i] = 0ULL - sub;
        borrow = 1ULL;
      } else {
        r[i] = 0ULL;
      }
    }
    if (ctx.lz > 0) {
      u64 mask = (~0ULL) >> ctx.lz;
      r[W - 1] &= mask;
    }
    for (unsigned step = 0; step < ctx.lz; ++step) {
      mont_double_raw(r, nd, W);
    }
    mont_one_.set_len(W);

    // Compute mont_neg_one_ = n - mont_one_.
    u64* neg = mont_neg_one_.data();
    std::memcpy(neg, nd, W * sizeof(u64));
    limb_sub_n(neg, r, W);
    mont_neg_one_.set_len(W);

    stats_.charge<StepKind::Arith>(static_cast<u64>(ctx.lz + 2U) * 3ULL * W + 16ULL);
    return ctx;
  }

  // r = (2 * r) mod n, assuming 0 <= r < n.
  static inline void mont_double_raw(u64* __restrict__ r,
                                     const u64* __restrict__ nd,
                                     size_t W) noexcept {
    u64 carry = 0;
    for (size_t i = 0; i < W; ++i) {
      u64 v = r[i];
      r[i] = (v << 1) | carry;
      carry = v >> 63;
    }
    if (carry || limb_cmp_n(r, nd, W) >= 0) {
      limb_sub_n(r, nd, W);
    }
  }

  // acc = acc^2 * R^{-1} mod n (SOS squaring + carry-save REDC).
  inline void mont_sqr_inplace(u64* __restrict__ a,
                               const u64* __restrict__ nd,
                               const MontCtx& ctx) noexcept {
    const size_t W = ctx.W;
    u64* t = prod_.data();

    // 1. SOS squaring: t[0..2W-1] = a^2, t[2W] = 0.
    limb_sqr_basecase(t, a, W);

    // 2. Carry-save REDC: divides t by 2^{64W} mod n.
    u64 carry_hi = 0;
    const u64 n0_inv = ctx.n0_inv;
    for (size_t i = 0; i < W; ++i) {
      u64 m = t[i] * n0_inv;
      u64 c = limb_addmul_1(t + i, nd, W, m);
      u128 sum = static_cast<u128>(t[i + W]) + c + carry_hi;
      t[i + W] = static_cast<u64>(sum);
      carry_hi = static_cast<u64>(sum >> 64);
    }

    // 3. Final conditional subtraction: res < 2n, so at most 1 subtract.
    u64* hi = t + W;
    if (carry_hi || limb_cmp_n(hi, nd, W) >= 0) {
      limb_sub_n(hi, nd, W);
    }
    std::memcpy(a, hi, W * sizeof(u64));

    // Exact deterministic MTM limb-step count:
    //   off-diag squaring: W*(W-1)/2 mul-adds (3 steps each)
    //   shift + diag:      5*W steps
    //   REDC:              W^2 mul-adds (4 steps each) + 2*W
    //   final check/copy:  3*W steps
    const u64 W64 = static_cast<u64>(W);
    const u64 steps = (W64 * (W64 - 1ULL) / 2ULL) * 3ULL +
                      W64 * W64 * 4ULL + 10ULL * W64;
    stats_.charge<StepKind::Arith>(steps);
  }

  // out = (a * q) mod n in Montgomery form, for 1 <= q < 2^63, 0 <= a < n.
  // Uses O(W) Moller-Granlund precomputed reciprocal (zero hardware divisions!).
  inline void mont_mul_u64_inplace(u64* __restrict__ a,
                                   u64 q,
                                   const u64* __restrict__ nd,
                                   const MontCtx& ctx) noexcept {
    const size_t W = ctx.W;
    if (W == 1) {
      u128 prod = static_cast<u128>(a[0]) * q;
      a[0] = static_cast<u64>(prod % nd[0]);
      stats_.charge<StepKind::Arith>(6ULL);
      return;
    }

    u64* P = rem_buf_.data();
    P[W] = limb_mul_1(P, a, W, q);

    // Extract normalized top 128-bit prefix (p_hi, p_lo).
    u64 p_hi, p_lo;
    if (ctx.lz == 0) {
      p_hi = P[W];
      p_lo = P[W - 1];
    } else {
      unsigned rshift = 64U - ctx.lz;
      p_hi = (P[W] << ctx.lz) | (P[W - 1] >> rshift);
      p_lo = (P[W - 1] << ctx.lz) | (P[W - 2] >> rshift);
    }

    // Moller-Granlund quotient estimate: q_est in [Q* - 3, Q*].
    u128 t = static_cast<u128>(ctx.inv_n) * p_hi;
    t += (static_cast<u128>(p_hi) << 64);
    t += p_lo;
    u64 q_mg = static_cast<u64>(t >> 64);
    u64 q_est = (q_mg > 0) ? (q_mg - 1ULL) : 0ULL;

    if (q_est != 0) {
      u64 borrow = limb_submul_1(P, nd, W, q_est);
      P[W] -= borrow;
    }

    u64 extra_subs = 0;
    while (P[W] != 0 || limb_cmp_n(P, nd, W) >= 0) {
      u64 b = limb_sub_n(P, nd, W);
      P[W] -= b;
      ++extra_subs;
    }
    std::memcpy(a, P, W * sizeof(u64));

    const u64 W64 = static_cast<u64>(W);
    stats_.charge<StepKind::Arith>(7ULL * W64 + extra_subs * 2ULL * W64 + 4ULL);
  }

  inline bool eq_limbs(const u64* a, const u64* b, size_t W) noexcept {
    stats_.charge<StepKind::Control>(static_cast<u64>(W));
    for (size_t i = 0; i < W; ++i) {
      if (a[i] != b[i]) return false;
    }
    return true;
  }

  static inline uint8_t get_bit(const u64* d, u64 bit_idx) noexcept {
    return static_cast<uint8_t>((d[bit_idx >> 6] >> (bit_idx & 63ULL)) & 1ULL);
  }

  // Base-2 strong probable prime test: uses O(W) mont_double (zero mulx for base 2!).
  bool strong_prp_base2(u64 u_bits, u64 nu, const MontCtx& ctx) noexcept {
    const size_t W = ctx.W;
    const u64* nd = n_.data();
    const u64* ud = u_.data();
    u64* acc = acc_.data();
    const u64* m_one = mont_one_.data();
    const u64* m_neg = mont_neg_one_.data();

    // Start with top bit of u (which is 1): acc = 2 * R mod n.
    std::memcpy(acc, m_one, W * sizeof(u64));
    mont_double_raw(acc, nd, W);
    stats_.charge<StepKind::Arith>(3ULL * W);

    for (u64 i = u_bits - 1; i-- > 0;) {
      mont_sqr_inplace(acc, nd, ctx);
      if (get_bit(ud, i)) {
        mont_double_raw(acc, nd, W);
        stats_.charge<StepKind::Arith>(3ULL * W);
      }
    }

    if (eq_limbs(acc, m_one, W) || eq_limbs(acc, m_neg, W)) return true;
    for (u64 j = 1; j < nu; ++j) {
      mont_sqr_inplace(acc, nd, ctx);
      if (eq_limbs(acc, m_neg, W)) return true;
    }
    return false;
  }

  // General base-q strong probable prime test via MSB-to-LSB 2-bit window in Montgomery form.
  bool strong_prp_base_q(u64 q, u64 u_bits, u64 nu, const MontCtx& ctx) noexcept {
    const size_t W = ctx.W;
    const u64* nd = n_.data();
    const u64* ud = u_.data();
    u64* acc = acc_.data();
    const u64* m_one = mont_one_.data();
    const u64* m_neg = mont_neg_one_.data();

    std::memcpy(acc, m_one, W * sizeof(u64));

    if (q <= 2097151ULL) {
      // 2-bit MSB-to-LSB window: q, q^2, q^3 all strictly < 2^63.
      u64 q2 = q * q;
      u64 q_pow[4] = {1ULL, q, q2, q2 * q};

      i64 pos;
      if ((u_bits & 1ULL) == 1ULL) {
        mont_mul_u64_inplace(acc, q, nd, ctx);
        pos = static_cast<i64>(u_bits) - 2;
      } else {
        u64 w = (static_cast<u64>(get_bit(ud, u_bits - 1)) << 1) |
                static_cast<u64>(get_bit(ud, u_bits - 2));
        mont_mul_u64_inplace(acc, q_pow[w], nd, ctx);
        pos = static_cast<i64>(u_bits) - 3;
      }
      while (pos >= 1) {
        mont_sqr_inplace(acc, nd, ctx);
        mont_sqr_inplace(acc, nd, ctx);
        u64 w = (static_cast<u64>(get_bit(ud, static_cast<u64>(pos))) << 1) |
                static_cast<u64>(get_bit(ud, static_cast<u64>(pos - 1)));
        if (w != 0) {
          mont_mul_u64_inplace(acc, q_pow[w], nd, ctx);
        }
        pos -= 2;
      }
    } else {
      // 1-bit MSB-to-LSB fallback for huge q (> 2^21 - 1).
      mont_mul_u64_inplace(acc, q, nd, ctx);
      for (u64 i = u_bits - 1; i-- > 0;) {
        mont_sqr_inplace(acc, nd, ctx);
        if (get_bit(ud, i)) {
          mont_mul_u64_inplace(acc, q, nd, ctx);
        }
      }
    }

    if (eq_limbs(acc, m_one, W) || eq_limbs(acc, m_neg, W)) return true;
    for (u64 j = 1; j < nu; ++j) {
      mont_sqr_inplace(acc, nd, ctx);
      if (eq_limbs(acc, m_neg, W)) return true;
    }
    return false;
  }

  // -------------------- Full Miller-Bach Certification (Algorithm 1) --------------------
  bool miller_bach_certify(u64& out_H, u64& out_pi_H) {
    out_H = 0;
    out_pi_H = 0;

    // 1. Decompose n - 1 = 2^nu * u with u odd (n_ is odd and > 3).
    const size_t W = n_.len();
    const u64* nd = n_.data();
    u_.ensure_limbs(W);
    u64* ud = u_.data();

    // Since n is odd, n - 1 simply clears bit 0 of nd[0].
    u64 low0 = nd[0] - 1ULL;
    u64 nu = 0;
    size_t zero_limbs = 0;
    if (low0 != 0) {
      nu = ctz64(low0);
    } else {
      zero_limbs = 1;
      while (zero_limbs < W && nd[zero_limbs] == 0) ++zero_limbs;
      nu = static_cast<u64>(zero_limbs) * 64ULL + ctz64(nd[zero_limbs]);
    }
    size_t shift_limbs = static_cast<size_t>(nu >> 6);
    unsigned shift_bits = static_cast<unsigned>(nu & 63ULL);
    size_t u_limbs = W - shift_limbs;
    for (size_t i = 0; i < u_limbs; ++i) {
      u64 lo = (i + shift_limbs == 0) ? low0 : nd[i + shift_limbs];
      if (shift_bits == 0) {
        ud[i] = lo;
      } else {
        u64 hi = (i + shift_limbs + 1 < W) ? nd[i + shift_limbs + 1] : 0ULL;
        ud[i] = (lo >> shift_bits) | (hi << (64U - shift_bits));
      }
    }
    while (u_limbs > 0 && ud[u_limbs - 1] == 0) --u_limbs;
    u_.set_len(u_limbs);
    u64 u_bits = bit_length(u_);
    stats_.charge<StepKind::Control>(3ULL * W + 4ULL);

    // 2. Prepare Montgomery context once for this candidate n.
    MontCtx ctx = prepare_mont_ctx();

    // 3. Stage 1: Base-2 strong probable prime filter.
    if (!strong_prp_base2(u_bits, nu, ctx)) {
      return false;
    }

    // 4. Stage 2 & 3: Compute Bach horizon H and run segmented sieve on 64-bit LimbTapes.
    u64 H = compute_bach_horizon_pure_int();
    out_H = H;
    if (H < 2) return true;

    u64 S = isqrt_u64(H);
    if (S < 2) S = 2;
    size_t small_words = static_cast<size_t>((S + 64ULL) >> 6);
    small_sieve_.ensure_limbs(small_words);
    u64* sm = small_sieve_.data();
    std::memset(sm, 0, small_words * sizeof(u64));
    // Mark 0 and 1 as composite.
    sm[0] |= 3ULL;
    stats_.charge<StepKind::Sieve>(small_words + 2ULL);

    u64 root_S = isqrt_u64(S);
    for (u64 p = 2; p <= root_S; ++p) {
      if (((sm[p >> 6] >> (p & 63ULL)) & 1ULL) == 0ULL) {
        u64 marks = 0;
        for (u64 m = p * p; m <= S; m += p) {
          sm[m >> 6] |= (1ULL << (m & 63ULL));
          ++marks;
        }
        stats_.charge<StepKind::Sieve>(marks + 1ULL);
      }
    }

    // Test base primes q <= min(S, H).
    u64 limit_small = std::min(S, H);
    for (u64 q = 2; q <= limit_small; ++q) {
      if (((sm[q >> 6] >> (q & 63ULL)) & 1ULL) == 0ULL) {
        ++out_pi_H;
        if (divisible_by_small(n_, q)) return false;
        if (q != 2 && !strong_prp_base_q(q, u_bits, nu, ctx)) return false;
      }
    }
    stats_.charge<StepKind::Sieve>(small_words);

    // Segmented sieve over (S, H] in segments of length S.
    size_t seg_words = static_cast<size_t>((S + 63ULL) >> 6);
    seg_sieve_.ensure_limbs(seg_words);
    u64* sg = seg_sieve_.data();

    for (u64 low = S + 1; low <= H; low += S) {
      u64 high = std::min(H, low + S - 1);
      u64 seg_len = high - low + 1;
      size_t cur_words = static_cast<size_t>((seg_len + 63ULL) >> 6);
      std::memset(sg, 0, cur_words * sizeof(u64));

      u64 seg_marks = cur_words;
      for (u64 p = 2; p <= S; ++p) {
        if (((sm[p >> 6] >> (p & 63ULL)) & 1ULL) == 0ULL) {
          u64 start = ((low + p - 1) / p) * p;
          if (start < p * p) start = p * p;
          for (u64 m = start; m <= high; m += p) {
            u64 idx = m - low;
            sg[idx >> 6] |= (1ULL << (idx & 63ULL));
            ++seg_marks;
          }
        }
      }
      stats_.charge<StepKind::Sieve>(seg_marks + small_words);

      for (u64 idx = 0; idx < seg_len; ++idx) {
        if (((sg[idx >> 6] >> (idx & 63ULL)) & 1ULL) == 0ULL) {
          u64 q = low + idx;
          ++out_pi_H;
          if (divisible_by_small(n_, q)) return false;
          if (!strong_prp_base_q(q, u_bits, nu, ctx)) return false;
        }
      }
      stats_.charge<StepKind::Sieve>(cur_words);
    }

    return true;
  }

  MTMStats stats_;
  // 2 input tapes + 10 fixed work tapes = 12 fixed 64-bit LimbTapes.
  LimbTape N_, k_;
  LimbTape n_, u_, acc_, mont_one_, mont_neg_one_, prod_;
  LimbTape small_sieve_, seg_sieve_, tmp_, rem_buf_;
};

}  // namespace mtm64
