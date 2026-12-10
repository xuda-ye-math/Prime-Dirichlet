import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.Complex
import PrimeDirichletTM2.Model.Encodings
import PrimeDirichletTM2.Model.TargetFunctions

/-!
# Basic Arithmetic, Encoding Bit-Lengths, Bézout Witnesses, and Exact Rational Rounding

This module formalizes the foundational number-theoretic lemmas of `Paper/main.tex` aligned with
`PrimeDirichletTM2.Model.bitLen` and the exact-width input encodings of
`PrimeDirichletTM2.Model.Encodings`:

1. **Binary bit-length and exact-width input encoding lengths** (Section 3):
   - `bitLen_pos`, `two_pow_bitLen_sub_one_le`, `lt_two_pow_bitLen`, `bitLen_mono`, `bitLen_le_iff`,
     `two_le_bitLen`, `log_bitLen_pos`, `log_lt_bitLen`.
   - `encodeAPInput_length`, `encodePiAPInput_length`, `encodeNatGe2_length`,
     `encodeEvenGe4_length`, `encodeGoldbachPrefixInput_length`, `encodeAffineSpec_length`.
2. **Bounded Bézout witness bijection and Ramanujan-sum Möbius identity** (Lemma 2, `lem:bezout`):
   - `bezoutWitnesses`, `mem_bezoutWitnesses`, `bezout_unique_iff`,
     `ramanujan_sum_range_eq_moebius`, `ramanujan_sum_eq_moebius`, and `moebius_eq_bezout_sum`.
3. **Least common multiple bound and exact rational rounding** (Lemma 7, `lem:rounding`):
   - `L_M`, `L_M_eq_lcmUpto`, `dvd_L_M`, `L_M_pos`, Chebyshev's bound `L_M_le_four_pow`
     (for all `M : ℕ`), `L_M_le_two_pow_two_mul`, and `exact_rational_rounding`.
-/

namespace PrimeDirichletTM2.NumberTheory

open scoped ArithmeticFunction.Moebius
open Finset PrimeDirichletTM2.Model

/-! ## Section 1: Binary Bit-Length and Exact-Width Encoding Lengths -/

@[simp]
theorem bitLen_pos (N : ℕ) : 0 < bitLen N := Nat.succ_pos _

theorem two_pow_bitLen_sub_one_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ (bitLen N - 1) ≤ N := by
  simpa [bitLen] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)

theorem lt_two_pow_bitLen (N : ℕ) : N < 2 ^ bitLen N := by
  simpa [bitLen] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) N

theorem bitLen_mono : Monotone bitLen :=
  fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem bitLen_le_iff {N k : ℕ} (hN : 1 ≤ N) : bitLen N ≤ k ↔ N < 2 ^ k := by
  constructor
  · intro h
    exact lt_of_lt_of_le (lt_two_pow_bitLen N) (Nat.pow_le_pow_right (by decide) h)
  · intro h
    have hlog : Nat.log 2 N < k :=
      Nat.log_lt_of_lt_pow (Nat.ne_of_gt hN) h
    simpa [bitLen] using Nat.succ_le_of_lt hlog

theorem two_le_bitLen {N : ℕ} (hN : 2 ≤ N) : 2 ≤ bitLen N := by
  unfold bitLen
  have : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  omega

theorem log_bitLen_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (bitLen N : ℝ) := by
  apply Real.log_pos
  have : 2 ≤ bitLen N := two_le_bitLen hN
  exact_mod_cast (by omega : 1 < bitLen N)

theorem log_lt_bitLen {N : ℕ} (hN : 2 ≤ N) : Real.log (N : ℝ) < (bitLen N : ℝ) := by
  have hN_lt : N < 2 ^ bitLen N := lt_two_pow_bitLen N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlt_real : (N : ℝ) < (2 : ℝ) ^ bitLen N := by exact_mod_cast hN_lt
  have hlog_lt : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ bitLen N) :=
    Real.log_lt_log hN_pos hlt_real
  rw [Real.log_pow] at hlog_lt
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hM_nonneg : (0 : ℝ) ≤ (bitLen N : ℝ) := Nat.cast_nonneg _
  have hmul : (bitLen N : ℝ) * Real.log 2 ≤ (bitLen N : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog2 hM_nonneg
  linarith

@[simp]
theorem fixedWidthBits_length (w n : ℕ) : (fixedWidthBits w n).length = w := by
  simp [fixedWidthBits]

@[simp]
theorem encodeAPInput_length (x : APInput) : (encodeAPInput x).length = x.M := by
  simp [encodeAPInput]

@[simp]
theorem encodePiAPInput_length (x : PiAPInput) : (encodePiAPInput x).length = x.M := by
  simp [encodePiAPInput]

@[simp]
theorem encodeNatGe2_length (x : NatGe2) : (encodeNatGe2 x).length = x.M := by
  simp [encodeNatGe2]

@[simp]
theorem encodeEvenGe4_length (x : EvenGe4) : (encodeEvenGe4 x).length = x.M := by
  simp [encodeEvenGe4]

@[simp]
theorem encodeGoldbachPrefixInput_length (x : GoldbachPrefixInput) :
    (encodeGoldbachPrefixInput x).length = x.M := by
  simp [encodeGoldbachPrefixInput]

@[simp]
theorem encodeAffineSpec_length {r : ℕ} (x : AffineSpec r) :
    (encodeAffineSpec x).length = (2 * r + 1) * (x.M + 1) + r := by
  simp only [encodeAffineSpec, List.length_append, fixedWidthBits_length, List.length_flatMap,
    List.length_singleton, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

/-! ## Section 2: Lemma 2 (`lem:bezout`) — Bounded Bézout Witnesses and Möbius Identity -/

/-- The finite set of bounded Bézout witness triples `(h, u, v)` for modulus `d`:
`1 ≤ h < d`, `1 ≤ u < d`, `0 ≤ v < h`, and `u * h = v * d + 1`. -/
def bezoutWitnesses (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico 1 d) ×ˢ ((Finset.Ico 1 d) ×ˢ (Finset.range d))).filter
    (fun w => w.2.2 < w.1 ∧ w.2.1 * w.1 = w.2.2 * d + 1)

theorem mem_bezoutWitnesses {d h u v : ℕ} :
    (h, u, v) ∈ bezoutWitnesses d ↔
      1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1 := by
  simp only [bezoutWitnesses, mem_filter, mem_product, mem_Ico, mem_range]
  constructor
  · rintro ⟨⟨⟨hh1, hh2⟩, ⟨⟨hu1, hu2⟩, _⟩⟩, hv, heq⟩
    exact ⟨hh1, hh2, hu1, hu2, hv, heq⟩
  · rintro ⟨hh1, hh2, hu1, hu2, hv, heq⟩
    exact ⟨⟨⟨hh1, hh2⟩, ⟨⟨hu1, hu2⟩, lt_trans hv hh2⟩⟩, hv, heq⟩

/-- Lemma 2, Part 1 (`lem:bezout`): for `d ≥ 2` and `1 ≤ h < d`, `h` is coprime to `d` if and only
if there exists a unique pair `(u, v)` with `1 ≤ u < d`, `0 ≤ v < h`, and `u * h = v * d + 1`. -/
theorem bezout_unique_iff {d h : ℕ} (hd : 2 ≤ d) (hh1 : 1 ≤ h) (_hh2 : h < d) :
    Nat.Coprime h d ↔
      ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ p.1 < d ∧ p.2 < h ∧ p.1 * h = p.2 * d + 1 := by
  constructor
  · intro hcop
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    have hbez : (h : ℤ) * Nat.gcdA h d + (d : ℤ) * Nat.gcdB h d = 1 := by
      have := Nat.gcd_eq_gcd_ab h d
      rw [hcop.gcd_eq_one] at this
      exact this.symm
    let uZ : ℤ := Nat.gcdA h d % (d : ℤ)
    have huZ_nonneg : 0 ≤ uZ := Int.emod_nonneg _ (ne_of_gt hd_pos)
    have huZ_lt : uZ < (d : ℤ) := Int.emod_lt_of_pos _ hd_pos
    let u : ℕ := uZ.toNat
    have hu_cast : (u : ℤ) = uZ := Int.toNat_of_nonneg huZ_nonneg
    have hu_lt : u < d := by omega
    have hmodZ : ((u : ℤ) * (h : ℤ)) % (d : ℤ) = 1 % (d : ℤ) := by
      have h1 : (u : ℤ) * (h : ℤ) % (d : ℤ) = (Nat.gcdA h d * (h : ℤ)) % (d : ℤ) := by
        rw [hu_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [h1]
      have h2 : Nat.gcdA h d * (h : ℤ) = 1 - (d : ℤ) * Nat.gcdB h d := by linarith
      rw [h2, sub_eq_add_neg, neg_mul_eq_mul_neg, Int.add_mul_emod_self_left]
    have hmod_one : (u * h) % d = 1 := by
      have h1d : (1 : ℤ) % (d : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1d] at hmodZ
      have hcast : (((u * h) % d : ℕ) : ℤ) = 1 := by
        simpa [Nat.cast_mul] using hmodZ
      exact_mod_cast hcast
    have hu1 : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0, zero_mul, Nat.zero_mod] at hmod_one
      omega
    let v : ℕ := (u * h) / d
    have huv : u * h = v * d + 1 := by
      have hdiv := Nat.div_add_mod (u * h) d
      rw [hmod_one, mul_comm d v] at hdiv
      exact hdiv.symm
    have hv : v < h := by
      have hmul : v * d < h * d := by
        have h1 : u * h < d * h := Nat.mul_lt_mul_of_pos_right hu_lt (by omega)
        rw [mul_comm d h] at h1
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    refine ⟨(u, v), ⟨hu1, hu_lt, hv, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨_, hu'_lt, _, hu'v'⟩
    dsimp only at hu'_lt hu'v'
    have hmod' : u' * h ≡ u * h [MOD d] := by
      change (u' * h) % d = (u * h) % d
      rw [hu'v', huv]
      simp [Nat.add_mod, Nat.mul_mod_left]
    have hu_mod : u' ≡ u [MOD d] := hmod'.cancel_right_of_coprime hcop.symm
    have hu_eq : u' = u := by
      change u' % d = u % d at hu_mod
      rwa [Nat.mod_eq_of_lt hu'_lt, Nat.mod_eq_of_lt hu_lt] at hu_mod
    have hv_eq : v' = v := by
      rw [hu_eq, huv] at hu'v'
      have : v' * d = v * d := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    exact Prod.ext hu_eq hv_eq
  · rintro ⟨⟨u, v⟩, ⟨_, _, _, huv⟩, _⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg1 : Nat.gcd h d ∣ u * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h d) u
    have hg2 : Nat.gcd h d ∣ v * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) v
    rw [huv] at hg1
    exact (Nat.dvd_add_right hg2).mp hg1

/-- Helper: the full exponential sum `∑_{k=0}^{n-1} e^{2πik/n}` equals `1` if `n = 1` and `0`
if `n ≥ 2`. -/
private theorem sum_exp_range (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      if n = 1 then 1 else 0 := by
  by_cases h1 : n = 1
  · subst h1
    simp
  · rw [ite_eq_right h1]
    have hgt : 1 < n := by omega
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
      Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    exact hprim.geom_sum_eq_zero hgt

/-- Helper: grouping `k ∈ [0, n)` by `d = n / gcd(k, n)` partitions the full exponential sum
into the divisor sum of coprime exponential sums. -/
private theorem sum_divisors_coprime_exp (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors,
      ∑ h ∈ (Finset.range d).filter (fun h => Nat.Coprime h d),
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)) =
      ∑ k ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [Finset.sum_sigma' (f := fun (d h : ℕ) =>
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)))]
  refine Finset.sum_bij (fun p _ => p.2 * (n / p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨d, h⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hp ⊢
    rcases hp with ⟨⟨hd_dvd, _⟩, ⟨hh_lt, _⟩⟩
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)
    calc h * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hh_lt hq_pos
      _ = n := Nat.mul_div_cancel' hd_dvd
  · rintro ⟨d₁, h₁⟩ hp₁ ⟨d₂, h₂⟩ hp₂ heq
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hd₁, _⟩, ⟨_, hcop₁⟩⟩
    rcases hp₂ with ⟨⟨hd₂, _⟩, ⟨_, hcop₂⟩⟩
    have hgcd₁ : Nat.gcd (h₁ * (n / d₁)) n = n / d₁ := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hd₁]
      rw [Nat.gcd_mul_right, hcop₁.gcd_eq_one, one_mul]
    have hgcd₂ : Nat.gcd (h₂ * (n / d₂)) n = n / d₂ := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hd₂]
      rw [Nat.gcd_mul_right, hcop₂.gcd_eq_one, one_mul]
    have hq_eq : n / d₁ = n / d₂ := by
      rw [← hgcd₁, heq, hgcd₂]
    have hq₁_pos : 0 < n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd hn hd₁) (Nat.pos_of_dvd_of_pos hd₁ hn)
    have hd_eq : d₁ = d₂ := by
      have hmul : d₁ * (n / d₁) = d₂ * (n / d₁) := by
        rw [Nat.mul_div_cancel' hd₁, hq_eq, Nat.mul_div_cancel' hd₂]
      exact Nat.eq_of_mul_eq_mul_right hq₁_pos hmul
    subst hd_eq
    have hh_eq : h₁ = h₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos heq
    subst hh_eq
    rfl
  · intro k hk
    simp only [mem_range] at hk
    let g := Nat.gcd k n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hn
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right k n
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k n
    let d := n / g
    let h := k / g
    have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hg_dvd_n
    have hnd : n / d = g := Nat.div_div_self hg_dvd_n (Nat.ne_of_gt hn)
    refine ⟨⟨d, h⟩, ?_, ?_⟩
    · simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range]
      refine ⟨⟨hd_dvd, Nat.ne_of_gt hn⟩, ?_, Nat.coprime_div_gcd_div_gcd hg_pos⟩
      have : h * g < d * g := by
        rw [Nat.div_mul_cancel hg_dvd_k, Nat.div_mul_cancel hg_dvd_n]
        exact hk
      exact Nat.lt_of_mul_lt_mul_right this
    · dsimp only
      rw [hnd, Nat.div_mul_cancel hg_dvd_k]
  · rintro ⟨d, h⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hp
    rcases hp with ⟨⟨hd_dvd, _⟩, _⟩
    have hq_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)
    have hq_ne : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hn_eq : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    congr 1
    rw [Nat.cast_mul, hn_eq]
    field_simp [hq_ne]

/-- Ramanujan's sum identity `c_d(1) = μ(d)` for all `d ≥ 1` (over `Finset.range d`). -/
theorem ramanujan_sum_range_eq_moebius {d : ℕ} (hd : 0 < d) :
    (ArithmeticFunction.moebius d : ℂ) =
      ∑ h ∈ (Finset.range d).filter (fun h => Nat.Coprime h d),
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)) := by
  let f : ℕ → ℂ := fun n =>
    ∑ h ∈ (Finset.range n).filter (fun h => Nat.Coprime h n),
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ))
  let g : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  have hfg : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n := by
    intro n hn
    dsimp only [f, g]
    rw [sum_divisors_coprime_exp n hn, sum_exp_range n hn]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) d hd
  have hsum : ∑ x ∈ d.divisorsAntidiagonal, (μ x.1 : ℂ) * g x.2 = (μ d : ℂ) := by
    rw [Finset.sum_eq_single (d, 1)]
    · simp [g]
    · rintro ⟨a, b⟩ hab hne
      simp only [Nat.mem_divisorsAntidiagonal] at hab
      have hb1 : b ≠ 1 := by
        intro hb
        apply hne
        rw [hb, mul_one] at hab
        exact Prod.ext hab.1 hb
      simp [g, hb1]
    · intro hnot
      exfalso
      apply hnot
      simp [Nat.mem_divisorsAntidiagonal, Nat.ne_of_gt hd]
  exact hsum.symm.trans hinv

/-- Lemma 2, Part 2a (`lem:bezout`): Ramanujan's sum over coprime residues `1 ≤ h < d` equals
the Möbius function `μ(d)` for `d ≥ 2`. -/
theorem ramanujan_sum_eq_moebius {d : ℕ} (hd : 2 ≤ d) :
    (ArithmeticFunction.moebius d : ℂ) =
      ∑ h ∈ (Finset.Ico 1 d).filter (fun h => Nat.Coprime h d),
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)) := by
  rw [ramanujan_sum_range_eq_moebius (by omega)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext h
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hlt, hcop⟩
    have hne : h ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      omega
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hne, hlt⟩, hcop⟩
  · rintro ⟨⟨_, hlt⟩, hcop⟩
    exact ⟨hlt, hcop⟩

/-- Lemma 2, Part 2b (`lem:bezout`): Witness-indexed Möbius identity over `bezoutWitnesses d`
for `d ≥ 2`. -/
theorem moebius_eq_bezout_sum {d : ℕ} (hd : 2 ≤ d) :
    (ArithmeticFunction.moebius d : ℂ) =
      ∑ w ∈ bezoutWitnesses d,
        Complex.exp (2 * Real.pi * Complex.I * (w.1 : ℂ) / (d : ℂ)) := by
  rw [ramanujan_sum_eq_moebius hd]
  symm
  refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
  · rintro ⟨h, u, v⟩ hw
    rw [mem_bezoutWitnesses] at hw
    rcases hw with ⟨hh1, hh2, hu1, hu2, hv, huv⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨hh1, hh2⟩, (bezout_unique_iff hd hh1 hh2).mpr ?_⟩
    have hcop : Nat.Coprime h d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hg1 : Nat.gcd h d ∣ u * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h d) u
      have hg2 : Nat.gcd h d ∣ v * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) v
      rw [huv] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    exact (bezout_unique_iff hd hh1 hh2).mp hcop
  · rintro ⟨h₁, u₁, v₁⟩ hw₁ ⟨h₂, u₂, v₂⟩ hw₂ heq
    dsimp only at heq
    subst heq
    rw [mem_bezoutWitnesses] at hw₁ hw₂
    rcases hw₁ with ⟨hh1, hh2, hu1, hu2, hv1, huv1⟩
    rcases hw₂ with ⟨_, _, hu1', hu2', hv2, huv2⟩
    have hcop : Nat.Coprime h₁ d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hg1 : Nat.gcd h₁ d ∣ u₁ * h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h₁ d) u₁
      have hg2 : Nat.gcd h₁ d ∣ v₁ * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h₁ d) v₁
      rw [huv1] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    obtain ⟨p, _, huniq⟩ := (bezout_unique_iff hd hh1 hh2).mp hcop
    have hp₁ : (u₁, v₁) = p := huniq (u₁, v₁) ⟨hu1, hu2, hv1, huv1⟩
    have hp₂ : (u₂, v₂) = p := huniq (u₂, v₂) ⟨hu1', hu2', hv2, huv2⟩
    have huv_eq : (u₁, v₁) = (u₂, v₂) := hp₁.trans hp₂.symm
    exact Prod.ext rfl huv_eq
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    rcases hh with ⟨⟨hh1, hh2⟩, hcop⟩
    obtain ⟨⟨u, v⟩, ⟨hu1, hu2, hv, huv⟩, _⟩ := (bezout_unique_iff hd hh1 hh2).mp hcop
    exact ⟨(h, u, v), mem_bezoutWitnesses.mpr ⟨hh1, hh2, hu1, hu2, hv, huv⟩, rfl⟩
  · intro _ _
    rfl

/-! ## Section 3: Lemma 7 (`lem:rounding`) — LCM Bound and Exact Rational Rounding -/

/-- The least common multiple `L_M := lcm(1, 2, …, M)`. -/
def L_M (M : ℕ) : ℕ := (Finset.Icc 1 M).lcm id

theorem L_M_eq_lcmUpto (M : ℕ) : L_M M = Nat.lcmUpto M := rfl

theorem dvd_L_M {M m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ M) : m ∣ L_M M :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)

theorem L_M_pos (M : ℕ) : 0 < L_M M := Nat.lcmUpto_pos M

/-- Key divisibility step for Chebyshev's bound: for `1 ≤ a ≤ b`,
`L_M (a + b) ∣ L_M b * Nat.choose (a + b) a`. -/
private theorem L_M_add_dvd_mul_choose {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    L_M (a + b) ∣ L_M b * Nat.choose (a + b) a := by
  have h1 : L_M (a + b) ≠ 0 := Nat.ne_of_gt (L_M_pos _)
  have h2 : L_M b * Nat.choose (a + b) a ≠ 0 :=
    Nat.mul_ne_zero (Nat.ne_of_gt (L_M_pos _)) (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b)))
  rw [← Nat.factorization_prime_le_iff_dvd h1 h2]
  intro p hp
  rw [Nat.factorization_mul (Nat.ne_of_gt (L_M_pos _))
      (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b))), Finsupp.coe_add, Pi.add_apply]
  rw [L_M_eq_lcmUpto, L_M_eq_lcmUpto, Nat.factorization_lcmUpto _ hp,
      Nat.factorization_lcmUpto _ hp]
  set c := p.log (a + b)
  set r := p.log b
  by_cases hcr : c ≤ r
  · exact le_trans hcr (Nat.le_add_right _ _)
  · push Not at hcr
    have hc_pos : 1 ≤ c := by omega
    have hc_le : c ≤ r + 1 := by
      by_contra hbig
      push Not at hbig
      have hpow_le : p ^ (r + 2) ≤ a + b := by
        calc p ^ (r + 2) ≤ p ^ c := Nat.pow_le_pow_right hp.pos hbig
          _ ≤ a + b := Nat.pow_log_le_self p (by omega)
      have hab_le : a + b ≤ p * b := by
        calc a + b ≤ b + b := Nat.add_le_add_right hab b
          _ = 2 * b := (two_mul b).symm
          _ ≤ p * b := Nat.mul_le_mul_right b hp.two_le
      have hpr1 : p ^ (r + 1) ≤ b := by
        have hmul : p * p ^ (r + 1) ≤ p * b := by
          calc p * p ^ (r + 1) = p ^ (r + 2) := by ring
            _ ≤ a + b := hpow_le
            _ ≤ p * b := hab_le
        exact Nat.le_of_mul_le_mul_left hmul hp.pos
      have hr1 : r + 1 ≤ r := Nat.le_log_of_pow_le hp.one_lt hpr1
      omega
    have hpc_le : p ^ c ≤ a + b := Nat.pow_log_le_self p (by omega)
    have hb_lt : b < p ^ c := Nat.lt_pow_of_log_lt hp.one_lt hcr
    have ha_lt : a < p ^ c := lt_of_le_of_lt hab hb_lt
    have hchoose_pos : 1 ≤ (Nat.choose (a + b) a).factorization p := by
      rw [add_comm a b, Nat.factorization_choose' hp (Nat.lt_succ_self (p.log (b + a)))]
      rw [add_comm b a]
      have hmem : c ∈ {i ∈ Finset.Ico 1 (c + 1) | p ^ i ≤ a % p ^ i + b % p ^ i} := by
        simp only [mem_filter, mem_Ico]
        refine ⟨⟨hc_pos, Nat.lt_succ_self c⟩, ?_⟩
        rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
        exact hpc_le
      exact Finset.one_le_card.mpr ⟨c, hmem⟩
    omega

/-- Chebyshev's elementary upper bound (Lemma 7, Part 1): `lcm(1, …, M) ≤ 4^M` for all `M : ℕ`. -/
theorem L_M_le_four_pow : ∀ M : ℕ, L_M M ≤ 4 ^ M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases M with _ | M
    · decide
    · rcases M.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rcases m with _ | m
        · decide
        · have hstep := L_M_add_dvd_mul_choose (a := m + 1) (b := m + 2) (by omega) (by omega)
          have hadd : m + 1 + (m + 2) = m + 1 + (m + 1) + 1 := by omega
          rw [hadd] at hstep
          have hle : L_M (m + 1 + (m + 1) + 1) ≤
              L_M (m + 2) * Nat.choose (2 * (m + 1) + 1) (m + 1) := by
            have h1 := Nat.le_of_dvd
              (Nat.mul_pos (L_M_pos _) (Nat.choose_pos (by omega))) hstep
            rwa [show m + 1 + (m + 1) + 1 = 2 * (m + 1) + 1 by omega] at h1 ⊢
          have hih : L_M (m + 2) ≤ 4 ^ (m + 2) := ih (m + 2) (by omega)
          have hch : Nat.choose (2 * (m + 1) + 1) (m + 1) ≤ 4 ^ (m + 1) :=
            Nat.choose_middle_le_pow (m + 1)
          calc L_M (m + 1 + (m + 1) + 1)
              ≤ L_M (m + 2) * Nat.choose (2 * (m + 1) + 1) (m + 1) := hle
            _ ≤ 4 ^ (m + 2) * 4 ^ (m + 1) := Nat.mul_le_mul hih hch
            _ = 4 ^ (m + 1 + (m + 1) + 1) := by
                rw [← pow_add, show m + 2 + (m + 1) = m + 1 + (m + 1) + 1 by omega]
      · have hstep := L_M_add_dvd_mul_choose (a := m + 1) (b := m + 1) (by omega) le_rfl
        have hadd : m + 1 + (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hadd] at hstep
        have hle : L_M (2 * m + 1 + 1) ≤ L_M (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
          have h1 := Nat.le_of_dvd
            (Nat.mul_pos (L_M_pos _) (Nat.choose_pos (by omega))) hstep
          rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1 ⊢
        have hih : L_M (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have hch : Nat.choose (2 * (m + 1)) (m + 1) ≤ 4 ^ (m + 1) := by
          calc Nat.choose (2 * (m + 1)) (m + 1)
              ≤ ∑ k ∈ Finset.range (2 * (m + 1) + 1), Nat.choose (2 * (m + 1)) k :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            _ = 2 ^ (2 * (m + 1)) := Nat.sum_range_choose (2 * (m + 1))
            _ = 4 ^ (m + 1) := by rw [pow_mul]; norm_num
        calc L_M (2 * m + 1 + 1)
            ≤ L_M (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := hle
          _ ≤ 4 ^ (m + 1) * 4 ^ (m + 1) := Nat.mul_le_mul hih hch
          _ = 4 ^ (2 * m + 1 + 1) := by
              rw [← pow_add, show m + 1 + (m + 1) = 2 * m + 1 + 1 by omega]

theorem L_M_le_two_pow_two_mul (M : ℕ) : L_M M ≤ 2 ^ (2 * M) := by
  calc L_M M ≤ 4 ^ M := L_M_le_four_pow M
    _ = 2 ^ (2 * M) := by rw [pow_mul]; norm_num

/-- Lemma 7, Part 2 (`lem:rounding`): Exact rational rounding via `L_M^r`.
If `L_M^r * S` is an integer and `‖S_hat - S‖ ≤ 1 / (4 * L_M^r)`, then rounding
`L_M^r * Re(S_hat)` and dividing by `L_M^r` recovers `S` exactly. -/
theorem exact_rational_rounding {M r : ℕ} {S : ℚ} {S_hat : ℂ}
    (hz : ∃ z : ℤ, ((L_M M : ℚ) ^ r) * S = z)
    (herr : ‖S_hat - (S : ℂ)‖ ≤ 1 / (4 * ((L_M M : ℝ) ^ r))) :
    ((round (((L_M M : ℝ) ^ r) * S_hat.re) : ℚ) / ((L_M M : ℚ) ^ r)) = S := by
  obtain ⟨z, hz⟩ := hz
  have hL_pos_nat : 0 < (L_M M) ^ r := pow_pos (L_M_pos M) r
  have hL_pos_real : (0 : ℝ) < (L_M M : ℝ) ^ r := by exact_mod_cast hL_pos_nat
  have hL_ne_rat : ((L_M M : ℚ) ^ r) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL_pos_nat)
  have hre : |S_hat.re - (S : ℝ)| ≤ 1 / (4 * (L_M M : ℝ) ^ r) := by
    calc |S_hat.re - (S : ℝ)| = |(S_hat - (S : ℂ)).re| := by simp
      _ ≤ ‖S_hat - (S : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / (4 * (L_M M : ℝ) ^ r) := herr
  have hz_real : ((L_M M : ℝ) ^ r) * (S : ℝ) = (z : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ)) hz
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast] using hq
  have hscaled : |((L_M M : ℝ) ^ r) * S_hat.re - (z : ℝ)| ≤ 1 / 4 := by
    calc |((L_M M : ℝ) ^ r) * S_hat.re - (z : ℝ)|
        = |((L_M M : ℝ) ^ r) * S_hat.re - ((L_M M : ℝ) ^ r) * (S : ℝ)| := by rw [hz_real]
      _ = |((L_M M : ℝ) ^ r) * (S_hat.re - (S : ℝ))| := by rw [← mul_sub]
      _ = ((L_M M : ℝ) ^ r) * |S_hat.re - (S : ℝ)| := by
          rw [abs_mul, abs_of_pos hL_pos_real]
      _ ≤ ((L_M M : ℝ) ^ r) * (1 / (4 * (L_M M : ℝ) ^ r)) :=
          mul_le_mul_of_nonneg_left hre hL_pos_real.le
      _ = 1 / 4 := by field_simp [ne_of_gt hL_pos_real]
  have habs := abs_sub_le_iff.mp hscaled
  have hround : round (((L_M M : ℝ) ^ r) * S_hat.re) = z := by
    rw [round_eq_iff]
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  rw [hround, ← hz, mul_div_cancel_left₀ S hL_ne_rat]

end PrimeDirichletTM2.NumberTheory
