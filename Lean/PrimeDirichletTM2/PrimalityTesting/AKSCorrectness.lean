import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Pure Mathematical Correctness of the AKS (2004) Primality Test

Formalizes the complete, unconditional mathematical correctness of the
Agrawal–Kayal–Saxena (2004) deterministic primality test:

1. **Nair's LCM lower bound (`lcm_Icc_ge_two_pow`)**:
   `2 ^ m ≤ (Finset.Icc 1 m).lcm id` for every `m ≥ 7`, proved elementarily via the
   rational Beta identity without calculus or real analysis.
2. **Existence of small `r` with large multiplicative order (`aks_order_r_bound`)**:
   for every `n ≥ 2`, there exists `r` with `2 ≤ r ≤ max 3 ((Nat.log2 n + 1)^5 + 1)` such that
   either `n` has a nontrivial divisor `≤ r` or `Nat.Coprime n r ∧ orderOf (n : ZMod r) > (Nat.log2 n + 1)^2`.
3. **Executable cyclic-polynomial arithmetic (`polyPowModCyclic`)**:
   computes `(X + a)^e mod (X^r - 1)` over `ZMod n` via binary exponentiation on `Fin r → ZMod n`,
   proved equivalent to arithmetic in `(ZMod n)[X] ⧸ Ideal.span {X^r - 1}`.
4. **Pure-math AKS decision procedure (`aksCheck`)** and its complete correctness:
   - `aks_prime_passes`: `Nat.Prime n → aksCheck n = true`;
   - `aks_composite_fails`: `aksCheck n = true → Nat.Prime n`;
   - `aksCheck_iff_prime`: `aksCheck n = true ↔ Nat.Prime n`.
-/

open Finset BigOperators Polynomial

namespace PrimeDirichletTM2.TM2.PrimalityTesting

/-! ## Section 1: Nair's Elementary LCM Lower Bound (`lcm(1..m) ≥ 2^m` for `m ≥ 7`) -/

section NairLCM

/-- Rational Beta identity:
`∑_{j=0}^{b} (-1)^j * C(b, j) / (a + j + 1) = a! * b! / (a + b + 1)!`. -/
lemma rat_beta_identity (b : ℕ) :
    ∀ a : ℕ,
      (∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ j * (Nat.choose b j : ℚ)) / ((a + j + 1 : ℕ) : ℚ)) =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℚ) /
        ((Nat.factorial (a + b + 1) : ℕ) : ℚ) := by
  induction b with
  | zero =>
    intro a
    simp [Nat.factorial_succ]
    field_simp
  | succ b ih =>
    intro a
    have hsplit :
        (∑ j ∈ Finset.range (b + 2),
          ((-1 : ℚ) ^ j * (Nat.choose (b + 1) j : ℚ)) / ((a + j + 1 : ℕ) : ℚ)) =
        (∑ j ∈ Finset.range (b + 1),
          ((-1 : ℚ) ^ j * (Nat.choose b j : ℚ)) / ((a + j + 1 : ℕ) : ℚ)) -
        (∑ j ∈ Finset.range (b + 1),
          ((-1 : ℚ) ^ j * (Nat.choose b j : ℚ)) / (((a + 1) + j + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, add_zero]
      have hterm :
          (∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose (b + 1) (j + 1) : ℚ)) /
              ((a + (j + 1) + 1 : ℕ) : ℚ)) =
          (∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose b (j + 1) : ℚ)) /
              ((a + (j + 1) + 1 : ℕ) : ℚ)) -
          (∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ j * (Nat.choose b j : ℚ)) /
              (((a + 1) + j + 1 : ℕ) : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        have ha : (a + (j + 1) + 1 : ℕ) = (a + 1) + j + 1 := by omega
        rw [ha]
        ring
      rw [hterm]
      have hfirst :
          (∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ j * (Nat.choose b j : ℚ)) / ((a + j + 1 : ℕ) : ℚ)) =
          (∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose b (j + 1) : ℚ)) /
              ((a + (j + 1) + 1 : ℕ) : ℚ)) +
          1 / ((a + 1 : ℕ) : ℚ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, add_zero]
        congr 1
        rw [Finset.sum_range_succ]
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
        simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
      linarith
    rw [hsplit, ih a, ih (a + 1)]
    have hfac1 : (Nat.factorial (a + 1) : ℚ) = (a + 1 : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (Nat.factorial (b + 1) : ℚ) = (b + 1 : ℚ) * (Nat.factorial b : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac3 : (Nat.factorial (a + (b + 1) + 1) : ℚ) =
        ((a + b + 2 : ℕ) : ℚ) * (Nat.factorial (a + b + 1) : ℚ) := by
      have heq : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ]; push_cast; ring
    have hfac4 : (Nat.factorial (a + 1 + b + 1) : ℚ) =
        ((a + b + 2 : ℕ) : ℚ) * (Nat.factorial (a + b + 1) : ℚ) := by
      have heq : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ]; push_cast; ring
    have hne1 : ((Nat.factorial (a + b + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((a + b + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hfac1 hfac2 hfac3 hfac4 ⊢
    rw [hfac1, hfac2, hfac3, hfac4]
    field_simp
    ring

/-- The LCM of `1..m` is always positive. -/
lemma lcm_Icc_pos (m : ℕ) : 0 < (Finset.Icc 1 m).lcm id := by
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro x hx
  simp only [Finset.mem_Icc, id_eq] at hx ⊢
  omega

/-- Divisibility form of Nair's lemma: `(a + b + 1) * C(a + b, a) ∣ lcm(1..a+b+1)`. -/
lemma mul_choose_dvd_lcm_Icc (a b : ℕ) :
    (a + b + 1) * Nat.choose (a + b) a ∣ (Finset.Icc 1 (a + b + 1)).lcm id := by
  set D := (Finset.Icc 1 (a + b + 1)).lcm id with hD_def
  -- Multiply the rational Beta identity by D to obtain an integer.
  let S : ℤ :=
    ∑ j ∈ Finset.range (b + 1),
      (-1 : ℤ) ^ j * (Nat.choose b j : ℤ) * ((D / (a + j + 1) : ℕ) : ℤ)
  have hS_rat : (S : ℚ) = (D : ℚ) *
      (((Nat.factorial a * Nat.factorial b : ℕ) : ℚ) /
        ((Nat.factorial (a + b + 1) : ℕ) : ℚ)) := by
    rw [← rat_beta_identity b a, Finset.mul_sum]
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdvd : a + j + 1 ∣ D := by
      have hmem : a + j + 1 ∈ Finset.Icc 1 (a + b + 1) := by
        simp only [Finset.mem_Icc]; omega
      exact Finset.dvd_lcm hmem
    have hdiv : ((D / (a + j + 1) : ℕ) : ℚ) = (D : ℚ) / ((a + j + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    rw [hdiv]
    ring
  -- Express (a + b + 1)! / (a! * b!) = (a + b + 1) * C(a + b, a).
  have hcomb : (a + b + 1) * Nat.choose (a + b) a * (Nat.factorial a * Nat.factorial b) =
      Nat.factorial (a + b + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.factorial_succ]
    calc (a + b + 1) * Nat.choose (a + b) a * (Nat.factorial a * Nat.factorial b)
        = (a + b + 1) * (Nat.choose (a + b) a * Nat.factorial a * Nat.factorial b) := by ring
      _ = (a + b + 1) * Nat.factorial (a + b) := by rw [h1]
  have hD_eq : (D : ℤ) = S * (((a + b + 1) * Nat.choose (a + b) a : ℕ) : ℤ) := by
    have hq : (D : ℚ) = (S : ℚ) * (((a + b + 1) * Nat.choose (a + b) a : ℕ) : ℚ) := by
      rw [hS_rat]
      have hcomb_q :
          (((a + b + 1) * Nat.choose (a + b) a : ℕ) : ℚ) *
            ((Nat.factorial a * Nat.factorial b : ℕ) : ℚ) =
          ((Nat.factorial (a + b + 1) : ℕ) : ℚ) := by
        exact_mod_cast hcomb
      have hne1 : ((Nat.factorial (a + b + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((Nat.factorial a * Nat.factorial b : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      linarith [mul_comm (D : ℚ) ((Nat.factorial (a + b + 1) : ℕ) : ℚ),
        congrArg ((D : ℚ) * ·) hcomb_q]
    exact_mod_cast hq
  have hS_nonneg : 0 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℤ) < (((a + b + 1) * Nat.choose (a + b) a : ℕ) : ℤ) := by
      have hc : 0 < Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
      positivity
    have hneg : S * (((a + b + 1) * Nat.choose (a + b) a : ℕ) : ℤ) < 0 :=
      mul_neg_of_neg_of_pos hlt hpos
    linarith [Int.natCast_nonneg D]
  refine ⟨S.toNat, ?_⟩
  have hD_nat : (D : ℤ) = (((a + b + 1) * Nat.choose (a + b) a * S.toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hS_nonneg]
    linarith
  exact_mod_cast hD_nat

lemma mul_choose_succ_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  by_cases h : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    have hfac_pos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc (n + 1) * Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k))
        = (n + 1) * (Nat.choose n k * Nat.factorial k * Nat.factorial (n - k)) := by ring
      _ = (n + 1) * Nat.factorial n := by rw [h1]
      _ = Nat.factorial (n + 1) := (Nat.factorial_succ n).symm
      _ = Nat.choose (n + 1) (k + 1) * Nat.factorial (k + 1) * Nat.factorial (n - k) := h2.symm
      _ = Nat.choose (n + 1) (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial (n - k) := by
            rw [Nat.factorial_succ]
      _ = (k + 1) * Nat.choose (n + 1) (k + 1) * (Nat.factorial k * Nat.factorial (n - k)) := by
            ring
  · have hlt1 : n < k := by omega
    have hlt2 : n + 1 < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, mul_zero, mul_zero]

lemma odd_choose_ge_two_pow (k : ℕ) (hk : 3 ≤ k) :
    2 ^ (2 * k + 1) ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [Nat.choose]
  | succ k hk ih =>
    have hstep : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k =
          (k + 1) * Nat.choose (2 * k + 2) (k + 1) :=
        mul_choose_succ_eq (2 * k + 1) k
      have h2 : (2 * k + 1) * Nat.choose (2 * k) k =
          (k + 1) * Nat.choose (2 * k + 1) (k + 1) :=
        mul_choose_succ_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        have heq : 2 * k + 1 - k = k + 1 := by omega
        rw [heq] at this
        exact this.symm
      have hmul : (k + 1) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
        have h2k2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2k2, ← h1, hsym]
        calc (k + 1) * ((2 * k + 2) * Nat.choose (2 * k + 1) (k + 1))
            = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) (k + 1)) := by ring
          _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]
          _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul
    have hmul_le :
        (k + 1) * 2 ^ (2 * (k + 1) + 1) ≤
          (k + 1) * ((2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hpow]
      calc (k + 1) * (4 * 2 ^ (2 * k + 1))
          = (4 * k + 4) * 2 ^ (2 * k + 1) := by ring
        _ ≤ (4 * k + 4) * ((2 * k + 1) * Nat.choose (2 * k) k) :=
            Nat.mul_le_mul_left _ ih
        _ ≤ (2 * (2 * (k + 1) + 1)) * ((2 * k + 1) * Nat.choose (2 * k) k) := by
            apply Nat.mul_le_mul_right; omega
        _ = (2 * (k + 1) + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
        _ = (2 * (k + 1) + 1) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by
            rw [← hstep]
        _ = (k + 1) * ((2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.succ_pos k)

lemma even_choose_ge_two_pow (k : ℕ) (hk : 3 ≤ k) :
    2 ^ (2 * k + 2) ≤ (2 * k + 2) * Nat.choose (2 * k + 1) k := by
  have hodd := odd_choose_ge_two_pow k hk
  have h1 : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
    have h2 : (2 * k + 1) * Nat.choose (2 * k) k =
        (k + 1) * Nat.choose (2 * k + 1) (k + 1) :=
      mul_choose_succ_eq (2 * k) k
    have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      have heq : 2 * k + 1 - k = k + 1 := by omega
      rw [heq] at this
      exact this.symm
    rw [hsym, ← h2]
  have hpow : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  calc 2 * 2 ^ (2 * k + 1)
      ≤ 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := Nat.mul_le_mul_left 2 hodd
    _ = 2 * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [← h1]
    _ = (2 * k + 2) * Nat.choose (2 * k + 1) k := by ring

/-- Nair's (1982) elementary lower bound: `lcm(1, ..., m) ≥ 2^m` for all `m ≥ 7`. -/
theorem lcm_Icc_ge_two_pow (m : ℕ) (hm : 7 ≤ m) :
    2 ^ m ≤ (Finset.Icc 1 m).lcm id := by
  have hpos := lcm_Icc_pos m
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- m = k + k, even, m ≥ 8, write k' = k - 1 ≥ 3 so m = 2 * k' + 2
    have hk4 : 4 ≤ k := by omega
    set k' := k - 1
    have hk'3 : 3 ≤ k' := by omega
    have hm_eq : m = 2 * k' + 2 := by omega
    rw [hm_eq]
    have hdvd := mul_choose_dvd_lcm_Icc k' (k' + 1)
    have hsum : k' + (k' + 1) = 2 * k' + 1 := by omega
    have hsum1 : 2 * k' + 1 + 1 = 2 * k' + 2 := by omega
    rw [hsum, hsum1] at hdvd
    exact (even_choose_ge_two_pow k' hk'3).trans (Nat.le_of_dvd (by rwa [← hm_eq]) hdvd)
  · -- m = 2 * k + 1, odd, k ≥ 3
    have hk3 : 3 ≤ k := by omega
    rw [hk]
    have hdvd := mul_choose_dvd_lcm_Icc k k
    have hsum : k + k = 2 * k := by omega
    rw [hsum] at hdvd
    exact (odd_choose_ge_two_pow k hk3).trans (Nat.le_of_dvd (by rwa [← hk]) hdvd)

end NairLCM

/-! ## Section 2: Existence of Small `r` with Large Multiplicative Order (`aks_order_r_bound`) -/

section OrderRBound

/-- If a prime power `p^e` divides the LCM of a finset `S` of positive naturals,
then `p^e` divides some element of `S`. -/
lemma prime_pow_dvd_finset_lcm {S : Finset ℕ} {p e : ℕ} (hp : Nat.Prime p)
    (he : 1 ≤ e) (hpos : ∀ x ∈ S, x ≠ 0) (hdvd : p ^ e ∣ S.lcm id) :
    ∃ x ∈ S, p ^ e ∣ x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have : p ^ e = 1 := Nat.dvd_one.mp hdvd
    have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert] at hdvd
    simp only [id_eq] at hdvd
    have ha0 : a ≠ 0 := hpos a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hslcm0 : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs0
    have hlcm0 : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hslcm0
    change p ^ e ∣ Nat.lcm a (s.lcm id) at hdvd
    rw [hp.pow_dvd_iff_le_factorization hlcm0, Nat.factorization_lcm ha0 hslcm0,
      Finsupp.sup_apply, le_sup_iff] at hdvd
    rcases hdvd with hle | hle
    · exact ⟨a, Finset.mem_insert_self a s,
        (hp.pow_dvd_iff_le_factorization ha0).mpr hle⟩
    · obtain ⟨x, hx, hxdvd⟩ := ih hs0 ((hp.pow_dvd_iff_le_factorization hslcm0).mpr hle)
      exact ⟨x, Finset.mem_insert_of_mem hx, hxdvd⟩

/-- Any prime power dividing `lcm(1..m)` is at most `m`. -/
lemma prime_pow_le_of_dvd_lcm_Icc {m p e : ℕ} (hp : Nat.Prime p)
    (hm : 1 ≤ m) (hdvd : p ^ e ∣ (Finset.Icc 1 m).lcm id) :
    p ^ e ≤ m := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using hm
  · obtain ⟨x, hx, hxdvd⟩ := prime_pow_dvd_finset_lcm hp he
      (fun y hy => by simp only [Finset.mem_Icc] at hy; omega) hdvd
    simp only [Finset.mem_Icc] at hx
    exact (Nat.le_of_dvd (by omega) hxdvd).trans hx.2

/-- Elementary numeric inequality: `(B^5 + 1) * 2^((B^5 + B^3)/2) < 2^(B^5 + 1)` for `B ≥ 2`. -/
lemma rBound_margin (B : ℕ) (hB : 2 ≤ B) :
    (B ^ 5 + 1) * 2 ^ ((B ^ 5 + B ^ 3) / 2) < 2 ^ (B ^ 5 + 1) := by
  -- First show B^5 + 1 < 2^(B^3 + 1) by induction on B ≥ 2.
  have h1 : B ^ 5 + 1 < 2 ^ (B ^ 3 + 1) := by
    induction B, hB using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 5 + 1 ≤ 32 * (k ^ 5 + 1) := by
        have hle : k + 1 ≤ 2 * k := by omega
        have h5 : (k + 1) ^ 5 ≤ (2 * k) ^ 5 := Nat.pow_le_pow_left hle 5
        calc (k + 1) ^ 5 + 1 ≤ (2 * k) ^ 5 + 1 := by omega
          _ = 32 * k ^ 5 + 1 := by ring
          _ ≤ 32 * (k ^ 5 + 1) := by omega
      have hexp : k ^ 3 + 6 ≤ (k + 1) ^ 3 + 1 := by
        have : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
        have hk2 : 4 ≤ k ^ 2 := by nlinarith
        omega
      calc (k + 1) ^ 5 + 1
          ≤ 32 * (k ^ 5 + 1) := hstep
        _ < 32 * 2 ^ (k ^ 3 + 1) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 ^ (k ^ 3 + 6) := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ ((k + 1) ^ 3 + 1) := Nat.pow_le_pow_right (by norm_num) hexp
  -- Next show (B^3 + 1) + (B^5 + B^3) / 2 ≤ B^5 + 1.
  have h2 : (B ^ 3 + 1) + (B ^ 5 + B ^ 3) / 2 ≤ B ^ 5 + 1 := by
    have hB2 : 4 ≤ B ^ 2 := by nlinarith
    have hB5 : B ^ 5 = B ^ 2 * B ^ 3 := by ring
    have hdiff : 3 * B ^ 3 ≤ B ^ 5 := by rw [hB5]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  calc (B ^ 5 + 1) * 2 ^ ((B ^ 5 + B ^ 3) / 2)
      < 2 ^ (B ^ 3 + 1) * 2 ^ ((B ^ 5 + B ^ 3) / 2) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ ((B ^ 3 + 1) + (B ^ 5 + B ^ 3) / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (B ^ 5 + 1) := Nat.pow_le_pow_right (by norm_num) h2

/-- Helper: `n < 2 ^ (Nat.log2 n + 1)` for all `n`. -/
lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

/-- Helper: `1 ≤ Nat.log2 n` for `n ≥ 2`. -/
lemma one_le_log2_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log2 n :=
  (Nat.le_log2 (by omega)).mpr (by simpa using hn)

/-- Bound on `∏_{k=1}^{B^2} (n^k - 1) ≤ 2^((B^5 + B^3) / 2)` where `B = Nat.log2 n + 1`. -/
lemma prod_pow_sub_one_le (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 ((Nat.log2 n + 1) ^ 2), (n ^ k - 1) ≤
      2 ^ (((Nat.log2 n + 1) ^ 5 + (Nat.log2 n + 1) ^ 3) / 2) := by
  set B := Nat.log2 n + 1
  set K := B ^ 2
  have hn_lt : n < 2 ^ B := lt_two_pow_log2_succ n
  have h1 : ∏ k ∈ Finset.Icc 1 K, (n ^ k - 1) ≤ ∏ k ∈ Finset.Icc 1 K, (2 ^ B) ^ k := by
    refine Finset.prod_le_prod fun k _ => ?_
    exact (Nat.sub_le _ 1).trans (Nat.pow_le_pow_left hn_lt.le k)
  have h2 : ∏ k ∈ Finset.Icc 1 K, (2 ^ B) ^ k = 2 ^ (B * ∑ k ∈ Finset.Icc 1 K, k) := by
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  have hsum : 2 * ∑ k ∈ Finset.Icc 1 K, k = K * (K + 1) := by
    have hrange : ∑ k ∈ Finset.Icc 1 K, k = ∑ k ∈ Finset.range (K + 1), k := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), zero_add]
      rfl
    rw [hrange]
    have := Finset.sum_range_id_mul_two (K + 1)
    simpa [mul_comm] using this
  have h3 : B * ∑ k ∈ Finset.Icc 1 K, k = (B ^ 5 + B ^ 3) / 2 := by
    have hmul2 : 2 * (B * ∑ k ∈ Finset.Icc 1 K, k) = B ^ 5 + B ^ 3 := by
      calc 2 * (B * ∑ k ∈ Finset.Icc 1 K, k)
          = B * (2 * ∑ k ∈ Finset.Icc 1 K, k) := by ring
        _ = B * (K * (K + 1)) := by rw [hsum]
        _ = B ^ 5 + B ^ 3 := by simp only [K]; ring
    omega
  rw [h2, h3] at h1
  exact h1

/-- If `Nat.Coprime n r`, `r ≥ 2`, and `r ∤ ∏_{k=1}^{K} (n^k - 1)`, then
`orderOf (n : ZMod r) > K`. -/
lemma orderOf_gt_of_not_dvd_prod {n r K : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hcop : Nat.Coprime n r)
    (hndvd : ¬ r ∣ ∏ k ∈ Finset.Icc 1 K, (n ^ k - 1)) :
    K < orderOf (n : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  have hunit : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr hcop
  have hfin : IsOfFinOrder (n : ZMod r) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨orderOf hunit.unit, orderOf_pos _, ?_⟩
    have hpow := congrArg Units.val (pow_orderOf_eq_one hunit.unit)
    rw [Units.val_pow_eq_pow_val, Units.val_one, hunit.unit_spec] at hpow
    exact hpow
  have hord_pos : 0 < orderOf (n : ZMod r) := hfin.orderOf_pos
  by_contra hle
  push Not at hle
  set d := orderOf (n : ZMod r)
  have hd_mem : d ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hord_pos, hle⟩
  have hpow1 : (n : ZMod r) ^ d = 1 := pow_orderOf_eq_one (n : ZMod r)
  have hdvd_d : r ∣ n ^ d - 1 := by
    have hcast : ((n ^ d - 1 : ℕ) : ZMod r) = 0 := by
      have hge1 : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, hpow1, sub_self]
    exact (ZMod.natCast_eq_zero_iff (n ^ d - 1) r).mp hcast
  have hdvd_prod : r ∣ ∏ k ∈ Finset.Icc 1 K, (n ^ k - 1) :=
    dvd_trans hdvd_d (Finset.dvd_prod_of_mem _ hd_mem)
  exact hndvd hdvd_prod

/-- **AKS Lemma 4.3 (Order Bound — Prime Case)**:
For every prime `n`, there exists `r` with `2 ≤ r ≤ (Nat.log2 n + 1)^5 + 1` such that
`Nat.Coprime n r` and `orderOf (n : ZMod r) > (Nat.log2 n + 1)^2`. -/
theorem aks_order_r_bound_prime {n : ℕ} (hn : Nat.Prime n) :
    ∃ r, 2 ≤ r ∧ r ≤ (Nat.log2 n + 1) ^ 5 + 1 ∧
      Nat.Coprime n r ∧ (Nat.log2 n + 1) ^ 2 < orderOf (n : ZMod r) := by
  set B := Nat.log2 n + 1
  set K := B ^ 2
  set m := B ^ 5 + 1
  have hn2 : 2 ≤ n := hn.two_le
  have hB2 : 2 ≤ B := by
    have := one_le_log2_of_two_le hn2
    omega
  have hm7 : 7 ≤ m := by
    have : 32 ≤ B ^ 5 := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
    omega
  set L := (Finset.Icc 1 m).lcm id
  set e := L.factorization n
  set P := ∏ k ∈ Finset.Icc 1 K, (n ^ k - 1)
  set Q := n ^ e * P
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have : 2 ≤ n ^ k := le_trans hn2 (Nat.le_self_pow (by omega) n)
    omega
  have hQ_pos : 0 < Q := Nat.mul_pos (pow_pos hn.pos e) hP_pos
  have hne_le : n ^ e ≤ m :=
    prime_pow_le_of_dvd_lcm_Icc hn (by omega) (Nat.ordProj_dvd L n)
  have hQ_lt_L : Q < L := by
    calc Q = n ^ e * P := rfl
      _ ≤ m * 2 ^ ((B ^ 5 + B ^ 3) / 2) :=
          Nat.mul_le_mul hne_le (prod_pow_sub_one_le n)
      _ < 2 ^ m := rBound_margin B hB2
      _ ≤ L := lcm_Icc_ge_two_pow m hm7
  have hL_ndvd_Q : ¬ L ∣ Q := fun hdvd => not_lt_of_ge (Nat.le_of_dvd hQ_pos hdvd) hQ_lt_L
  -- There exists a prime p whose valuation in L strictly exceeds its valuation in Q.
  have hex_p : ∃ p, Nat.Prime p ∧ Q.factorization p < L.factorization p := by
    by_contra hall
    push Not at hall
    apply hL_ndvd_Q
    rw [← Nat.factorization_le_iff_dvd (lcm_Icc_pos m).ne' hQ_pos.ne']
    intro p
    by_cases hp : Nat.Prime p
    · exact hall p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨p, hp, hlt⟩ := hex_p
  set j := L.factorization p
  have hj1 : 1 ≤ j := by omega
  set r := p ^ j
  have hr2 : 2 ≤ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hr_le : r ≤ m :=
    prime_pow_le_of_dvd_lcm_Icc hp (by omega) (Nat.ordProj_dvd L p)
  have hp_ne_n : p ≠ n := by
    intro hpn
    subst hpn
    have hndvdQ : p ^ e ∣ Q := dvd_mul_right (p ^ e) P
    have hle : e ≤ Q.factorization p := (hp.pow_dvd_iff_le_factorization hQ_pos.ne').mp hndvdQ
    omega
  have hcop : Nat.Coprime n r :=
    ((Nat.coprime_primes hn hp).mpr hp_ne_n.symm).pow_right j
  have hr_ndvd_Q : ¬ r ∣ Q := by
    rw [hp.pow_dvd_iff_le_factorization hQ_pos.ne']
    omega
  have hr_ndvd_P : ¬ r ∣ P := fun hdvd => hr_ndvd_Q (dvd_mul_of_dvd_right hdvd (n ^ e))
  exact ⟨r, hr2, hr_le, hcop, orderOf_gt_of_not_dvd_prod hn2 hr2 hcop hr_ndvd_P⟩

/-- **AKS Order Bound (`aks_order_r_bound`)**:
For every `n ≥ 2`, there exists `r` with `2 ≤ r ≤ max 3 ((Nat.log2 n + 1)^5 + 1)` such that
either `n` has a nontrivial divisor `d ≤ r`, or `Nat.Coprime n r` and
`orderOf (n : ZMod r) > (Nat.log2 n + 1)^2`. -/
theorem aks_order_r_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ r, 2 ≤ r ∧ r ≤ max 3 ((Nat.log2 n + 1) ^ 5 + 1) ∧
      ((∃ d, 1 < d ∧ d < n ∧ d ∣ n ∧ d ≤ r) ∨
        (Nat.Coprime n r ∧ (Nat.log2 n + 1) ^ 2 < orderOf (n : ZMod r))) := by
  set B := Nat.log2 n + 1
  set K := B ^ 2
  set m := B ^ 5 + 1
  have hm_le : m ≤ max 3 m := le_max_right 3 m
  by_cases hprime : Nat.Prime n
  · obtain ⟨r, hr2, hr_le, hcop, hord⟩ := aks_order_r_bound_prime hprime
    exact ⟨r, hr2, hr_le.trans hm_le, Or.inr ⟨hcop, hord⟩⟩
  · by_cases hfac : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≤ m
    · obtain ⟨p, hp, hpdvd, hple⟩ := hfac
      have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h => hprime (h ▸ hp))
      exact ⟨p, hp.two_le, hple.trans hm_le, Or.inl ⟨p, hp.one_lt, hplt, hpdvd, le_rfl⟩⟩
    · push Not at hfac
      -- Every prime factor of n is > m, so n is coprime to every r ∈ [2, m].
      have hB2 : 2 ≤ B := by
        have := one_le_log2_of_two_le hn
        omega
      have hm7 : 7 ≤ m := by
        have : 32 ≤ B ^ 5 := calc 32 = 2 ^ 5 := by norm_num
          _ ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
        omega
      set L := (Finset.Icc 1 m).lcm id
      set P := ∏ k ∈ Finset.Icc 1 K, (n ^ k - 1)
      have hP_pos : 0 < P := by
        refine Finset.prod_pos fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have : 2 ≤ n ^ k := le_trans hn (Nat.le_self_pow (by omega) n)
        omega
      have hP_lt_L : P < L := by
        calc P ≤ 2 ^ ((B ^ 5 + B ^ 3) / 2) := prod_pow_sub_one_le n
          _ ≤ m * 2 ^ ((B ^ 5 + B ^ 3) / 2) := Nat.le_mul_of_pos_left _ (by omega)
          _ < 2 ^ m := rBound_margin B hB2
          _ ≤ L := lcm_Icc_ge_two_pow m hm7
      have hL_ndvd_P : ¬ L ∣ P := fun hdvd => not_lt_of_ge (Nat.le_of_dvd hP_pos hdvd) hP_lt_L
      have hex_r : ∃ r ∈ Finset.Icc 1 m, ¬ r ∣ P := by
        by_contra hall
        push Not at hall
        exact hL_ndvd_P (Finset.lcm_dvd hall)
      obtain ⟨r, hr_mem, hr_ndvd⟩ := hex_r
      simp only [Finset.mem_Icc] at hr_mem
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr1 : r = 1 := by omega
        subst hr1
        exact hr_ndvd (one_dvd P)
      have hcop : Nat.Coprime n r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
        have hqn : q ∣ n := dvd_trans hqdvd (Nat.gcd_dvd_left n r)
        have hqr : q ∣ r := dvd_trans hqdvd (Nat.gcd_dvd_right n r)
        have hqle : q ≤ m := (Nat.le_of_dvd (by omega) hqr).trans hr_mem.2
        exact not_lt_of_ge hqle (hfac q hq hqn)
      exact ⟨r, hr2, hr_mem.2.trans hm_le, Or.inr ⟨hcop, orderOf_gt_of_not_dvd_prod hn hr2 hcop hr_ndvd⟩⟩

end OrderRBound

/-! ## Section 3: Executable Cyclic Polynomial Arithmetic (`polyPowModCyclic`) -/

section CyclicPoly

/-- Constant `1` in the cyclic ring `Fin r → ZMod n` representing `(ZMod n)[X] / (X^r - 1)`. -/
def cyclicOne (n r : ℕ) : Fin r → ZMod n :=
  fun k => if k.val = 0 then 1 else 0

/-- Cyclic convolution multiplication in `(ZMod n)[X] / (X^r - 1)`. -/
def cyclicMul (n r : ℕ) (p q : Fin r → ZMod n) : Fin r → ZMod n :=
  fun k =>
    ∑ i : Fin r, p i * q ⟨(k.val + r - i.val) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Representation of `X + a` modulo `X^r - 1` over `ZMod n`. -/
def cyclicXPlusC (n r a : ℕ) : Fin r → ZMod n :=
  fun k => (if k.val = 0 then (a : ZMod n) else 0) + (if k.val = 1 % r then 1 else 0)

/-- Representation of `X^e + a` modulo `X^r - 1` over `ZMod n`. -/
def cyclicXExpPlusC (n r a e : ℕ) : Fin r → ZMod n :=
  fun k => (if k.val = 0 then (a : ZMod n) else 0) + (if k.val = e % r then 1 else 0)

/-- Binary exponentiation in the cyclic polynomial ring `Fin r → ZMod n`. -/
def cyclicPow (n r : ℕ) (p : Fin r → ZMod n) : ℕ → (Fin r → ZMod n)
  | 0 => cyclicOne n r
  | e + 1 =>
    if (e + 1) % 2 = 0 then
      let half := cyclicPow n r p ((e + 1) / 2)
      cyclicMul n r half half
    else
      cyclicMul n r p (cyclicPow n r p e)
termination_by e => e
decreasing_by
  · exact Nat.div_lt_self (Nat.succ_pos e) (by norm_num)
  · exact Nat.lt_succ_self e

/-- Executable specification for `(X + a)^e mod (X^r - 1)` over `ZMod n`. -/
def polyPowModCyclic (n r a e : ℕ) : Fin r → ZMod n :=
  cyclicPow n r (cyclicXPlusC n r a) e

/-- Reduction map from `(ZMod n)[X]` to `Fin r → ZMod n` (summing coefficients in each residue
class modulo `r`). -/
noncomputable def polyToCyclic (n r : ℕ) (f : (ZMod n)[X]) : Fin r → ZMod n :=
  fun k => f.sum fun j c => if j % r = k.val then c else 0

/-- Canonical lift of a cyclic vector `Fin r → ZMod n` to a polynomial of degree `< r`. -/
noncomputable def cyclicToPoly (n r : ℕ) (v : Fin r → ZMod n) : (ZMod n)[X] :=
  ∑ i : Fin r, Polynomial.C (v i) * Polynomial.X ^ i.val

lemma polyToCyclic_zero (n r : ℕ) : polyToCyclic n r 0 = 0 := by
  ext k
  simp [polyToCyclic]

lemma polyToCyclic_add (n r : ℕ) (f g : (ZMod n)[X]) :
    polyToCyclic n r (f + g) = polyToCyclic n r f + polyToCyclic n r g := by
  ext k
  simp only [polyToCyclic, Pi.add_apply]
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; split_ifs <;> simp

lemma polyToCyclic_neg (n r : ℕ) (f : (ZMod n)[X]) :
    polyToCyclic n r (-f) = -polyToCyclic n r f := by
  have h : polyToCyclic n r (-f) + polyToCyclic n r f = 0 := by
    rw [← polyToCyclic_add, neg_add_cancel, polyToCyclic_zero]
  exact eq_neg_of_add_eq_zero_left h

lemma polyToCyclic_sub (n r : ℕ) (f g : (ZMod n)[X]) :
    polyToCyclic n r (f - g) = polyToCyclic n r f - polyToCyclic n r g := by
  rw [sub_eq_add_neg, polyToCyclic_add, polyToCyclic_neg, ← sub_eq_add_neg]

lemma polyToCyclic_monomial (n r j : ℕ) (c : ZMod n) (k : Fin r) :
    polyToCyclic n r (Polynomial.monomial j c) k = if j % r = k.val then c else 0 := by
  simp [polyToCyclic, Polynomial.sum_monomial_index]

lemma polyToCyclic_one (n r : ℕ) : polyToCyclic n r 1 = cyclicOne n r := by
  ext k
  rw [← Polynomial.monomial_zero_one, polyToCyclic_monomial]
  simp [cyclicOne, eq_comm]

lemma polyToCyclic_C (n r : ℕ) (c : ZMod n) (k : Fin r) :
    polyToCyclic n r (Polynomial.C c) k = if k.val = 0 then c else 0 := by
  rw [← Polynomial.monomial_zero_left, polyToCyclic_monomial]
  simp [eq_comm]

lemma polyToCyclic_X_pow (n r e : ℕ) (k : Fin r) :
    polyToCyclic n r (Polynomial.X ^ e) k = if k.val = e % r then 1 else 0 := by
  rw [Polynomial.X_pow_eq_monomial, polyToCyclic_monomial]
  simp [eq_comm]

lemma polyToCyclic_X_add_C (n r a : ℕ) :
    polyToCyclic n r (Polynomial.X + Polynomial.C (a : ZMod n)) = cyclicXPlusC n r a := by
  ext k
  rw [polyToCyclic_add, Pi.add_apply, ← pow_one (Polynomial.X : (ZMod n)[X]),
    polyToCyclic_X_pow, polyToCyclic_C, cyclicXPlusC, add_comm]

lemma polyToCyclic_X_pow_add_C (n r a e : ℕ) :
    polyToCyclic n r (Polynomial.X ^ e + Polynomial.C (a : ZMod n)) = cyclicXExpPlusC n r a e := by
  ext k
  rw [polyToCyclic_add, Pi.add_apply, polyToCyclic_X_pow, polyToCyclic_C,
    cyclicXExpPlusC, add_comm]

lemma cyclicMul_add_left (n r : ℕ) (p₁ p₂ q : Fin r → ZMod n) :
    cyclicMul n r (p₁ + p₂) q = cyclicMul n r p₁ q + cyclicMul n r p₂ q := by
  ext k
  simp [cyclicMul, add_mul, Finset.sum_add_distrib]

lemma cyclicMul_add_right (n r : ℕ) (p q₁ q₂ : Fin r → ZMod n) :
    cyclicMul n r p (q₁ + q₂) = cyclicMul n r p q₁ + cyclicMul n r p q₂ := by
  ext k
  simp [cyclicMul, mul_add, Finset.sum_add_distrib]

lemma cyclicMul_zero_right (n r : ℕ) (p : Fin r → ZMod n) :
    cyclicMul n r p 0 = 0 := by
  ext k
  simp [cyclicMul]

/-- Modular subtraction equivalence used for cyclic convolution. -/
private lemma mod_add_iff_mod_sub {r i j k : ℕ} (hk : k < r) :
    (i + j) % r = k ↔ j % r = (k + r - i % r) % r := by
  have hr : 0 < r := Nat.zero_lt_of_lt hk
  have hi_lt : i % r < r := Nat.mod_lt i hr
  have hj_lt : j % r < r := Nat.mod_lt j hr
  have hmod : (i + j) % r = (i % r + j % r) % r := by
    rw [Nat.add_mod]
  rw [hmod]
  constructor
  · intro h
    by_cases hsum : i % r + j % r < r
    · rw [Nat.mod_eq_of_lt hsum] at h
      have heq : k + r - i % r = j % r + r := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    · have hlt2 : i % r + j % r - r < r := by omega
      have hmod2 : (i % r + j % r) % r = i % r + j % r - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at h
      have heq : k + r - i % r = j % r := by omega
      rw [heq, Nat.mod_eq_of_lt hj_lt]
  · intro h
    by_cases hki : i % r ≤ k
    · have hsub : k + r - i % r = (k - i % r) + r := by omega
      have hlt1 : k - i % r < r := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1] at h
      have heq : i % r + j % r = k := by omega
      rw [heq, Nat.mod_eq_of_lt hk]
    · have hlt : k + r - i % r < r := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      have heq : i % r + j % r = k + r := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma polyToCyclic_mul (n r : ℕ) (f g : (ZMod n)[X]) :
    polyToCyclic n r (f * g) = cyclicMul n r (polyToCyclic n r f) (polyToCyclic n r g) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, polyToCyclic_add, ih₁, ih₂, polyToCyclic_add, cyclicMul_add_left]
  | monomial i a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, polyToCyclic_add, ih₁, ih₂, polyToCyclic_add, cyclicMul_add_right]
    | monomial j b =>
      ext k
      have hr : 0 < r := Nat.zero_lt_of_lt k.isLt
      rw [Polynomial.monomial_mul_monomial, polyToCyclic_monomial]
      simp only [cyclicMul, polyToCyclic_monomial]
      let u : Fin r := ⟨i % r, Nat.mod_lt i hr⟩
      rw [Finset.sum_eq_single u]
      · simp only [u, ↓reduceIte]
        by_cases h : (i + j) % r = k.val
        · have h' := (mod_add_iff_mod_sub k.isLt).mp h
          simp [h, h']
        · have h' : ¬ j % r = (k.val + r - i % r) % r := by
            rwa [← mod_add_iff_mod_sub k.isLt]
          simp [h, h']
      · intro x _ hxu
        have hne : i % r ≠ x.val := fun heq => hxu (Fin.ext heq.symm)
        simp [hne]
      · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Binary exponentiation `cyclicPow` computes powers of `polyToCyclic`. -/
lemma cyclicPow_polyToCyclic (n r : ℕ) (f : (ZMod n)[X]) (e : ℕ) :
    cyclicPow n r (polyToCyclic n r f) e = polyToCyclic n r (f ^ e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 =>
      rw [cyclicPow, pow_zero, polyToCyclic_one]
    | e + 1 =>
      rw [cyclicPow]
      split_ifs with heven
      · have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by norm_num)
        rw [ih _ hlt, ← polyToCyclic_mul, ← pow_add]
        congr 2
        omega
      · rw [ih e (Nat.lt_succ_self e), ← polyToCyclic_mul, pow_succ']

/-- `polyPowModCyclic n r a e` equals the cyclic reduction of `(X + C a)^e`. -/
theorem polyPowModCyclic_eq_polyToCyclic (n r a e : ℕ) :
    polyPowModCyclic n r a e =
      polyToCyclic n r ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ e) := by
  rw [polyPowModCyclic, ← polyToCyclic_X_add_C, cyclicPow_polyToCyclic]

/-- `X^j - X^(j % r)` belongs to `Ideal.span {X^r - 1}`. -/
private lemma X_pow_sub_X_pow_mod_mem_span (n r j : ℕ) :
    (Polynomial.X ^ j - Polynomial.X ^ (j % r) : (ZMod n)[X]) ∈
      Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])} := by
  set q := j / r
  set m := j % r
  have hj : j = m + r * q := by
    rw [add_comm]
    exact (Nat.div_add_mod j r).symm
  have hfactor : (Polynomial.X ^ j - Polynomial.X ^ m : (ZMod n)[X]) =
      Polynomial.X ^ m * ((Polynomial.X ^ r) ^ q - 1) := by
    conv_lhs => rw [hj]
    rw [pow_add, pow_mul, mul_sub, mul_one]
  rw [hfactor]
  have hdvd : (Polynomial.X ^ r - 1 : (ZMod n)[X]) ∣ ((Polynomial.X ^ r) ^ q - 1) := by
    simpa [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ r : (ZMod n)[X]) 1 q
  rcases hdvd with ⟨t, ht⟩
  rw [ht, Ideal.mem_span_singleton]
  exact ⟨Polynomial.X ^ m * t, by ring⟩

/-- Every polynomial is congruent modulo `Ideal.span {X^r - 1}` to `cyclicToPoly (polyToCyclic f)`. -/
lemma sub_cyclicToPoly_polyToCyclic_mem_span (n r : ℕ) (hr : 0 < r) (f : (ZMod n)[X]) :
    f - cyclicToPoly n r (polyToCyclic n r f) ∈
      Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])} := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    have hlin : cyclicToPoly n r (polyToCyclic n r (f₁ + f₂)) =
        cyclicToPoly n r (polyToCyclic n r f₁) + cyclicToPoly n r (polyToCyclic n r f₂) := by
      rw [polyToCyclic_add]
      simp [cyclicToPoly, map_add, add_mul, Finset.sum_add_distrib]
    rw [hlin, show (f₁ + f₂) - (cyclicToPoly n r (polyToCyclic n r f₁) +
        cyclicToPoly n r (polyToCyclic n r f₂)) =
        (f₁ - cyclicToPoly n r (polyToCyclic n r f₁)) +
        (f₂ - cyclicToPoly n r (polyToCyclic n r f₂)) by ring]
    exact Ideal.add_mem _ ih₁ ih₂
  | monomial j c =>
    have hlift : cyclicToPoly n r (polyToCyclic n r (Polynomial.monomial j c)) =
        Polynomial.C c * Polynomial.X ^ (j % r) := by
      simp only [cyclicToPoly, polyToCyclic_monomial]
      let u : Fin r := ⟨j % r, Nat.mod_lt j hr⟩
      rw [Finset.sum_eq_single u]
      · simp [u]
      · intro x _ hxu
        have hne : j % r ≠ x.val := fun h => hxu (Fin.ext h.symm)
        simp [hne]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hlift, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_sub]
    exact Ideal.mul_mem_left _ (Polynomial.C c) (X_pow_sub_X_pow_mod_mem_span n r j)

lemma polyToCyclic_X_pow_sub_one (n r : ℕ) :
    polyToCyclic n r (Polynomial.X ^ r - 1) = 0 := by
  ext k
  rw [polyToCyclic_sub, Pi.sub_apply, polyToCyclic_X_pow, polyToCyclic_one, cyclicOne]
  simp [Nat.mod_self]

lemma polyToCyclic_eq_zero_of_mem_span {n r : ℕ} {f : (ZMod n)[X]}
    (hf : f ∈ Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])}) :
    polyToCyclic n r f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  rcases hf with ⟨q, rfl⟩
  rw [mul_comm, polyToCyclic_mul, polyToCyclic_X_pow_sub_one, cyclicMul_zero_right]

/-- Exact equivalence between cyclic vectors `Fin r → ZMod n` and equality in the quotient ring
`(ZMod n)[X] ⧸ Ideal.span {X^r - 1}`. -/
theorem polyToCyclic_eq_iff_quotient {n r : ℕ} (hr : 0 < r) (f g : (ZMod n)[X]) :
    polyToCyclic n r f = polyToCyclic n r g ↔
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])}) f =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])}) g := by
  rw [Ideal.Quotient.eq]
  constructor
  · intro h
    have h1 := sub_cyclicToPoly_polyToCyclic_mem_span n r hr f
    have h2 := sub_cyclicToPoly_polyToCyclic_mem_span n r hr g
    rw [h] at h1
    have hdiff := Ideal.sub_mem _ h1 h2
    have heq : f - cyclicToPoly n r (polyToCyclic n r g) -
        (g - cyclicToPoly n r (polyToCyclic n r g)) = f - g := by ring
    rwa [heq] at hdiff
  · intro hmem
    have h0 := polyToCyclic_eq_zero_of_mem_span hmem
    rw [polyToCyclic_sub, sub_eq_zero] at h0
    exact h0

/-- Executable AKS congruence check `polyPowModCyclic n r a e = cyclicXExpPlusC n r a e`
iff `(X + a)^e = X^e + a` in `(ZMod n)[X] ⧸ Ideal.span {X^r - 1}`. -/
theorem polyPowModCyclic_eq_iff_quotient {n r : ℕ} (hr : 0 < r) (a e : ℕ) :
    polyPowModCyclic n r a e = cyclicXExpPlusC n r a e ↔
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
          ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ e) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
          (Polynomial.X ^ e + Polynomial.C (a : ZMod n)) := by
  rw [polyPowModCyclic_eq_polyToCyclic, ← polyToCyclic_X_pow_add_C,
    polyToCyclic_eq_iff_quotient hr]

end CyclicPoly

/-! ## Section 4: Pure-Math AKS Decision Procedure (`aksCheck`) and `aks_prime_passes` -/

section AKSAlgorithm

/-- Binary search for the largest `a ∈ [lo, hi]` with `a ^ b ≤ n`. -/
def intRootAux (n b lo hi : ℕ) : ℕ :=
  if _h : lo < hi then
    let mid := (lo + hi + 1) / 2
    if mid ^ b ≤ n then intRootAux n b mid hi
    else intRootAux n b lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Integer `b`-th root `⌊n^(1/b)⌋`. -/
def intRoot (n b : ℕ) : ℕ :=
  intRootAux n b 0 n

lemma intRootAux_spec (n b : ℕ) :
    ∀ lo hi, lo ≤ hi → lo ^ b ≤ n → n < (hi + 1) ^ b →
      (intRootAux n b lo hi) ^ b ≤ n ∧ n < (intRootAux n b lo hi + 1) ^ b := by
  intro lo hi
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    intro hle hlo hhi
    rw [intRootAux]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := (lo + hi + 1) / 2
      by_cases hmid : mid ^ b ≤ n
      · simp only [hmid, ↓reduceIte]
        have hmid_le : mid ≤ hi := by omega
        have hdiff' : hi - mid < d := by omega
        exact ih (hi - mid) hdiff' mid hi rfl hmid_le hmid hhi
      · simp only [hmid, ↓reduceIte]
        have hlo_le : lo ≤ mid - 1 := by omega
        have hdiff' : (mid - 1) - lo < d := by omega
        have hhi' : n < (mid - 1 + 1) ^ b := by
          have : mid - 1 + 1 = mid := by omega
          rw [this]
          omega
        exact ih ((mid - 1) - lo) hdiff' lo (mid - 1) rfl hlo_le hlo hhi'
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hlo, hhi⟩

lemma intRoot_spec {n b : ℕ} (hb : 1 ≤ b) :
    (intRoot n b) ^ b ≤ n ∧ n < (intRoot n b + 1) ^ b := by
  apply intRootAux_spec n b 0 n (Nat.zero_le n)
  · rw [zero_pow (by omega)]; exact Nat.zero_le n
  · calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos n) hb

/-- Decidable perfect-power test: checks whether `n = a ^ b` for some `a ≥ 2, b ≥ 2`. -/
def isPerfectPower (n : ℕ) : Bool :=
  if n ≤ 1 then false
  else (List.range (Nat.log2 n + 2)).any fun b =>
    let a := intRoot n b
    decide (2 ≤ b ∧ 2 ≤ a ∧ a ^ b = n)

theorem isPerfectPower_eq_true_iff {n : ℕ} (hn : 2 ≤ n) :
    isPerfectPower n = true ↔ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = n := by
  have hnot1 : ¬ n ≤ 1 := by omega
  simp only [isPerfectPower, hnot1, ↓reduceIte, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨b, _, hb2, ha2, hab⟩
    exact ⟨intRoot n b, ha2, b, hb2, hab⟩
  · rintro ⟨a, ha2, b, hb2, hab⟩
    have hb_lt : b < Nat.log2 n + 2 := by
      have h2b : 2 ^ b < 2 ^ (Nat.log2 n + 1) := by
        calc 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
          _ = n := hab
          _ < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n
      have hlt := (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).mp h2b
      omega
    refine ⟨b, hb_lt, hb2, ?_⟩
    have ⟨hlo, hhi⟩ := intRoot_spec (n := n) (b := b) (by omega)
    have h1 : intRoot n b ≤ a := by
      by_contra hlt
      push Not at hlt
      have : a ^ b < (intRoot n b) ^ b := Nat.pow_lt_pow_left hlt (by omega)
      omega
    have h2 : a ≤ intRoot n b := by
      by_contra hlt
      push Not at hlt
      have : (intRoot n b + 1) ^ b ≤ a ^ b := Nat.pow_le_pow_left hlt b
      omega
    have heq : intRoot n b = a := by omega
    rw [heq]
    exact ⟨ha2, hab⟩

/-- Search upper bound `max 3 ((Nat.log2 n + 1)^5 + 1)` for `r` in Step 2 of AKS. -/
def rSearchBound (n : ℕ) : ℕ :=
  max 3 ((Nat.log2 n + 1) ^ 5 + 1)

/-- Decidable check that `Nat.Coprime n r` and `orderOf (n : ZMod r) > K`. -/
def hasLargeOrder (n r K : ℕ) : Bool :=
  decide (Nat.Coprime n r) &&
    (List.range (K + 1)).all fun k => decide (k = 0 ∨ ((n : ZMod r) ^ k) ≠ 1)

lemma hasLargeOrder_eq_true_iff {n r K : ℕ} (hr : 2 ≤ r) :
    hasLargeOrder n r K = true ↔ Nat.Coprime n r ∧ K < orderOf (n : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  simp only [hasLargeOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hcop, hpow⟩
    refine ⟨hcop, ?_⟩
    have hunit : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr hcop
    have hfin : IsOfFinOrder (n : ZMod r) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨orderOf hunit.unit, orderOf_pos _, ?_⟩
      have hp := congrArg Units.val (pow_orderOf_eq_one hunit.unit)
      rw [Units.val_pow_eq_pow_val, Units.val_one, hunit.unit_spec] at hp
      exact hp
    have hord_pos : 0 < orderOf (n : ZMod r) := hfin.orderOf_pos
    by_contra hle
    push Not at hle
    rcases hpow (orderOf (n : ZMod r)) (by omega) with h0 | hne
    · omega
    · exact hne (pow_orderOf_eq_one (n : ZMod r))
  · rintro ⟨hcop, hord⟩
    refine ⟨hcop, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · exact Or.inr (pow_ne_one_of_lt_orderOf hk0 (by omega))

/-- Step 2 of AKS: find the smallest `r ∈ [2, rSearchBound n]` with `Nat.Coprime n r` and
`orderOf (n : ZMod r) > (Nat.log2 n + 1)^2`. -/
def findR (n : ℕ) : Option ℕ :=
  (List.range (rSearchBound n + 1)).find? fun r =>
    decide (2 ≤ r) && hasLargeOrder n r ((Nat.log2 n + 1) ^ 2)

lemma findR_eq_some_spec {n r : ℕ} (h : findR n = some r) :
    2 ≤ r ∧ r ≤ rSearchBound n ∧ Nat.Coprime n r ∧
      (Nat.log2 n + 1) ^ 2 < orderOf (n : ZMod r) := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem hpred
  rcases hpred with ⟨hr2, hord⟩
  have ⟨hcop, hgt⟩ := (hasLargeOrder_eq_true_iff hr2).mp hord
  exact ⟨hr2, Nat.lt_succ_iff.mp hmem, hcop, hgt⟩

lemma findR_isSome_of_prime {n : ℕ} (hn : Nat.Prime n) : (findR n).isSome := by
  obtain ⟨r, hr2, hrle, hcop, hord⟩ := aks_order_r_bound_prime hn
  rw [findR, List.find?_isSome]
  refine ⟨r, List.mem_range.mpr ?_, ?_⟩
  · have : r ≤ rSearchBound n := hrle.trans (le_max_right 3 _)
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr2, (hasLargeOrder_eq_true_iff hr2).mpr ⟨hcop, hord⟩⟩

/-- Pure-math AKS (2004) deterministic primality test. -/
def aksCheck (n : ℕ) : Bool :=
  if n ≤ 1 then false
  else if n = 2 then true
  else if isPerfectPower n then false
  else
    match findR n with
    | none => false
    | some r =>
      if (List.range (min r (n - 1) + 1)).any fun a =>
          decide (2 ≤ a ∧ 1 < Nat.gcd a n ∧ Nat.gcd a n < n) then
        false
      else if n ≤ r then
        true
      else
        let L := Nat.sqrt (Nat.totient r) * (Nat.log2 n + 1)
        (List.range (L + 1)).all fun a =>
          decide (a = 0 ∨ ∀ k : Fin r, polyPowModCyclic n r a n k = cyclicXExpPlusC n r a n k)

/-- **AKS Completeness (`aks_prime_passes`)**:
Every prime number `n` passes `aksCheck n = true` (by the Frobenius endomorphism in
characteristic `n`). -/
theorem aks_prime_passes {n : ℕ} (hn : Nat.Prime n) : aksCheck n = true := by
  have hn2 : 2 ≤ n := hn.two_le
  have hnot1 : ¬ n ≤ 1 := by omega
  unfold aksCheck
  simp only [hnot1, ↓reduceIte]
  by_cases hn_eq2 : n = 2
  · simp [hn_eq2]
  · simp only [hn_eq2, ↓reduceIte]
    -- Step 1: A prime is not a perfect power.
    have hnotpp : isPerfectPower n = false := by
      rw [Bool.eq_false_iff]
      intro hpp
      obtain ⟨a, ha2, b, hb2, hab⟩ := (isPerfectPower_eq_true_iff hn2).mp hpp
      have hadvd : a ∣ n := hab ▸ dvd_pow_self a (by omega)
      rcases hn.eq_one_or_self_of_dvd a hadvd with h1 | hself
      · omega
      · subst hself
        have hgt : a < a ^ b := by
          calc a = a ^ 1 := (pow_one a).symm
            _ < a ^ b := Nat.pow_lt_pow_right hn.one_lt (by omega)
        omega
    simp only [hnotpp, Bool.false_eq_true, ↓reduceIte]
    -- Step 2: By aks_order_r_bound_prime, findR n returns some r.
    have hsome := findR_isSome_of_prime hn
    rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr_eq⟩
    rw [hr_eq]
    dsimp only
    -- Step 3: No a ∈ [2, min r (n - 1)] has 1 < gcd(a, n) < n.
    have hstep3 :
        ((List.range (min r (n - 1) + 1)).any fun a =>
          decide (2 ≤ a ∧ 1 < Nat.gcd a n ∧ Nat.gcd a n < n)) = false := by
      rw [Bool.eq_false_iff]
      intro hany
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hany
      obtain ⟨a, _, _, hg1, hgn⟩ := hany
      have hdvd : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
      rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
    simp only [hstep3, Bool.false_eq_true, ↓reduceIte]
    -- Step 4: If n ≤ r, returns true.
    by_cases hnr : n ≤ r
    · simp [hnr]
    · simp only [hnr, ↓reduceIte]
      -- Step 5: Frobenius in (ZMod n)[X] gives (X + C a)^n = X^n + C a.
      have : Fact (Nat.Prime n) := ⟨hn⟩
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro a _
      refine Or.inr fun k => ?_
      have heq : polyPowModCyclic n r a n = cyclicXExpPlusC n r a n := by
        rw [polyPowModCyclic_eq_polyToCyclic, ← polyToCyclic_X_pow_add_C]
        congr 1
        rw [add_pow_char, ← Polynomial.C_pow, ZMod.pow_card]
      exact congrFun heq k

end AKSAlgorithm

/-! ## Section 5: Cyclotomic Field, Introspective Endomorphisms, and Subgroup `H` -/

section AKSAlgebra

/-- Ideal `(X^r - 1)` in `(ZMod p)[X]`. -/
noncomputable abbrev idealXr (p r : ℕ) : Ideal (ZMod p)[X] :=
  Ideal.span {(Polynomial.X ^ r - 1 : (ZMod p)[X])}

/-- Quotient ring `(ZMod p)[X] / (X^r - 1)`. -/
abbrev Rp (p r : ℕ) : Type :=
  (ZMod p)[X] ⧸ idealXr p r

/-- Quotient map `(ZMod p)[X] →+* Rp p r`. -/
noncomputable abbrev mkRp (p r : ℕ) : (ZMod p)[X] →+* Rp p r :=
  Ideal.Quotient.mk (idealXr p r)

lemma mkRp_X_pow_r (p r : ℕ) : (mkRp p r Polynomial.X) ^ r = 1 := by
  have h0 : mkRp p r (Polynomial.X ^ r - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
  exact h0

/-- Reduction from `(ZMod n)[X] / (X^r - 1)` to `(ZMod p)[X] / (X^r - 1)` when `p ∣ n`. -/
lemma quotient_congr_reduce_prime {n p r a : ℕ} (hdvd : p ∣ n)
    (h : Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
          ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ n) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
          (Polynomial.X ^ n + Polynomial.C (a : ZMod n))) :
    (mkRp p r (Polynomial.X + Polynomial.C (a : ZMod p))) ^ n =
      mkRp p r (Polynomial.X ^ n + Polynomial.C (a : ZMod p)) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  let φ : (ZMod n)[X] →+* (ZMod p)[X] := Polynomial.mapRingHom (ZMod.castHom hdvd (ZMod p))
  have hmap := congrArg φ hq
  have hφ_lhs : φ ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ n -
      (Polynomial.X ^ n + Polynomial.C (a : ZMod n))) =
      (Polynomial.X + Polynomial.C (a : ZMod p)) ^ n -
        (Polynomial.X ^ n + Polynomial.C (a : ZMod p)) := by
    simp [φ]
  have hφ_rhs : φ ((Polynomial.X ^ r - 1) * q) = (Polynomial.X ^ r - 1) * φ q := by
    simp [φ]
  rw [hφ_lhs, hφ_rhs] at hmap
  have h0 : mkRp p r ((Polynomial.X + Polynomial.C (a : ZMod p)) ^ n -
      (Polynomial.X ^ n + Polynomial.C (a : ZMod p))) = 0 := by
    rw [hmap, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨φ q, rfl⟩
  rw [map_sub, map_pow, sub_eq_zero] at h0
  exact h0

/-- Ring endomorphism `σ_m : Rp p r →+* Rp p r` sending `X̄ ↦ X̄^m`. -/
noncomputable def sigmaRp (p r m : ℕ) : Rp p r →+* Rp p r :=
  Ideal.Quotient.lift (idealXr p r)
    (Polynomial.eval₂RingHom ((mkRp p r).comp Polynomial.C) ((mkRp p r Polynomial.X) ^ m))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      rw [map_mul, map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ← pow_mul, mul_comm m r, pow_mul, mkRp_X_pow_r, one_pow, sub_self, zero_mul])

lemma sigmaRp_mk (p r m : ℕ) (f : (ZMod p)[X]) :
    sigmaRp p r m (mkRp p r f) =
      Polynomial.eval₂ ((mkRp p r).comp Polynomial.C) ((mkRp p r Polynomial.X) ^ m) f := rfl

lemma sigmaRp_X (p r m : ℕ) :
    sigmaRp p r m (mkRp p r Polynomial.X) = (mkRp p r Polynomial.X) ^ m := by
  simp [sigmaRp_mk]

lemma sigmaRp_C (p r m : ℕ) (c : ZMod p) :
    sigmaRp p r m (mkRp p r (Polynomial.C c)) = mkRp p r (Polynomial.C c) := by
  simp [sigmaRp_mk]

lemma sigmaRp_comp (p r m₁ m₂ : ℕ) (u : Rp p r) :
    sigmaRp p r m₁ (sigmaRp p r m₂ u) = sigmaRp p r (m₁ * m₂) u := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, sigmaRp_C, sigmaRp_X]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 2
    ring

lemma sigmaRp_one (p r : ℕ) (u : Rp p r) : sigmaRp p r 1 u = u := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, sigmaRp_C, sigmaRp_X, pow_one]

lemma sigmaRp_eq_of_mod_eq {p r m₁ m₂ : ℕ} (hmod : m₁ % r = m₂ % r) (u : Rp p r) :
    sigmaRp p r m₁ u = sigmaRp p r m₂ u := by
  have hX : (mkRp p r Polynomial.X) ^ m₁ = (mkRp p r Polynomial.X) ^ m₂ := by
    have hpow : ∀ m, (mkRp p r Polynomial.X) ^ m = (mkRp p r Polynomial.X) ^ (m % r) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m r]
      rw [pow_add, pow_mul, mkRp_X_pow_r, one_pow, one_mul]
    rw [hpow m₁, hpow m₂, hmod]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  simp only [sigmaRp_mk, hX]

/-- Frobenius on `Rp p r`: for prime `p`, `sigmaRp p r p u = u ^ p` for every `u : Rp p r`. -/
lemma sigmaRp_prime_eq_pow {p r : ℕ} [Fact (Nat.Prime p)] (u : Rp p r) :
    sigmaRp p r p u = u ^ p := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← map_pow, ← map_pow, ← map_add, ← add_pow_char,
      map_pow, map_add]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, sigmaRp_C, sigmaRp_X]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j p]
    congr 1
    change mkRp p r (Polynomial.C c) = (mkRp p r (Polynomial.C c)) ^ p
    rw [← map_pow, ← Polynomial.C_pow, ZMod.pow_card]

/-- In `(ZMod p)[X]`, a squarefree polynomial dividing `f ^ k` divides `f`. -/
lemma squarefree_dvd_of_dvd_pow {p : ℕ} [Fact (Nat.Prime p)] {g f : (ZMod p)[X]}
    (hg : Squarefree g) {k : ℕ} (hdvd : g ∣ f ^ k) : g ∣ f := by
  have hg0 : g ≠ 0 := hg.ne_zero
  induction hdeg : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases hu : IsUnit g
    · exact hu.dvd
    · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
      rcases hq_dvd with ⟨g', rfl⟩
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_dvd_f : q ∣ f := hq_prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right q g') hdvd)
      have hsq' : Squarefree g' := hg.of_mul_right
      have hcop : IsCoprime q g' := by
        refine EuclideanDomain.isCoprime_of_dvd (fun ⟨hq0, _⟩ => hq_irr.ne_zero hq0) ?_
        intro w hw_nu _ hw_q hw_g'
        have hww : w * w ∣ q * g' := mul_dvd_mul hw_q hw_g'
        exact hw_nu (hg w hww)
      have hq_pos : 0 < q.natDegree := by
        by_contra h0
        have hq0 : q.natDegree = 0 := by omega
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hc, h, map_zero])
        exact hq_irr.not_isUnit (by rw [hc]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hg'0 : g' ≠ 0 := right_ne_zero_of_mul hg0
      have hdeg_lt : g'.natDegree < d := by
        rw [← hdeg, Polynomial.natDegree_mul hq_irr.ne_zero hg'0]
        omega
      have hg'_dvd_f : g' ∣ f := ih g'.natDegree hdeg_lt hsq' (dvd_trans (dvd_mul_left g' q) hdvd) hg'0 rfl
      exact hcop.mul_dvd hq_dvd_f hg'_dvd_f

/-- Reducedness of `Rp p r` for `Nat.Coprime p r`: `u ^ p = 0 → u = 0`. -/
lemma Rp_eq_zero_of_pow_prime_eq_zero {p r : ℕ} [hp : Fact (Nat.Prime p)]
    (hcop : Nat.Coprime p r) {u : Rp p r} (hu : u ^ p = 0) : u = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h0
    have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
    have hgcd : p ∣ Nat.gcd p r := Nat.dvd_gcd dvd_rfl hpr
    rw [hcop.gcd_eq_one] at hgcd
    exact hp.out.not_dvd_one hgcd
  have hsep : (Polynomial.X ^ r - 1 : (ZMod p)[X]).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : ZMod p) hr_ne one_ne_zero
  have hsqf : Squarefree (Polynomial.X ^ r - 1 : (ZMod p)[X]) := hsep.squarefree
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hu
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact squarefree_dvd_of_dvd_pow hsqf hu

/-- An exponent `m` is introspective for `u : Rp p r` iff `u ^ m = σ_m(u)`. -/
def IsIntrospective (p r m : ℕ) (u : Rp p r) : Prop :=
  u ^ m = sigmaRp p r m u

lemma isIntrospective_one (p r : ℕ) (u : Rp p r) : IsIntrospective p r 1 u := by
  simp [IsIntrospective, sigmaRp_one]

lemma isIntrospective_prime {p r : ℕ} [Fact (Nat.Prime p)] (u : Rp p r) :
    IsIntrospective p r p u :=
  (sigmaRp_prime_eq_pow u).symm

lemma isIntrospective_mul_elem {p r m : ℕ} {u v : Rp p r}
    (hu : IsIntrospective p r m u) (hv : IsIntrospective p r m v) :
    IsIntrospective p r m (u * v) := by
  unfold IsIntrospective at *
  rw [mul_pow, map_mul, hu, hv]

lemma isIntrospective_pow_elem {p r m : ℕ} {u : Rp p r}
    (hu : IsIntrospective p r m u) (k : ℕ) :
    IsIntrospective p r m (u ^ k) := by
  unfold IsIntrospective at *
  rw [map_pow, ← pow_mul, mul_comm k m, pow_mul, hu]

lemma isIntrospective_prod_elem {p r m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Rp p r)
    (hf : ∀ i ∈ s, IsIntrospective p r m (f i)) :
    IsIntrospective p r m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsIntrospective]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isIntrospective_mul_elem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isIntrospective_mul_exp {p r m₁ m₂ : ℕ} {u : Rp p r}
    (h1 : IsIntrospective p r m₁ u) (h2 : IsIntrospective p r m₂ u) :
    IsIntrospective p r (m₁ * m₂) u := by
  unfold IsIntrospective at *
  rw [pow_mul, h1, ← map_pow, h2, sigmaRp_comp]

lemma isIntrospective_pow_exp {p r m : ℕ} {u : Rp p r}
    (h : IsIntrospective p r m u) (k : ℕ) :
    IsIntrospective p r (m ^ k) u := by
  induction k with
  | zero => simpa using isIntrospective_one p r u
  | succ k ih =>
    rw [pow_succ]
    exact isIntrospective_mul_exp ih h

/-- Key AKS cancellation: if `p * q` is introspective for `u` and `Nat.Coprime p r`,
then `q` is also introspective for `u`! -/
lemma isIntrospective_of_mul_prime {p r q : ℕ} [Fact (Nat.Prime p)] (hcop : Nat.Coprime p r)
    {u : Rp p r} (h : IsIntrospective p r (p * q) u) :
    IsIntrospective p r q u := by
  unfold IsIntrospective at *
  have hdiff_pow : (u ^ q - sigmaRp p r q u) ^ p = 0 := by
    rw [← sigmaRp_prime_eq_pow, map_sub, map_pow, sigmaRp_prime_eq_pow,
      ← pow_mul, sigmaRp_comp, h, sub_self]
  exact sub_eq_zero.mp (Rp_eq_zero_of_pow_prime_eq_zero hcop hdiff_pow)

/-- Every `r`-th cyclotomic polynomial over `ZMod p` (for `r ≥ 2`) has an irreducible factor `h`. -/
lemma exists_cyclotomic_irred_factor (p r : ℕ) [Fact (Nat.Prime p)] (hr : 2 ≤ r) :
    ∃ h : (ZMod p)[X], Irreducible h ∧ h ∣ Polynomial.cyclotomic r (ZMod p) := by
  have hdeg : (Polynomial.cyclotomic r (ZMod p)).natDegree = Nat.totient r :=
    Polynomial.natDegree_cyclotomic r (ZMod p)
  have htot_pos : 0 < Nat.totient r := Nat.totient_pos.mpr (by omega)
  have hne0 : Polynomial.cyclotomic r (ZMod p) ≠ 0 := Polynomial.cyclotomic_ne_zero r (ZMod p)
  have hnu : ¬ IsUnit (Polynomial.cyclotomic r (ZMod p)) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  exact WfDvdMonoid.exists_irreducible_factor hnu hne0

/-- Given an irreducible factor `h ∣ cyclotomic r (ZMod p)` with `Nat.Coprime p r`,
`AdjoinRoot.root h` is a primitive `r`-th root of unity in `AdjoinRoot h`. -/
lemma adjoinRoot_isPrimitiveRoot {p r : ℕ} [hp : Fact (Nat.Prime p)]
    (hcop : Nat.Coprime p r) {h : (ZMod p)[X]} [Fact (Irreducible h)]
    (hdvd : h ∣ Polynomial.cyclotomic r (ZMod p)) :
    IsPrimitiveRoot (AdjoinRoot.root h) r := by
  have hr_ne_p : (r : ZMod p) ≠ 0 := by
    intro h0
    have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
    have hgcd : p ∣ Nat.gcd p r := Nat.dvd_gcd dvd_rfl hpr
    rw [hcop.gcd_eq_one] at hgcd
    exact hp.out.not_dvd_one hgcd
  have hr_ne_F : (r : AdjoinRoot h) ≠ 0 := by
    intro h0
    have hcast : AdjoinRoot.of h (r : ZMod p) = 0 := by simpa using h0
    exact hr_ne_p ((AdjoinRoot.of h).injective (by simpa using hcast))
  have : NeZero (r : AdjoinRoot h) := ⟨hr_ne_F⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  rcases hdvd with ⟨q, hq⟩
  have hmap : Polynomial.cyclotomic r (AdjoinRoot h) =
      (Polynomial.cyclotomic r (ZMod p)).map (AdjoinRoot.of h) :=
    (Polynomial.map_cyclotomic r (AdjoinRoot.of h)).symm
  rw [Polynomial.IsRoot.def, hmap, hq, Polynomial.map_mul, Polynomial.eval_mul]
  have hroot : Polynomial.eval (AdjoinRoot.root h) (h.map (AdjoinRoot.of h)) = 0 := by
    have hae := AdjoinRoot.aeval_eq (f := h) h
    rw [AdjoinRoot.mk_self, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hae
    exact hae
  rw [hroot, zero_mul]

/-- Canonical ring homomorphism `phiAdjoin : Rp p r →+* AdjoinRoot h` induced by `X̄ ↦ root h`. -/
noncomputable def phiAdjoin {p r : ℕ} [Fact (Nat.Prime p)] {h : (ZMod p)[X]}
    (hdvd : h ∣ Polynomial.cyclotomic r (ZMod p)) : Rp p r →+* AdjoinRoot h :=
  Ideal.Quotient.lift (idealXr p r) (AdjoinRoot.mk h) (fun f hf => by
    rw [Ideal.mem_span_singleton] at hf
    rcases hf with ⟨q, rfl⟩
    have hxr : h ∣ (Polynomial.X ^ r - 1 : (ZMod p)[X]) :=
      dvd_trans hdvd (Polynomial.cyclotomic.dvd_X_pow_sub_one r (ZMod p))
    rcases hxr with ⟨t, ht⟩
    rw [ht, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, zero_mul])

lemma phiAdjoin_mk {p r : ℕ} [Fact (Nat.Prime p)] {h : (ZMod p)[X]}
    (hdvd : h ∣ Polynomial.cyclotomic r (ZMod p)) (f : (ZMod p)[X]) :
    phiAdjoin hdvd (mkRp p r f) = Polynomial.aeval (AdjoinRoot.root h) f := by
  change AdjoinRoot.mk h f = Polynomial.aeval (AdjoinRoot.root h) f
  exact (AdjoinRoot.aeval_eq f).symm

lemma phiAdjoin_sigma {p r : ℕ} [Fact (Nat.Prime p)] {h : (ZMod p)[X]}
    (hdvd : h ∣ Polynomial.cyclotomic r (ZMod p)) (m : ℕ) (f : (ZMod p)[X]) :
    phiAdjoin hdvd (sigmaRp p r m (mkRp p r f)) =
      Polynomial.aeval ((AdjoinRoot.root h) ^ m) f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, sigmaRp_C, sigmaRp_X, phiAdjoin_mk,
      Polynomial.aeval_C, Polynomial.aeval_X]

/-- In a finite commutative group `G`, every element of `Subgroup.closure {a, b}` has the form
`a ^ i * b ^ j` for some `i, j : ℕ`. -/
lemma mem_closure_pair_exists_nat_pow {G : Type*} [CommGroup G] [Finite G]
    (a b : G) {x : G} (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    ∃ i j : ℕ, a ^ i * b ^ j = x := by
  -- Show the set {a^i * b^j | i, j : ℕ} is a subgroup containing {a, b}.
  let S : Subgroup G :=
    { carrier := {y | ∃ i j : ℕ, a ^ i * b ^ j = y}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
        exact ⟨i₁ + i₂, j₁ + j₂, by rw [pow_add, pow_add, mul_mul_mul_comm]⟩
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        have hfin : IsOfFinOrder (a ^ i * b ^ j) := isOfFinOrder_of_finite _
        have hpos : 0 < orderOf (a ^ i * b ^ j) := hfin.orderOf_pos
        set o := orderOf (a ^ i * b ^ j)
        refine ⟨i * (o - 1), j * (o - 1), ?_⟩
        have h1 : a ^ (i * (o - 1)) * b ^ (j * (o - 1)) = (a ^ i * b ^ j) ^ (o - 1) := by
          rw [mul_pow, pow_mul, pow_mul]
        rw [h1]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one] }
  have hle : Subgroup.closure ({a, b} : Set G) ≤ S := by
    rw [Subgroup.closure_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  exact hle hx

end AKSAlgebra

/-! ## Section 6: Cardinality Bounds, `aks_composite_fails`, and `aksCheck_iff_prime` -/

section AKSSoundness

/-- The finite set of `L`-tuples of natural numbers with sum at most `d`. -/
def tuplesSumLe (L d : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L => Finset.range (d + 1)).filter fun e => (∑ i : Fin L, e i) ≤ d

lemma mem_tuplesSumLe {L d : ℕ} {e : Fin L → ℕ} :
    e ∈ tuplesSumLe L d ↔ (∑ i : Fin L, e i) ≤ d := by
  simp only [tuplesSumLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hi : e i ≤ ∑ j : Fin L, e j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Stars-and-bars cardinality: `# { e : Fin L → ℕ | ∑ e ≤ d } = C(d + L, L)`. -/
theorem card_tuplesSumLe (L d : ℕ) : (tuplesSumLe L d).card = Nat.choose (d + L) L := by
  induction L generalizing d with
  | zero =>
    have hsub : tuplesSumLe 0 d = {Fin.elim0} := by
      ext e
      simp only [mem_tuplesSumLe, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, true_iff]
      ext i; exact Fin.elim0 i
    rw [hsub, Finset.card_singleton, Nat.choose_zero_right]
  | succ L ihL =>
    induction d with
    | zero =>
      have hsub : tuplesSumLe (L + 1) 0 = {fun _ => 0} := by
        ext e
        simp only [mem_tuplesSumLe, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff,
          Finset.mem_univ, true_implies]
        exact ⟨fun h => funext h, fun h i => by rw [h]⟩
      rw [hsub, Finset.card_singleton, zero_add, Nat.choose_self]
    | succ d ihd =>
      -- Partition `tuplesSumLe (L + 1) (d + 1)` into `e 0 = 0` and `e 0 ≥ 1`.
      let S0 := (tuplesSumLe (L + 1) (d + 1)).filter fun e => e 0 = 0
      let S1 := (tuplesSumLe (L + 1) (d + 1)).filter fun e => e 0 ≠ 0
      have hpart : (tuplesSumLe (L + 1) (d + 1)).card = S0.card + S1.card := by
        simpa [S0, S1] using (Finset.card_filter_add_card_filter_not (s := tuplesSumLe (L + 1) (d + 1))
          (p := fun e => e 0 = 0)).symm
      -- Bijection S0 ≃ tuplesSumLe L (d + 1) via Fin.cons 0.
      have hcard0 : S0.card = (tuplesSumLe L (d + 1)).card := by
        refine Finset.card_bij (fun e _ => fun i : Fin L => e i.succ) ?_ ?_ ?_
        · intro e he
          simp only [S0, Finset.mem_filter, mem_tuplesSumLe, Fin.sum_univ_succ] at he ⊢
          omega
        · intro e₁ he₁ e₂ he₂ heq
          simp only [S0, Finset.mem_filter] at he₁ he₂
          ext i
          cases i using Fin.cases with
          | zero => rw [he₁.2, he₂.2]
          | succ j => exact congrFun heq j
        · intro f hf
          refine ⟨Fin.cons 0 f, ?_, ?_⟩
          · simp only [S0, Finset.mem_filter, mem_tuplesSumLe, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ, zero_add] at hf ⊢
            exact ⟨hf, trivial⟩
          · ext j; simp
      -- Bijection S1 ≃ tuplesSumLe (L + 1) d via decrementing coordinate 0.
      have hcard1 : S1.card = (tuplesSumLe (L + 1) d).card := by
        refine Finset.card_bij
          (fun e _ => fun i : Fin (L + 1) => if i = 0 then e 0 - 1 else e i) ?_ ?_ ?_
        · intro e he
          simp only [S1, Finset.mem_filter, mem_tuplesSumLe, Fin.sum_univ_succ] at he ⊢
          simp only [↓reduceIte, Fin.succ_ne_zero]
          omega
        · intro e₁ he₁ e₂ he₂ heq
          simp only [S1, Finset.mem_filter] at he₁ he₂
          ext i
          by_cases hi : i = 0
          · subst hi
            have h0 := congrFun heq 0
            simp only [↓reduceIte] at h0
            omega
          · have h1 := congrFun heq i
            simpa [hi] using h1
        · intro f hf
          refine ⟨fun i => if i = 0 then f 0 + 1 else f i, ?_, ?_⟩
          · simp only [S1, Finset.mem_filter, mem_tuplesSumLe, Fin.sum_univ_succ] at hf ⊢
            simp only [↓reduceIte, Fin.succ_ne_zero]
            omega
          · ext i
            by_cases hi : i = 0
            · subst hi; simp
            · simp [hi]
      rw [hpart, hcard0, hcard1, ihL (d + 1), ihd]
      have hadd0 : d + (L + 1) = d + L + 1 := by omega
      have hadd1 : d + 1 + L = d + L + 1 := by omega
      have hadd2 : d + 1 + (L + 1) = (d + L + 1) + 1 := by omega
      rw [hadd0, hadd1, hadd2]
      exact (Nat.choose_succ_succ (d + L + 1) L).symm

/-- Central binomial lower bound: `2^k ≤ C(2k, k)` for all `k`. -/
lemma two_pow_le_choose_two_mul (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      have heq : 2 * k + 1 - k = k + 1 := by omega
      rwa [heq] at this
    have hstep : 2 * Nat.choose (2 * k) k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsym, ← two_mul]
      exact Nat.mul_le_mul_left 2 (Nat.choose_le_choose k (by omega))
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      _ ≤ 2 * Nat.choose (2 * k) k := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.choose (2 * (k + 1)) (k + 1) := hstep

/-- Monotonicity of `C(a + b, b)` in both arguments. -/
lemma choose_add_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose (a₁ + b₁) b₁ ≤ Nat.choose (a₂ + b₂) b₂ := by
  calc Nat.choose (a₁ + b₁) b₁
      ≤ Nat.choose (a₂ + b₁) b₁ := Nat.choose_le_choose b₁ (by omega)
    _ = Nat.choose (a₂ + b₁) a₂ := by rw [Nat.choose_symm_add]
    _ ≤ Nat.choose (a₂ + b₂) a₂ := Nat.choose_le_choose a₂ (by omega)
    _ = Nat.choose (a₂ + b₂) b₂ := by rw [Nat.choose_symm_add]

/-- Product of linear factors `∏_{i < L} (X + (i + 1)) ^ (e i)` over `ZMod p`. -/
noncomputable def polyTuple (p L : ℕ) (e : Fin L → ℕ) : (ZMod p)[X] :=
  ∏ i : Fin L, (Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : ZMod p)) ^ (e i)

lemma polyTuple_ne_zero {p L : ℕ} [Fact (Nat.Prime p)] (e : Fin L → ℕ) :
    polyTuple p L e ≠ 0 := by
  unfold polyTuple
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)

lemma natDegree_polyTuple {p L : ℕ} [Fact (Nat.Prime p)] (e : Fin L → ℕ) :
    (polyTuple p L e).natDegree = ∑ i : Fin L, e i := by
  unfold polyTuple
  have hmonic : ∀ i : Fin L,
      ((Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : ZMod p)) ^ (e i)).Monic :=
    fun i => (Polynomial.monic_X_add_C _).pow (e i)
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmonic i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
    Polynomial.natDegree_X_add_C, mul_one]

/-- Distinct exponent tuples `e : Fin L → ℕ` yield distinct polynomials `polyTuple p L e`
whenever `L < p`. -/
lemma polyTuple_injective {p L : ℕ} [hp : Fact (Nat.Prime p)] (hLp : L < p) :
    Function.Injective (polyTuple p L) := by
  have hrm : ∀ (s : Finset (Fin L)) (e : Fin L → ℕ) (i₀ : Fin L),
      Polynomial.rootMultiplicity (-((i₀.val + 1 : ℕ) : ZMod p))
        (∏ i ∈ s, (Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : ZMod p)) ^ (e i)) =
      if i₀ ∈ s then e i₀ else 0 := by
    intro s e i₀
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hf0 : (Polynomial.X + Polynomial.C ((a.val + 1 : ℕ) : ZMod p)) ^ (e a) ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)
      have hg0 : (∏ i ∈ s, (Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : ZMod p)) ^ (e i)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _; exact pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hf0 hg0), ih]
      by_cases hai : i₀ = a
      · subst hai
        have hxa : (Polynomial.X + Polynomial.C ((i₀.val + 1 : ℕ) : ZMod p)) =
            Polynomial.X - Polynomial.C (-((i₀.val + 1 : ℕ) : ZMod p)) := by
          rw [map_neg, sub_neg_eq_add]
        rw [hxa, Polynomial.rootMultiplicity_X_sub_C_pow]
        simp [ha]
      · have hne_mod : (-((i₀.val + 1 : ℕ) : ZMod p)) + ((a.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have heq_z : ((a.val + 1 : ℕ) : ZMod p) = ((i₀.val + 1 : ℕ) : ZMod p) :=
            eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0)
          have hmod := (ZMod.natCast_eq_natCast_iff' (a.val + 1) (i₀.val + 1) p).mp heq_z
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          exact hai (Fin.ext (by omega))
        have hrm0 : Polynomial.rootMultiplicity (-((i₀.val + 1 : ℕ) : ZMod p))
            ((Polynomial.X + Polynomial.C ((a.val + 1 : ℕ) : ZMod p)) ^ (e a)) = 0 := by
          apply Polynomial.rootMultiplicity_eq_zero
          simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C]
          exact pow_ne_zero _ hne_mod
        rw [hrm0, zero_add]
        simp [hai]
  intro e₁ e₂ heq
  ext i₀
  have h1 := hrm Finset.univ e₁ i₀
  have h2 := hrm Finset.univ e₂ i₀
  change Polynomial.rootMultiplicity _ (polyTuple p L e₁) = _ at h1
  change Polynomial.rootMultiplicity _ (polyTuple p L e₂) = _ at h2
  rw [heq] at h1
  simp only [Finset.mem_univ, ↓reduceIte] at h1 h2
  exact h1.symm.trans h2

/-- If `n ≥ 2` is composite and not a perfect power, and `p` is a prime divisor of `n`,
then `q := n / p` satisfies `q ≥ 2`, `p * q = n`, and `(i, j) ↦ q^i * p^j` is injective on `ℕ × ℕ`. -/
lemma mul_pow_injective_of_not_perfect_power {n p : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (hnpp : ¬ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = n) (hp : Nat.Prime p) (hpdvd : p ∣ n) :
    2 ≤ n / p ∧ p * (n / p) = n ∧
      ∀ i₁ j₁ i₂ j₂ : ℕ, (n / p) ^ i₁ * p ^ j₁ = (n / p) ^ i₂ * p ^ j₂ →
        i₁ = i₂ ∧ j₁ = j₂ := by
  set q := n / p
  have hpq : p * q = n := Nat.mul_div_cancel' hpdvd
  have hq2 : 2 ≤ q := by
    have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hpq; omega
    have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hpq; exact hnp (hpq ▸ hp)
    exact Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hq0) hq1.symm
  refine ⟨hq2, hpq, ?_⟩
  -- Key helper: q^a ≠ p^b for all a ≥ 1, b ≥ 0.
  have hqpow_ne : ∀ a b : ℕ, 1 ≤ a → q ^ a ≠ p ^ b := by
    intro a b ha heq
    -- Every prime factor of q divides p^b, hence equals p.
    have hpf : ∀ r', r' ∈ q.primeFactors → r' = p := by
      intro r' hr'
      rw [Nat.mem_primeFactors] at hr'
      have hdvd_pb : r' ∣ p ^ b := heq ▸ dvd_trans hr'.2.1 (dvd_pow_self q (by omega))
      exact (Nat.prime_dvd_prime_iff_eq hr'.1 hp).mp (hr'.1.dvd_of_dvd_pow hdvd_pb)
    have hq_eq_ppow : q = p ^ (q.factorization p) := by
      have hprod := Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
      rw [Finsupp.prod] at hprod
      have hsupp : q.factorization.support ⊆ {p} := by
        intro r' hr'
        rw [Nat.support_factorization] at hr'
        exact Finset.mem_singleton.mpr (hpf r' hr')
      have hsupp_eq : q.factorization.support = {p} := by
        refine Finset.Subset.antisymm hsupp ?_
        rw [Finset.singleton_subset_iff]
        have hne_empty : q.factorization.support.Nonempty := by
          obtain ⟨r', hr'p, hr'd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
          exact ⟨r', by rw [Nat.support_factorization, Nat.mem_primeFactors]; exact ⟨hr'p, hr'd, by omega⟩⟩
        obtain ⟨r', hr'⟩ := hne_empty
        have hr'p := Finset.mem_singleton.mp (hsupp hr')
        rwa [← hr'p]
      rw [hsupp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have he_pos : 1 ≤ q.factorization p := by
      by_contra h0
      have he0 : q.factorization p = 0 := by omega
      rw [he0, pow_zero] at hq_eq_ppow
      omega
    have hn_pp : p ^ (q.factorization p + 1) = n := by
      rw [pow_succ', ← hq_eq_ppow, hpq]
    exact hnpp ⟨p, hp.two_le, q.factorization p + 1, by omega, hn_pp⟩
  intro i₁ j₁ i₂ j₂ heq
  by_cases hi : i₁ = i₂
  · subst hi
    have hqpos : 0 < q ^ i₁ := pow_pos (by omega) i₁
    have hp_eq : p ^ j₁ = p ^ j₂ := Nat.eq_of_mul_eq_mul_left hqpos heq
    exact ⟨rfl, Nat.pow_right_injective hp.two_le hp_eq⟩
  · exfalso
    rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
    · -- i₁ < i₂: must have j₂ < j₁
      by_cases hj : j₁ ≤ j₂
      · have h1 : q ^ i₁ < q ^ i₂ := Nat.pow_lt_pow_right (by omega) hlt
        have h2 : p ^ j₁ ≤ p ^ j₂ := Nat.pow_le_pow_right hp.pos hj
        have hmul : q ^ i₁ * p ^ j₁ < q ^ i₂ * p ^ j₂ :=
          Nat.mul_lt_mul_of_lt_of_le' h1 h2 (pow_pos hp.pos j₁)
        omega
      · have hjgt : j₂ < j₁ := by omega
        have hcancel : (q ^ i₁ * p ^ j₂) * p ^ (j₁ - j₂) = (q ^ i₁ * p ^ j₂) * q ^ (i₂ - i₁) := by
          calc (q ^ i₁ * p ^ j₂) * p ^ (j₁ - j₂)
              = q ^ i₁ * (p ^ j₂ * p ^ (j₁ - j₂)) := by ring
            _ = q ^ i₁ * p ^ (j₂ + (j₁ - j₂)) := by rw [← pow_add]
            _ = q ^ i₁ * p ^ j₁ := by rw [Nat.add_sub_cancel' (by omega)]
            _ = q ^ i₂ * p ^ j₂ := heq
            _ = q ^ (i₁ + (i₂ - i₁)) * p ^ j₂ := by rw [Nat.add_sub_cancel' (by omega)]
            _ = (q ^ i₁ * q ^ (i₂ - i₁)) * p ^ j₂ := by rw [pow_add]
            _ = (q ^ i₁ * p ^ j₂) * q ^ (i₂ - i₁) := by ring
        have hpos : 0 < q ^ i₁ * p ^ j₂ := Nat.mul_pos (pow_pos (by omega) _) (pow_pos hp.pos _)
        have heq' := (Nat.eq_of_mul_eq_mul_left hpos hcancel).symm
        exact hqpow_ne (i₂ - i₁) (j₁ - j₂) (by omega) heq'
    · -- i₂ < i₁: symmetric
      by_cases hj : j₂ ≤ j₁
      · have h1 : q ^ i₂ < q ^ i₁ := Nat.pow_lt_pow_right (by omega) hgt
        have h2 : p ^ j₂ ≤ p ^ j₁ := Nat.pow_le_pow_right hp.pos hj
        have hmul : q ^ i₂ * p ^ j₂ < q ^ i₁ * p ^ j₁ :=
          Nat.mul_lt_mul_of_lt_of_le' h1 h2 (pow_pos hp.pos j₂)
        omega
      · have hjgt : j₁ < j₂ := by omega
        have hcancel : (q ^ i₂ * p ^ j₁) * q ^ (i₁ - i₂) = (q ^ i₂ * p ^ j₁) * p ^ (j₂ - j₁) := by
          calc (q ^ i₂ * p ^ j₁) * q ^ (i₁ - i₂)
              = (q ^ i₂ * q ^ (i₁ - i₂)) * p ^ j₁ := by ring
            _ = q ^ (i₂ + (i₁ - i₂)) * p ^ j₁ := by rw [← pow_add]
            _ = q ^ i₁ * p ^ j₁ := by rw [Nat.add_sub_cancel' (by omega)]
            _ = q ^ i₂ * p ^ j₂ := heq
            _ = q ^ i₂ * p ^ (j₁ + (j₂ - j₁)) := by rw [Nat.add_sub_cancel' (by omega)]
            _ = q ^ i₂ * (p ^ j₁ * p ^ (j₂ - j₁)) := by rw [pow_add]
            _ = (q ^ i₂ * p ^ j₁) * p ^ (j₂ - j₁) := by ring
        have hpos : 0 < q ^ i₂ * p ^ j₁ := Nat.mul_pos (pow_pos (by omega) _) (pow_pos hp.pos _)
        have heq' := Nat.eq_of_mul_eq_mul_left hpos hcancel
        exact hqpow_ne (i₁ - i₂) (j₂ - j₁) (by omega) heq'

/-- **Main AKS Soundness Theorem (`aks_composite_fails`)**:
If `aksCheck n = true`, then `n` is prime! -/
theorem aks_composite_fails {n : ℕ} (hcheck : aksCheck n = true) : Nat.Prime n := by
  unfold aksCheck at hcheck
  by_cases hn1 : n ≤ 1
  · simp [hn1] at hcheck
  simp only [hn1, ↓reduceIte] at hcheck
  by_cases hn2eq : n = 2
  · subst hn2eq; exact Nat.prime_two
  simp only [hn2eq, ↓reduceIte] at hcheck
  have hn2 : 2 ≤ n := by omega
  by_cases hpp : isPerfectPower n = true
  · simp [hpp] at hcheck
  have hpp_f : isPerfectPower n = false := Bool.eq_false_iff.mpr hpp
  simp only [hpp_f, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hnpp : ¬ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = n := fun h => hpp ((isPerfectPower_eq_true_iff hn2).mpr h)
  -- Extract r from Step 2.
  cases hfind : findR n with
  | none =>
    simp [hfind] at hcheck
  | some r =>
    simp only [hfind] at hcheck
    obtain ⟨hr2, _, hcop_nr, hord_gt⟩ := findR_eq_some_spec hfind
    -- Extract Step 3 (no nontrivial gcd in [2, min r (n - 1)]).
    by_cases hstep3 :
        ((List.range (min r (n - 1) + 1)).any fun a =>
          decide (2 ≤ a ∧ 1 < Nat.gcd a n ∧ Nat.gcd a n < n)) = true
    · simp only [hstep3, ↓reduceIte, Bool.false_eq_true] at hcheck
    have hstep3_f :
        ((List.range (min r (n - 1) + 1)).any fun a =>
          decide (2 ≤ a ∧ 1 < Nat.gcd a n ∧ Nat.gcd a n < n)) = false :=
      Bool.eq_false_iff.mpr hstep3
    simp only [hstep3_f, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hno_gcd : ∀ a, 2 ≤ a → a ≤ min r (n - 1) → ¬ (1 < Nat.gcd a n ∧ Nat.gcd a n < n) := by
      intro a ha2 hale hg
      apply hstep3
      rw [List.any_eq_true]
      exact ⟨a, List.mem_range.mpr (by omega), decide_eq_true ⟨ha2, hg⟩⟩
    -- Step 4: If n ≤ r, then every 2 ≤ a ≤ n - 1 has gcd(a, n) = 1 or n, so n is prime!
    by_cases hnr : n ≤ r
    · by_contra hnp
      set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h => hnp (h ▸ hp))
      have hple : p ≤ min r (n - 1) := by omega
      have hgcd : Nat.gcd p n = p := Nat.gcd_eq_left hpdvd
      exact hno_gcd p hp.two_le hple ⟨by rw [hgcd]; exact hp.one_lt, by rw [hgcd]; exact hplt⟩
    -- Step 5: r < n and all polynomial congruences hold for 1 ≤ a ≤ L.
    simp only [hnr, ↓reduceIte] at hcheck
    set B := Nat.log2 n + 1
    set L := Nat.sqrt (Nat.totient r) * B
    have hr_lt_n : r < n := by omega
    have hB2 : 2 ≤ B := by
      have := one_le_log2_of_two_le hn2
      omega
    have hstep5 : ∀ a, 1 ≤ a → a ≤ L →
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
            ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ n) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ r - 1 : (ZMod n)[X])})
            (Polynomial.X ^ n + Polynomial.C (a : ZMod n)) := by
      intro a ha1 haL
      rw [← polyPowModCyclic_eq_iff_quotient (by omega : 0 < r)]
      rw [List.all_eq_true] at hcheck
      have ha_chk := hcheck a (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at ha_chk
      rcases ha_chk with ha0 | hfun
      · omega
      · exact funext hfun
    -- Now prove Nat.Prime n by contradiction!
    by_contra hnp
    set p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h => hnp (h ▸ hp))
    -- Every prime factor p of n satisfies r < p (by Step 3).
    have hr_lt_p : r < p := by
      by_contra hle
      have hple : p ≤ min r (n - 1) := by omega
      have hgcd : Nat.gcd p n = p := Nat.gcd_eq_left hpdvd
      exact hno_gcd p hp.two_le hple ⟨by rw [hgcd]; exact hp.one_lt, by rw [hgcd]; exact hplt⟩
    -- Obtain q = n / p ≥ 2 with p * q = n and injectivity of (i, j) ↦ q^i * p^j.
    obtain ⟨hq2, hpq, hmul_inj⟩ :=
      mul_pow_injective_of_not_perfect_power hn2 hnp hnpp hp hpdvd
    set q := n / p
    have hcop_pr : Nat.Coprime p r := hcop_nr.coprime_dvd_left hpdvd
    have hcop_qr : Nat.Coprime q r := hcop_nr.coprime_dvd_left ⟨p, by rw [mul_comm]; exact hpq.symm⟩
    -- Choose an irreducible factor h ∣ cyclotomic r (ZMod p) and form F = AdjoinRoot h.
    obtain ⟨h, hh_irr, hh_dvd⟩ := exists_cyclotomic_irred_factor p r hr2
    have : Fact (Irreducible h) := ⟨hh_irr⟩
    let F := AdjoinRoot h
    let α : F := AdjoinRoot.root h
    have hprim : IsPrimitiveRoot α r := adjoinRoot_isPrimitiveRoot hcop_pr hh_dvd
    -- Form subgroup H = ⟨uq, up⟩ ≤ (ZMod r)ˣ and let t = |H|, s = ⌊√t⌋.
    have : NeZero r := ⟨by omega⟩
    let uq : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop_qr
    let up : (ZMod r)ˣ := ZMod.unitOfCoprime p hcop_pr
    let un : (ZMod r)ˣ := ZMod.unitOfCoprime n hcop_nr
    let H : Subgroup (ZMod r)ˣ := Subgroup.closure ({uq, up} : Set (ZMod r)ˣ)
    classical
    let t := Fintype.card H
    let s := Nat.sqrt t
    -- Show un = up * uq ∈ H, hence orderOf (n : ZMod r) ≤ t ≤ totient r.
    have hun_eq : un = up * uq := by
      ext
      simp only [un, up, uq, Units.val_mul, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_mul, hpq]
    have hun_mem : un ∈ H := by
      rw [hun_eq]
      exact H.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have hord_un : orderOf (n : ZMod r) = orderOf un := by
      have := orderOf_units (y := un)
      simpa [un, ZMod.coe_unitOfCoprime] using this
    have hord_le_t : orderOf (n : ZMod r) ≤ t := by
      rw [hord_un]
      have hord_sub : orderOf (⟨un, hun_mem⟩ : H) = orderOf un :=
        (Subgroup.orderOf_coe ⟨un, hun_mem⟩).symm
      rw [← hord_sub]
      exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
    have ht_le_tot : t ≤ Nat.totient r := by
      calc t = Fintype.card H := rfl
        _ ≤ Fintype.card (ZMod r)ˣ := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = Nat.totient r := ZMod.card_units_eq_totient r
    -- Key numeric inequalities: B^2 < t ≤ totient r < r < p, B ≤ s, s*B ≤ t - 1, s*B ≤ L < p.
    have hB2_lt_t : B ^ 2 < t := lt_of_lt_of_le hord_gt hord_le_t
    have htot_lt_r : Nat.totient r < r := Nat.totient_lt r (by omega)
    have hB_le_s : B ≤ s := by
      by_contra hlt
      push Not at hlt
      have h1 : s + 1 ≤ B := by omega
      have h2 : (s + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : t < (s + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt t
      omega
    have hs_ge2 : 2 ≤ s := le_trans hB2 hB_le_s
    have hs_le_sqtot : s ≤ Nat.sqrt (Nat.totient r) := Nat.sqrt_le_sqrt ht_le_tot
    have hsB_le_L : s * B ≤ L := Nat.mul_le_mul_right B hs_le_sqtot
    have hsB_le_t1 : s * B ≤ t - 1 := by
      have hs2_le_t : s * s ≤ t := Nat.sqrt_le t
      by_cases hEq : s = B
      · have : s * B = B ^ 2 := by rw [hEq, sq]
        omega
      · have hgt : B + 1 ≤ s := by omega
        have : s * B + s ≤ s * s := by nlinarith
        omega
    have hL_lt_p : L < p := by
      have hB_le_sqtot : B ≤ Nat.sqrt (Nat.totient r) := le_trans hB_le_s hs_le_sqtot
      have hL_le_tot : L ≤ Nat.totient r :=
        calc L = Nat.sqrt (Nat.totient r) * B := rfl
          _ ≤ Nat.sqrt (Nat.totient r) * Nat.sqrt (Nat.totient r) :=
              Nat.mul_le_mul_left _ hB_le_sqtot
          _ ≤ Nat.totient r := Nat.sqrt_le (Nat.totient r)
      omega
    -- Introspectivity of q and p (hence all q^i * p^j) for every (X + a) (1 ≤ a ≤ L) and polyTuple.
    have hintro_lin_q : ∀ a, 1 ≤ a → a ≤ L →
        IsIntrospective p r q (mkRp p r (Polynomial.X + Polynomial.C (a : ZMod p))) := by
      intro a ha1 haL
      have hcongr_n := quotient_congr_reduce_prime hpdvd (hstep5 a ha1 haL)
      have hintro_n : IsIntrospective p r n (mkRp p r (Polynomial.X + Polynomial.C (a : ZMod p))) := by
        unfold IsIntrospective
        rw [hcongr_n, map_add, map_add, map_add, sigmaRp_X, sigmaRp_C, map_pow]
      rw [← hpq] at hintro_n
      exact isIntrospective_of_mul_prime hcop_pr hintro_n
    have hintro_poly : ∀ (e : Fin L → ℕ) (i j : ℕ),
        IsIntrospective p r (q ^ i * p ^ j) (mkRp p r (polyTuple p L e)) := by
      intro e i j
      have hbase_q : IsIntrospective p r q (mkRp p r (polyTuple p L e)) := by
        unfold polyTuple
        rw [map_prod]
        refine isIntrospective_prod_elem Finset.univ _ fun k _ => ?_
        rw [map_pow]
        exact isIntrospective_pow_elem (hintro_lin_q (k.val + 1) (by omega) (by omega)) (e k)
      have hbase_p : IsIntrospective p r p (mkRp p r (polyTuple p L e)) :=
        isIntrospective_prime _
      exact isIntrospective_mul_exp (isIntrospective_pow_exp hbase_q i)
        (isIntrospective_pow_exp hbase_p j)
    -- Step A (Injectivity on tuplesSumLe L (t - 1) into F via aeval α):
    let evalTuple : (Fin L → ℕ) → F := fun e => Polynomial.aeval α (polyTuple p L e)
    have heval_inj : Set.InjOn evalTuple (tuplesSumLe L (t - 1) : Set (Fin L → ℕ)) := by
      intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_coe, mem_tuplesSumLe] at he₁ he₂
      apply polyTuple_injective hL_lt_p
      -- Show D = polyTuple e₁ - polyTuple e₂ has at least t distinct roots in F, yet deg < t.
      set D : (ZMod p)[X] := polyTuple p L e₁ - polyTuple p L e₂
      by_contra hne
      have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
      have hDmap0 : D.map (AdjoinRoot.of h) ≠ 0 :=
        Polynomial.map_ne_zero hD0
      -- For every x ∈ H, α^(x.val.val) is a root of D.map (of h).
      let rootOfH : H → F := fun x => α ^ (x.1.1 : ZMod r).val
      have hrootOfH_inj : Function.Injective rootOfH := by
        intro x y hxy
        have hlt_x : (x.1.1 : ZMod r).val < r := ZMod.val_lt _
        have hlt_y : (y.1.1 : ZMod r).val < r := ZMod.val_lt _
        have hval_eq : (x.1.1 : ZMod r).val = (y.1.1 : ZMod r).val :=
          hprim.pow_inj hlt_x hlt_y hxy
        exact Subtype.ext (Units.ext ((ZMod.val_injective r) hval_eq))
      have hrootOfH_mem : ∀ x : H, rootOfH x ∈ (D.map (AdjoinRoot.of h)).roots.toFinset := by
        intro x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hDmap0, Polynomial.IsRoot.def,
          ← Polynomial.eval₂_eq_eval_map]
        change Polynomial.aeval (rootOfH x) D = 0
        obtain ⟨i, j, hij⟩ := mem_closure_pair_exists_nat_pow uq up x.2
        set m := q ^ i * p ^ j
        have hm_mod : m % r = (x.1.1 : ZMod r).val := by
          have hcast : ((m : ℕ) : ZMod r) = (x.1.1 : ZMod r) := by
            have := congrArg Units.val hij
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, uq, up,
              ZMod.coe_unitOfCoprime] at this
            simpa [m, Nat.cast_mul, Nat.cast_pow] using this
          rw [← hcast, ZMod.val_natCast]
        have hα_pow : rootOfH x = α ^ m := by
          simp only [rootOfH, ← hm_mod]
          conv_rhs => rw [← Nat.div_add_mod m r]
          rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
        rw [hα_pow]
        have h1 : Polynomial.aeval (α ^ m) (polyTuple p L e₁) = (evalTuple e₁) ^ m := by
          rw [← phiAdjoin_sigma hh_dvd m (polyTuple p L e₁), ← hintro_poly e₁ i j,
            map_pow, phiAdjoin_mk]
        have h2 : Polynomial.aeval (α ^ m) (polyTuple p L e₂) = (evalTuple e₂) ^ m := by
          rw [← phiAdjoin_sigma hh_dvd m (polyTuple p L e₂), ← hintro_poly e₂ i j,
            map_pow, phiAdjoin_mk]
        simp only [D, map_sub, h1, h2, heq, sub_self]
      have hcard_roots : t ≤ (D.map (AdjoinRoot.of h)).roots.toFinset.card := by
        have hsub : Finset.univ.image rootOfH ⊆ (D.map (AdjoinRoot.of h)).roots.toFinset := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
          exact hrootOfH_mem x
        calc t = (Finset.univ : Finset H).card := (Finset.card_univ).symm
          _ = (Finset.univ.image rootOfH).card :=
              (Finset.card_image_of_injective Finset.univ hrootOfH_inj).symm
          _ ≤ (D.map (AdjoinRoot.of h)).roots.toFinset.card := Finset.card_le_card hsub
      have hdeg_lt : (D.map (AdjoinRoot.of h)).natDegree < t := by
        have hdegD : D.natDegree ≤ t - 1 := by
          calc D.natDegree ≤ max (polyTuple p L e₁).natDegree (polyTuple p L e₂).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ t - 1 := max_le (by rw [natDegree_polyTuple]; exact he₁)
                (by rw [natDegree_polyTuple]; exact he₂)
        have hmap_le : (D.map (AdjoinRoot.of h)).natDegree ≤ D.natDegree :=
          Polynomial.natDegree_map_le
        omega
      have hroots_le_deg :
          (D.map (AdjoinRoot.of h)).roots.toFinset.card ≤ (D.map (AdjoinRoot.of h)).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      omega
    -- Step B (Lower bound on Img.card):
    let Img : Finset F := (tuplesSumLe L (t - 1)).image evalTuple
    have hImg_lower : n ^ s < Img.card := by
      have hcard_eq : Img.card = Nat.choose (t - 1 + L) L := by
        rw [Finset.card_image_of_injOn heval_inj, card_tuplesSumLe]
      have hn_lt_pow : n ^ s < 2 ^ (s * B) := by
        calc n ^ s < (2 ^ B) ^ s := Nat.pow_lt_pow_left (lt_two_pow_log2_succ n) (by omega)
          _ = 2 ^ (B * s) := (pow_mul 2 B s).symm
          _ = 2 ^ (s * B) := by rw [mul_comm]
      have hchoose_ge : 2 ^ (s * B) ≤ Nat.choose (t - 1 + L) L :=
        calc 2 ^ (s * B) ≤ Nat.choose (2 * (s * B)) (s * B) := two_pow_le_choose_two_mul (s * B)
          _ = Nat.choose (s * B + s * B) (s * B) := by rw [two_mul]
          _ ≤ Nat.choose (t - 1 + L) L := choose_add_mono hsB_le_t1 hsB_le_L
      rw [hcard_eq]
      exact lt_of_lt_of_le hn_lt_pow hchoose_ge
    -- Step C (Pigeonhole upper bound on Img.card ≤ n^s):
    let pairMap : Fin (s + 1) × Fin (s + 1) → H :=
      fun ij => ⟨uq ^ ij.1.val * up ^ ij.2.val,
        H.mul_mem (H.pow_mem (Subgroup.subset_closure (by simp)) _)
          (H.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
    have hcard_gt : Fintype.card H < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_succ_sqrt t
    obtain ⟨ij₁, ij₂, hne_ij, heq_pair⟩ := Fintype.exists_ne_map_eq_of_card_lt pairMap hcard_gt
    set m₁ := q ^ ij₁.1.val * p ^ ij₁.2.val
    set m₂ := q ^ ij₂.1.val * p ^ ij₂.2.val
    have hm_ne : m₁ ≠ m₂ := by
      intro hm_eq
      obtain ⟨h1, h2⟩ := hmul_inj ij₁.1.val ij₁.2.val ij₂.1.val ij₂.2.val hm_eq
      exact hne_ij (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have hm_mod : m₁ % r = m₂ % r := by
      have hval := congrArg (fun x : H => (x.1 : ZMod r)) heq_pair
      simp only [pairMap, Units.val_mul, Units.val_pow_eq_pow_val, uq, up,
        ZMod.coe_unitOfCoprime] at hval
      have hcast : ((m₁ : ℕ) : ZMod r) = ((m₂ : ℕ) : ZMod r) := by
        simpa [m₁, m₂, Nat.cast_mul, Nat.cast_pow] using hval
      exact (ZMod.natCast_eq_natCast_iff' m₁ m₂ r).mp hcast
    have hm₁_le : m₁ ≤ n ^ s := by
      calc m₁ = q ^ ij₁.1.val * p ^ ij₁.2.val := rfl
        _ ≤ q ^ s * p ^ s := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp ij₁.1.isLt))
            (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp ij₁.2.isLt))
        _ = (p * q) ^ s := by rw [mul_pow, mul_comm]
        _ = n ^ s := by rw [hpq]
    have hm₂_le : m₂ ≤ n ^ s := by
      calc m₂ = q ^ ij₂.1.val * p ^ ij₂.2.val := rfl
        _ ≤ q ^ s * p ^ s := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp ij₂.1.isLt))
            (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp ij₂.2.isLt))
        _ = (p * q) ^ s := by rw [mul_pow, mul_comm]
        _ = n ^ s := by rw [hpq]
    -- Every g ∈ Img satisfies g ^ m₁ = g ^ m₂.
    have hImg_pow : ∀ g ∈ Img, g ^ m₁ = g ^ m₂ := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨e, _, rfl⟩
      have h1 : (evalTuple e) ^ m₁ = phiAdjoin hh_dvd (sigmaRp p r m₁ (mkRp p r (polyTuple p L e))) := by
        rw [← hintro_poly e ij₁.1.val ij₁.2.val, map_pow, phiAdjoin_mk]
      have h2 : (evalTuple e) ^ m₂ = phiAdjoin hh_dvd (sigmaRp p r m₂ (mkRp p r (polyTuple p L e))) := by
        rw [← hintro_poly e ij₂.1.val ij₂.2.val, map_pow, phiAdjoin_mk]
      rw [h1, h2, sigmaRp_eq_of_mod_eq hm_mod]
    -- Hence every g ∈ Img is a root of the nonzero polynomial Y^m₁ - Y^m₂ ∈ F[Y].
    let Q : F[X] := Polynomial.X ^ m₁ - Polynomial.X ^ m₂
    have hQ_ne0 : Q ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f : F[X] => f.coeff m₁) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero,
        ↓reduceIte, hm_ne, sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hImg_sub : Img ⊆ Q.roots.toFinset := by
      intro g hg
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        hImg_pow g hg, sub_self]
    have hImg_upper : Img.card ≤ n ^ s := by
      calc Img.card ≤ Q.roots.toFinset.card := Finset.card_le_card hImg_sub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ max (Polynomial.X ^ m₁ : F[X]).natDegree (Polynomial.X ^ m₂ : F[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max m₁ m₂ := max_le_max (Polynomial.natDegree_X_pow_le m₁) (Polynomial.natDegree_X_pow_le m₂)
        _ ≤ n ^ s := max_le hm₁_le hm₂_le
    omega

/-- **Headline AKS (2004) Correctness Theorem**:
`aksCheck n = true` if and only if `n` is prime. -/
theorem aksCheck_iff_prime (n : ℕ) : aksCheck n = true ↔ Nat.Prime n :=
  ⟨aks_composite_fails, aks_prime_passes⟩

end AKSSoundness

end PrimeDirichletTM2.TM2.PrimalityTesting
