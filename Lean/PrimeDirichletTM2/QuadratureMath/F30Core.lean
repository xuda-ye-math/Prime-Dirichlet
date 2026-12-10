import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import PrimeDirichletTM2.Model.Encodings
import PrimeDirichletTM2.Model.TargetFunctions
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# Prime-Power Helpers and Lemma 8 (`lem:F30-monotone`)

Pure mathematical formalization of:
1. Prime-power exponent helpers (`primePowExp`, `vonMangoldtDivLogRat`, `rootOf`), exact
   Möbius divisor-sum identity, and the von Mangoldt double-sum decomposition.
2. **Lemma 8 (`lem:F30-monotone`)**: the 8-term prime-power filter `F_{30}(T; N, k)`, its exact
   divisor-sum expansion, monotonicity, prime jump identity, strict-jump characterization, and
   `L_M` integrality.
-/

namespace PrimeDirichletTM2.QuadratureMath

open scoped Classical ArithmeticFunction.Moebius
open Finset BigOperators PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory

/-! ## Section 1: Prime-Power Exponent, `vonMangoldtDivLogRat`, and Exact Roots -/

theorem minFac_prime_pow {p ν : ℕ} (hp : p.Prime) (hν : 0 < ν) :
    (p ^ ν).minFac = p := by
  have hne1 : p ^ ν ≠ 1 := by
    have h2 : 2 ≤ p ^ ν := le_trans hp.two_le (Nat.le_self_pow hν.ne' p)
    omega
  have hmin_pr : (p ^ ν).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ ν).minFac ∣ p := hmin_pr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ ν))
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
  · exact absurd h1 hmin_pr.ne_one
  · exact h2

theorem primePowExp_prime_pow {p ν : ℕ} (hp : p.Prime) (hν : 0 < ν) :
    primePowExp (p ^ ν) = ν := by
  have hpp : IsPrimePow (p ^ ν) := hp.isPrimePow.pow hν.ne'
  simp only [primePowExp, hpp, ite_true, minFac_prime_pow hp hν,
    hp.factorization_pow, Finsupp.single_eq_same]

theorem primePowExp_pos_of_isPrimePow {y : ℕ} (h : IsPrimePow y) : 0 < primePowExp y := by
  rw [isPrimePow_nat_iff] at h
  obtain ⟨p, ν, hp, hν, rfl⟩ := h
  rw [primePowExp_prime_pow hp hν]
  exact hν

theorem eq_minFac_pow_primePowExp {y : ℕ} (h : IsPrimePow y) :
    y = y.minFac ^ primePowExp y := by
  rw [isPrimePow_nat_iff] at h
  obtain ⟨p, ν, hp, hν, rfl⟩ := h
  rw [minFac_prime_pow hp hν, primePowExp_prime_pow hp hν]

theorem minFac_prime_of_isPrimePow {y : ℕ} (h : IsPrimePow y) : y.minFac.Prime := by
  rw [isPrimePow_nat_iff] at h
  obtain ⟨p, ν, hp, hν, rfl⟩ := h
  rw [minFac_prime_pow hp hν]
  exact hp

theorem primePowExp_eq_one_iff {y : ℕ} (h : IsPrimePow y) : primePowExp y = 1 ↔ y.Prime := by
  constructor
  · intro h1
    have heq := eq_minFac_pow_primePowExp h
    rw [h1, pow_one] at heq
    rw [heq]
    exact minFac_prime_of_isPrimePow h
  · intro hp
    simpa [pow_one] using primePowExp_prime_pow hp (by omega : 0 < 1)

theorem primePowExp_lt_of_lt_two_pow {y M : ℕ} (h : IsPrimePow y) (hlt : y < 2 ^ M) :
    primePowExp y < M := by
  have hmin : 2 ≤ y.minFac := (minFac_prime_of_isPrimePow h).two_le
  have hpow : 2 ^ primePowExp y < 2 ^ M := by
    calc 2 ^ primePowExp y ≤ y.minFac ^ primePowExp y := Nat.pow_le_pow_left hmin _
      _ = y := (eq_minFac_pow_primePowExp h).symm
      _ < 2 ^ M := hlt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow

theorem primePowExp_le_of_le_two_pow {y M : ℕ} (h : IsPrimePow y) (hle : y ≤ 2 ^ M) :
    primePowExp y ≤ M := by
  have hmin : 2 ≤ y.minFac := (minFac_prime_of_isPrimePow h).two_le
  have hpow : 2 ^ primePowExp y ≤ 2 ^ M := by
    calc 2 ^ primePowExp y ≤ y.minFac ^ primePowExp y := Nat.pow_le_pow_left hmin _
      _ = y := (eq_minFac_pow_primePowExp h).symm
      _ ≤ 2 ^ M := hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

theorem vonMangoldtDivLogRat_prime_pow {p ν : ℕ} (hp : p.Prime) (hν : 0 < ν) :
    vonMangoldtDivLogRat (p ^ ν) = (1 : ℚ) / (ν : ℚ) := by
  have hpp : IsPrimePow (p ^ ν) := hp.isPrimePow.pow hν.ne'
  simp only [vonMangoldtDivLogRat, hpp, ite_true, primePowExp_prime_pow hp hν]

theorem vonMangoldtDivLogRat_nonneg (y : ℕ) : 0 ≤ vonMangoldtDivLogRat y := by
  unfold vonMangoldtDivLogRat
  split_ifs
  · positivity
  · exact le_rfl

theorem vonMangoldtDivLogRat_le_one (y : ℕ) : vonMangoldtDivLogRat y ≤ 1 := by
  unfold vonMangoldtDivLogRat
  split_ifs with h
  · have hpos : (1 : ℚ) ≤ (primePowExp y : ℚ) := by
      exact_mod_cast primePowExp_pos_of_isPrimePow h
    exact div_le_one_of_le₀ hpos (by linarith)
  · norm_num

theorem vonMangoldtDivLogRat_eq_real {y : ℕ} (hy : 2 ≤ y) :
    (vonMangoldtDivLogRat y : ℝ) = ArithmeticFunction.vonMangoldt y / Real.log (y : ℝ) := by
  unfold vonMangoldtDivLogRat
  by_cases h : IsPrimePow y
  · simp only [h, ite_true]
    obtain ⟨p, ν, hp, hν, rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [primePowExp_prime_pow hp hν]
    have hvm : ArithmeticFunction.vonMangoldt (p ^ ν) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hν.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
    rw [hvm, Nat.cast_pow, Real.log_pow]
    push_cast
    field_simp [hν_ne, ne_of_gt hlogp_pos]
  · simp only [h, ite_false, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_div]
    norm_num

theorem primePow_eq_pow_iff {p ν j y : ℕ} (hp : p.Prime) (_hν : 1 ≤ ν) (hj : 1 ≤ j) (hy : 2 ≤ y) :
    p ^ ν = y ^ j ↔ j ∣ ν ∧ y = p ^ (ν / j) := by
  constructor
  · intro heq
    have hydvd : y ∣ p ^ ν := by
      rw [heq]
      exact dvd_pow_self y (by omega)
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hydvd
    have heq' : p ^ ν = p ^ (k * j) := by rwa [← pow_mul] at heq
    have hνkj : ν = k * j := Nat.pow_right_injective hp.two_le heq'
    refine ⟨⟨k, by rw [hνkj, mul_comm]⟩, ?_⟩
    rw [hνkj, Nat.mul_div_cancel k (by omega)]
  · rintro ⟨hdvd, rfl⟩
    rw [← pow_mul, Nat.div_mul_cancel hdvd]

theorem rootOf_eq {z : ℤ} {j y : ℕ} (hj : 1 ≤ j) (hy : 2 ≤ y) (hz : z = ((y ^ j : ℕ) : ℤ)) :
    rootOf z j = y := by
  have hex : ∃ y' : ℕ, 2 ≤ y' ∧ z = ((y' ^ j : ℕ) : ℤ) := ⟨y, hy, hz⟩
  simp only [rootOf, hex, dite_true]
  have hch := Classical.choose_spec hex
  have hpow : (Classical.choose hex) ^ j = y ^ j := by
    exact_mod_cast (hch.2.symm.trans hz)
  exact Nat.pow_left_injective (by omega : j ≠ 0) hpow

theorem sum_moebius_divisors_rat (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    have h2 := congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h2
    rw [← h2, Nat.sum_divisorsAntidiagonal
      (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
    simp [Nat.ne_of_gt hq_pos]
  exact_mod_cast hZ

/-- Helper: product of rational numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_nonneg_le_one {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (mem_cons_self a s)
    have ha1 : f a ≤ 1 := h1 a (mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (mem_cons_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (mem_cons_of_mem hi)) (fun i hi => h1 i (mem_cons_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

/-! ## Section 2: Lemma 8 (`lem:F30-monotone`) — The `F_{30}` Prime-Power Filter -/

/-- Weighted progression sum `Π_j(T; N, k)` (Paper Eq. (6.1)):
sum of `Λ(n) / log n` over `2 ≤ n` with `n^j ≤ T` and `n^j ≡ k [MOD N]`. -/
noncomputable def Pi_j_rat (j T N k : ℕ) : ℚ :=
  ∑ n ∈ (Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N]),
    vonMangoldtDivLogRat n

/-- The 8-term prime-power filter `F_{30}(T; N, k) := ∑_{d ∣ 30} (μ(d) / d) * Π_d(T; N, k)`. -/
noncomputable def F30_rat (T N k : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors 30, ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * Pi_j_rat d T N k

/-- Net coefficient `c_ν = (1 / ν) * 1_{gcd(ν, 30) = 1}` of `p^ν` in `F_{30}`. -/
def F30_coeff (ν : ℕ) : ℚ :=
  if Nat.Coprime ν 30 then (1 : ℚ) / (ν : ℚ) else 0

theorem F30_coeff_nonneg (ν : ℕ) : 0 ≤ F30_coeff ν := by
  unfold F30_coeff
  split_ifs
  · positivity
  · exact le_rfl

theorem F30_coeff_one : F30_coeff 1 = 1 := by
  simp [F30_coeff]

theorem F30_coeff_small {ν : ℕ} (h1 : 2 ≤ ν) (h2 : ν ≤ 6) : F30_coeff ν = 0 := by
  unfold F30_coeff
  have hnc : ¬ Nat.Coprime ν 30 := by
    interval_cases ν <;> decide
  simp [hnc]

theorem F30_rat_explicit (T N k : ℕ) :
    F30_rat T N k =
      Pi_j_rat 1 T N k - (1 / 2 : ℚ) * Pi_j_rat 2 T N k - (1 / 3 : ℚ) * Pi_j_rat 3 T N k -
      (1 / 5 : ℚ) * Pi_j_rat 5 T N k + (1 / 6 : ℚ) * Pi_j_rat 6 T N k +
      (1 / 10 : ℚ) * Pi_j_rat 10 T N k + (1 / 15 : ℚ) * Pi_j_rat 15 T N k -
      (1 / 30 : ℚ) * Pi_j_rat 30 T N k := by
  have hdiv : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  have hm1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have hm2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm5 : ArithmeticFunction.moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm6 : ArithmeticFunction.moebius 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hm2, hm3]
    norm_num
  have hm10 : ArithmeticFunction.moebius 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hm2, hm5]
    norm_num
  have hm15 : ArithmeticFunction.moebius 15 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hm3, hm5]
    norm_num
  have hm30 : ArithmeticFunction.moebius 30 = -1 := by
    rw [show (30 : ℕ) = 6 * 5 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hm6, hm5]
    norm_num
  unfold F30_rat
  rw [hdiv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hm1, hm2, hm3, hm5, hm6, hm10, hm15, hm30]
  norm_num
  ring

/-- Rewriting `Pi_j_rat j T N k` as a sum indexed by prime powers `m = n^j ≤ T`. -/
theorem Pi_j_rat_eq_sum_primePow {j : ℕ} (hj : 1 ≤ j) (T N k : ℕ) :
    Pi_j_rat j T N k =
      ∑ m ∈ (Finset.Icc 2 T).filter (fun m => m ≡ k [MOD N] ∧ IsPrimePow m),
        if j ∣ primePowExp m then (j : ℚ) / (primePowExp m : ℚ) else 0 := by
  unfold Pi_j_rat
  have hfilt :
      ∑ n ∈ (Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N]),
        vonMangoldtDivLogRat n =
      ∑ n ∈ (Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N] ∧ IsPrimePow n),
        vonMangoldtDivLogRat n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
    · intro n hn hnot
      simp only [mem_filter] at hn hnot
      have hnp : ¬ IsPrimePow n := fun hp => hnot ⟨hn.1, hn.2.1, hn.2.2, hp⟩
      simp [vonMangoldtDivLogRat, hnp]
  rw [hfilt, ← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n ^ j) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn2, _⟩, hpow_le, hmod, hpp⟩
    have h2le : 2 ≤ n ^ j := le_trans hn2 (Nat.le_self_pow (by omega) n)
    refine ⟨⟨⟨h2le, hpow_le⟩, hmod, hpp.pow (by omega)⟩, ?_⟩
    obtain ⟨p, ν, hp, hν, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [← pow_mul, primePowExp_prime_pow hp (Nat.mul_pos hν (by omega))]
    exact dvd_mul_left j ν
  · intro n₁ _ n₂ _ heq
    exact Nat.pow_left_injective (by omega : j ≠ 0) heq
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm
    rcases hm with ⟨⟨⟨_, hmT⟩, hmod, hpp⟩, hdvd⟩
    obtain ⟨p, ν, hp, hν, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [primePowExp_prime_pow hp hν] at hdvd
    have hq_pos : 0 < ν / j := Nat.div_pos (Nat.le_of_dvd hν hdvd) (by omega)
    let n := p ^ (ν / j)
    have hnj : n ^ j = p ^ ν := by
      dsimp only [n]
      rw [← pow_mul, Nat.div_mul_cancel hdvd]
    have hn2 : 2 ≤ n := le_trans hp.two_le (Nat.le_self_pow hq_pos.ne' p)
    have hnT : n ≤ T := le_trans (Nat.le_self_pow (by omega) n) (hnj ▸ hmT)
    refine ⟨n, ?_, hnj⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨hn2, hnT⟩, hnj ▸ hmT, hnj ▸ hmod, hp.isPrimePow.pow hq_pos.ne'⟩
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨p, ν, hp, hν, rfl⟩ := (isPrimePow_nat_iff _).mp hn.2.2.2
    rw [vonMangoldtDivLogRat_prime_pow hp hν, ← pow_mul,
      primePowExp_prime_pow hp (Nat.mul_pos hν (by omega))]
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hj_ne]

/-- **Lemma 8 (`lem:F30-monotone`), core identity**: exact prime-power expansion of `F_{30}(T; N, k)`. -/
theorem F30_rat_eq_sum_primePow (T N k : ℕ) :
    F30_rat T N k =
      ∑ m ∈ (Finset.Icc 2 T).filter (fun m => m ≡ k [MOD N] ∧ IsPrimePow m),
        F30_coeff (primePowExp m) := by
  unfold F30_rat
  have hrewrite :
      ∑ d ∈ Nat.divisors 30,
        ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * Pi_j_rat d T N k =
      ∑ d ∈ Nat.divisors 30,
        ∑ m ∈ (Finset.Icc 2 T).filter (fun m => m ≡ k [MOD N] ∧ IsPrimePow m),
          if d ∣ primePowExp m then (ArithmeticFunction.moebius d : ℚ) / (primePowExp m : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Pi_j_rat_eq_sum_primePow hd_pos T N k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · field_simp [hd_ne]
    · simp
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpp : IsPrimePow m := (mem_filter.mp hm).2.2
  set ν := primePowExp m
  have hν_pos : 1 ≤ ν := primePowExp_pos_of_isPrimePow hpp
  have hdiv_eq : (Nat.divisors 30).filter (fun d => d ∣ ν) = (Nat.gcd ν 30).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hd30, _⟩, hdν⟩
      exact ⟨⟨hdν, hd30⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left 30 hν_pos)⟩
    · rintro ⟨⟨hdν, hd30⟩, _⟩
      exact ⟨⟨hd30, by decide⟩, hdν⟩
  rw [← Finset.sum_filter, hdiv_eq, ← Finset.sum_div,
    sum_moebius_divisors_rat (Nat.gcd ν 30) (Nat.gcd_pos_of_pos_left 30 hν_pos)]
  unfold F30_coeff
  by_cases hcop : Nat.Coprime ν 30
  · simp [hcop]
  · simp [hcop]

/-- **Lemma 8**: `F_{30}(T; N, k)` is non-decreasing in `T`. -/
theorem F30_rat_mono (N k : ℕ) : Monotone (fun T => F30_rat T N k) := by
  intro T₁ T₂ hT
  dsimp only
  rw [F30_rat_eq_sum_primePow, F30_rat_eq_sum_primePow]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => F30_coeff_nonneg _)
  intro m hm
  simp only [mem_filter, mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, le_trans hm.1.2 hT⟩, hm.2⟩

/-- Exact single-step increment `F_{30}(T; N, k) - F_{30}(T - 1; N, k)` for `T ≥ 2`. -/
theorem F30_rat_step {T N k : ℕ} (hT : 2 ≤ T) :
    F30_rat T N k - F30_rat (T - 1) N k =
      if T ≡ k [MOD N] ∧ IsPrimePow T then F30_coeff (primePowExp T) else 0 := by
  rw [F30_rat_eq_sum_primePow, F30_rat_eq_sum_primePow]
  have hIcc : Finset.Icc 2 T = insert T (Finset.Icc 2 (T - 1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : T ∉ Finset.Icc 2 (T - 1) := by
    simp only [mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (fun hc => hnotmem (mem_filter.mp hc).1)]
    ring
  · ring

/-- **Lemma 8**: `F_{30}` jumps by exactly `1` at every prime `T ≡ k [MOD N]`. -/
theorem F30_rat_jump_prime {T N k : ℕ} (hp : T.Prime) (hmod : T ≡ k [MOD N]) :
    F30_rat T N k - F30_rat (T - 1) N k = 1 := by
  rw [F30_rat_step hp.two_le]
  simp only [hmod, hp.isPrimePow, and_self, ite_true,
    (primePowExp_eq_one_iff hp.isPrimePow).mpr hp, F30_coeff_one]

/-- **Lemma 8**: any strict jump of `F_{30}` at `m ≥ 2` occurs at `m ≡ k [MOD N]` where `m` is
either prime or a prime power `p^ν` with `ν ≥ 7` and `gcd(ν, 30) = 1`. -/
theorem F30_rat_strict_jump {m N k : ℕ} (hm : 2 ≤ m)
    (hgt : F30_rat (m - 1) N k < F30_rat m N k) :
    m ≡ k [MOD N] ∧ (m.Prime ∨ ∃ p ν, p.Prime ∧ 7 ≤ ν ∧ Nat.Coprime ν 30 ∧ m = p ^ ν) := by
  have hdiff_pos : 0 < F30_rat m N k - F30_rat (m - 1) N k := sub_pos.mpr hgt
  rw [F30_rat_step hm] at hdiff_pos
  split_ifs at hdiff_pos with h
  · rcases h with ⟨hmod, hpp⟩
    refine ⟨hmod, ?_⟩
    obtain ⟨p, ν, hp, hν, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [primePowExp_prime_pow hp hν] at hdiff_pos
    have hcop : Nat.Coprime ν 30 := by
      by_contra hnc
      simp [F30_coeff, hnc] at hdiff_pos
    by_cases hν1 : ν = 1
    · left
      simpa [hν1] using hp
    · right
      have h7 : 7 ≤ ν := by
        by_contra hlt7
        have h0 := F30_coeff_small (by omega : 2 ≤ ν) (by omega : ν ≤ 6)
        linarith
      exact ⟨p, ν, hp, h7, hcop, rfl⟩
  · linarith

/-- Exact `L_M` integrality for `Pi_j_rat j T N k` when `T < 2^M'`. -/
theorem L_M_mul_Pi_j_rat_isInt {j T N k M' : ℕ} (_hj : 1 ≤ j) (hT : T < 2 ^ M') :
    ∃ z : ℤ, (L_M M' : ℚ) * Pi_j_rat j T N k = z := by
  rw [Pi_j_rat, Finset.mul_sum]
  suffices h : ∀ n ∈ (Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N]),
      ∃ z : ℤ, (L_M M' : ℚ) * vonMangoldtDivLogRat n = z by
    choose f hf using h
    refine ⟨∑ n ∈ ((Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N])).attach,
      f n.1 n.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun n _ => hf n.1 n.2
  intro n hn
  have hnT : n ≤ T := (mem_Icc.mp (mem_filter.mp hn).1).2
  unfold vonMangoldtDivLogRat
  split_ifs with hpp
  · have hν_pos : 1 ≤ primePowExp n := primePowExp_pos_of_isPrimePow hpp
    have hν_lt : primePowExp n < M' := primePowExp_lt_of_lt_two_pow hpp (lt_of_le_of_lt hnT hT)
    have hdvd : primePowExp n ∣ L_M M' := dvd_L_M hν_pos (le_of_lt hν_lt)
    refine ⟨((L_M M' / primePowExp n : ℕ) : ℤ), ?_⟩
    have hne : (primePowExp n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((L_M M' / primePowExp n : ℕ) : ℚ) * (primePowExp n : ℚ) = (L_M M' : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_natCast, mul_one_div, div_eq_iff hne]
    exact hmul.symm
  · exact ⟨0, by simp⟩

/-- Exact `L_M` integrality for `F_{30}(T; N, k)` when `T < 2^M'`. -/
theorem L_M_mul_F30_rat_isInt {T N k M' : ℕ} (hT : T < 2 ^ M') :
    ∃ z : ℤ, (L_M M' : ℚ) * F30_rat T N k = z := by
  rw [F30_rat_eq_sum_primePow, Finset.mul_sum]
  suffices h : ∀ m ∈ (Finset.Icc 2 T).filter (fun m => m ≡ k [MOD N] ∧ IsPrimePow m),
      ∃ z : ℤ, (L_M M' : ℚ) * F30_coeff (primePowExp m) = z by
    choose f hf using h
    refine ⟨∑ m ∈ ((Finset.Icc 2 T).filter (fun m => m ≡ k [MOD N] ∧ IsPrimePow m)).attach,
      f m.1 m.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun m _ => hf m.1 m.2
  intro m hm
  have hmT : m ≤ T := (mem_Icc.mp (mem_filter.mp hm).1).2
  have hpp : IsPrimePow m := (mem_filter.mp hm).2.2
  unfold F30_coeff
  split_ifs with hcop
  · have hν_pos : 1 ≤ primePowExp m := primePowExp_pos_of_isPrimePow hpp
    have hν_lt : primePowExp m < M' := primePowExp_lt_of_lt_two_pow hpp (lt_of_le_of_lt hmT hT)
    have hdvd : primePowExp m ∣ L_M M' := dvd_L_M hν_pos (le_of_lt hν_lt)
    refine ⟨((L_M M' / primePowExp m : ℕ) : ℤ), ?_⟩
    have hne : (primePowExp m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((L_M M' / primePowExp m : ℕ) : ℚ) * (primePowExp m : ℚ) = (L_M M' : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_natCast, mul_one_div, div_eq_iff hne]
    exact hmul.symm
  · exact ⟨0, by simp⟩

theorem thirty_dvd_L_M {M' : ℕ} (hM : 5 ≤ M') : 30 ∣ L_M M' := by
  have h2 : 2 ∣ L_M M' := dvd_L_M (by omega) (by omega)
  have h3 : 3 ∣ L_M M' := dvd_L_M (by omega) (by omega)
  have h5 : 5 ∣ L_M M' := dvd_L_M (by omega) (by omega)
  have h6 : 6 ∣ L_M M' := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h6 h5

/-- Von Mangoldt double-sum decomposition of `vonMangoldtDivLogRat y` (used in Lemma 9). -/
theorem vonMangoldtDivLogRat_eq_one_add_sum {y : ℕ} (hy : 2 ≤ y) :
    (vonMangoldtDivLogRat y : ℝ) =
      1 + ∑ p ∈ ((Finset.Icc 2 y) ×ˢ (Finset.Icc 2 y)).filter (fun p => p.1 * p.2 = y),
        (ArithmeticFunction.moebius p.1 : ℝ) * (Real.log (p.2 : ℝ) / Real.log (y : ℝ)) := by
  rw [vonMangoldtDivLogRat_eq_real hy]
  have hy_pos : 0 < y := by omega
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog_ne : Real.log (y : ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hvm : ArithmeticFunction.vonMangoldt y =
      ∑ d ∈ y.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((y / d : ℕ) : ℝ) := by
    have h2 : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d = Real.log (n : ℝ) := by
      intro n _
      exact ArithmeticFunction.vonMangoldt_sum
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h2) y hy_pos
    rw [← hinv, Nat.sum_divisorsAntidiagonal (f := fun d m => (μ d : ℝ) * Real.log (m : ℝ))]
  rw [hvm, Finset.sum_div]
  have h1mem : (1 : ℕ) ∈ y.divisors := Nat.one_mem_divisors.mpr hy_pos.ne'
  rw [← Finset.add_sum_erase _ _ h1mem]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one,
    div_self hlog_ne]
  congr 1
  have hdrop : ∑ d ∈ y.divisors.erase 1,
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((y / d : ℕ) : ℝ) / Real.log (y : ℝ) =
      ∑ d ∈ (y.divisors.erase 1).erase y,
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((y / d : ℕ) : ℝ) / Real.log (y : ℝ) := by
    have hymem : y ∈ y.divisors.erase 1 := by
      simp [Nat.mem_divisors, hy_pos.ne', show y ≠ 1 by omega]
    rw [← Finset.add_sum_erase _ _ hymem, Nat.div_self hy_pos]
    simp
  rw [hdrop]
  refine Finset.sum_bij (fun d _ => (d, y / d)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_product, mem_Icc] at hd ⊢
    rcases hd with ⟨hdy, hd1, hd_dvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hy_pos
    have hd_le : d ≤ y := Nat.le_of_dvd hy_pos hd_dvd
    have hq_le : y / d ≤ y := Nat.div_le_self y d
    have hq_ge2 : 2 ≤ y / d := by
      by_contra hlt
      have hq1 : y / d = 1 := by
        have := Nat.div_pos hd_le hd_pos
        omega
      have : d = y := by
        have := Nat.mul_div_cancel' hd_dvd
        rw [hq1, mul_one] at this
        exact this
      exact hdy this
    exact ⟨⟨⟨by omega, hd_le⟩, ⟨hq_ge2, hq_le⟩⟩, Nat.mul_div_cancel' hd_dvd⟩
  · intro d₁ _ d₂ _ heq
    exact congrArg Prod.fst heq
  · rintro ⟨d, m⟩ hdm
    simp only [mem_filter, mem_product, mem_Icc, mem_erase, Nat.mem_divisors] at hdm ⊢
    rcases hdm with ⟨⟨⟨hd2, _⟩, ⟨hm2, _⟩⟩, hmul⟩
    have hdy : d ≠ y := by nlinarith
    have hq : y / d = m := by rw [← hmul, Nat.mul_div_cancel_left m (by omega)]
    exact ⟨d, ⟨hdy, by omega, ⟨m, by omega⟩, hy_pos.ne'⟩, Prod.ext rfl hq⟩
  · intro d _
    ring

/-- Single-coordinate Möbius sum on an integer `z ≤ 2^M`: equals `1` iff `z` is a positive prime,
and `0` otherwise. Used by both Lemma 12 (`piAffine`) and Corollary 6 (`goldbachPrefix`). -/
theorem coord_mobius_sum {z : ℤ} {M : ℕ} (hz_le : z ≤ (2 ^ M : ℤ)) :
    ∑ k ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius k : ℚ) / (k : ℚ)) *
        (if ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ k : ℕ) : ℤ) then
          vonMangoldtDivLogRat (rootOf z k) else 0) =
      if 0 < z ∧ z.toNat.Prime then 1 else 0 := by
  by_cases hpos : 0 < z ∧ IsPrimePow z.toNat
  · rcases hpos with ⟨hz_pos, hpp⟩
    obtain ⟨p, ν, hp, hν, hznat⟩ := (isPrimePow_nat_iff _).mp hpp
    have hz_eq : z = ((p ^ ν : ℕ) : ℤ) := by
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
      rw [← this, ← hznat]
    have hν_le : ν ≤ M := by
      have hle_nat : p ^ ν ≤ 2 ^ M := by exact_mod_cast (hz_eq ▸ hz_le)
      have h2le : 2 ^ ν ≤ 2 ^ M := le_trans (Nat.pow_le_pow_left hp.two_le ν) hle_nat
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius k : ℚ) / (k : ℚ)) *
          (if ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ k : ℕ) : ℤ) then
            vonMangoldtDivLogRat (rootOf z k) else 0) =
        if k ∣ ν then (ArithmeticFunction.moebius k : ℚ) / (ν : ℚ) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hiff : (∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ k : ℕ) : ℤ)) ↔ k ∣ ν := by
        constructor
        · rintro ⟨y, hy2, hyz⟩
          have hnat : p ^ ν = y ^ k := by exact_mod_cast (hz_eq.symm.trans hyz)
          exact ((primePow_eq_pow_iff hp hν hk1 hy2).mp hnat).1
        · intro hdvd
          have hq_pos : 0 < ν / k := Nat.div_pos (Nat.le_of_dvd hν hdvd) (by omega)
          refine ⟨p ^ (ν / k), le_trans hp.two_le (Nat.le_self_pow hq_pos.ne' p), ?_⟩
          rw [hz_eq, ← pow_mul, Nat.div_mul_cancel hdvd]
      by_cases hdvd : k ∣ ν
      · simp only [hiff.mpr hdvd, hdvd, ite_true]
        have hq_pos : 0 < ν / k := Nat.div_pos (Nat.le_of_dvd hν hdvd) (by omega)
        have hroot : rootOf z k = p ^ (ν / k) := by
          apply rootOf_eq hk1 (le_trans hp.two_le (Nat.le_self_pow hq_pos.ne' p))
          rw [hz_eq, ← pow_mul, Nat.div_mul_cancel hdvd]
        rw [hroot, vonMangoldtDivLogRat_prime_pow hp hq_pos]
        have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_ne : ((ν / k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have hmul : ((ν / k : ℕ) : ℚ) * (k : ℚ) = (ν : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [← hmul]
        field_simp [hk_ne, hq_ne]
      · simp only [show ¬ (∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ k : ℕ) : ℤ)) from fun h => hdvd (hiff.mp h),
          hdvd, ite_false, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt_eq : (Finset.Icc 1 M).filter (fun k => k ∣ ν) = ν.divisors := by
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hν, le_trans (Nat.le_of_dvd hν hdvd) hν_le⟩, hdvd⟩
    rw [hfilt_eq, ← Finset.sum_div, sum_moebius_divisors_rat ν hν]
    by_cases hν1 : ν = 1
    · have hpr : z.toNat.Prime := by rw [← hznat, hν1, pow_one]; exact hp
      simp [hν1, hz_pos, hpr]
    · have hnpr : ¬ z.toNat.Prime := by
        intro hpr
        have h1 := (primePowExp_eq_one_iff hpp).mpr hpr
        rw [← hznat, primePowExp_prime_pow hp hν] at h1
        exact hν1 h1
      simp [hν1, hnpr]
  · have hnpr : ¬ (0 < z ∧ z.toNat.Prime) := fun h => hpos ⟨h.1, h.2.isPrimePow⟩
    simp only [hnpr, ite_false]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    split_ifs with hex
    · obtain ⟨y, hy2, hyz⟩ := hex
      rw [rootOf_eq hk1 hy2 hyz]
      have hnp : ¬ IsPrimePow y := by
        intro hpy
        have hz_pos : 0 < z := by
          rw [hyz]
          exact_mod_cast pow_pos (by omega : 0 < y) k
        have hzn : z.toNat = y ^ k := by rw [hyz, Int.toNat_natCast]
        exact hpos ⟨hz_pos, hzn ▸ hpy.pow (by omega)⟩
      simp [vonMangoldtDivLogRat, hnp]
    · simp

end PrimeDirichletTM2.QuadratureMath
