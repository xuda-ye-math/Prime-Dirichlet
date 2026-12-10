import PrimeDirichletTM2.QuadratureMath.F30Core
import PrimeDirichletTM2.QuadratureMath.Remark1AndCorollaries

/-!
# Prime-Power Filter `F_{30}`, Coordinatewise Möbius Inversion, and Summatory Identities

Re-exports `PrimeDirichletTM2.QuadratureMath.F30Core` (Lemma 8 `F_{30}`) and
`PrimeDirichletTM2.QuadratureMath.Remark1AndCorollaries` (Remark 1 and Corollaries 4–6),
and formalizes **Lemma 12 (`lem:mobius-inv`)**:
- Full coordinatewise Möbius inversion `piAffine_eq_mobius_sum`;
- Common-denominator `L_M^r` integrality `L_M_pow_mul_PiAffine_rat_isInt`;
- Signed numerator `L_M^(2r)` integrality `mobiusAffineNum_isInt` and partial-numerator bound
  `abs_partial_sum_mobiusAffineNum_le` (`≤ 2^((5r + 1) M)`, Paper Theorem 3 proof).
-/

namespace PrimeDirichletTM2.QuadratureMath

open scoped Classical ArithmeticFunction.Moebius
open Finset BigOperators PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory

/-- **Lemma 12 (`lem:mobius-inv`)**: Full coordinatewise Möbius inversion for `piAffine`. -/
theorem piAffine_eq_mobius_sum {r : ℕ} (x : AffineSpec r) :
    (piAffine x : ℚ) =
      ∑ j : Fin r → Fin x.M,
        (∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) *
          PiAffine_rat x (fun i => (j i).val + 1) := by
  have hPi : ∀ j : Fin r → Fin x.M,
      (∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) *
        PiAffine_rat x (fun i => (j i).val + 1) =
      ∑ n ∈ Finset.Icc 1 x.N,
        ∏ i : Fin r,
          ((ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) *
            (if ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ ((j i).val + 1) : ℕ) : ℤ) then
              vonMangoldtDivLogRat (rootOf (x.eval i n) ((j i).val + 1)) else 0) := by
    intro j
    unfold PiAffine_rat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hall : ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ ((j i).val + 1) : ℕ) : ℤ)
    · rw [Finset.prod_mul_distrib]
      have hite : (if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ ((j i).val + 1) : ℕ) : ℤ) then
          ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) ((j i).val + 1)) else 0) =
          ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) ((j i).val + 1)) := by
        split_ifs
        rfl
      rw [hite]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by simp only [hall i, ite_true]
    · have hite : (if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ ((j i).val + 1) : ℕ) : ℤ) then
          ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) ((j i).val + 1)) else 0) = 0 := by
        simp only [hall, ite_false]
      rw [hite, mul_zero]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
      have hnot : ¬ (∃ y : ℕ, 2 ≤ y ∧ x.eval i₀ n = ((y ^ ((j i₀).val + 1) : ℕ) : ℤ)) :=
        fun ⟨y, hy2, hyz⟩ => hi₀ y hy2 hyz
      simp only [hnot, ite_false, mul_zero]
  simp_rw [hPi]
  rw [Finset.sum_comm]
  unfold piAffine
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ x.N := (mem_Icc.mp hn).2
  let g : Fin r → Fin x.M → ℚ := fun i k =>
    ((ArithmeticFunction.moebius (k.val + 1) : ℚ) / ((k.val + 1 : ℕ) : ℚ)) *
      (if ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ (k.val + 1) : ℕ) : ℤ) then
        vonMangoldtDivLogRat (rootOf (x.eval i n) (k.val + 1)) else 0)
  have hprod_sum : (∑ j : Fin r → Fin x.M, ∏ i : Fin r, g i (j i)) =
      ∏ i : Fin r, ∑ k : Fin x.M, g i k := (Fintype.prod_sum g).symm
  change _ = ∑ j : Fin r → Fin x.M, ∏ i : Fin r, g i (j i)
  rw [hprod_sum]
  have heach : ∀ i : Fin r,
      (∑ k : Fin x.M, g i k) = if 0 < x.eval i n ∧ (x.eval i n).toNat.Prime then 1 else 0 := by
    intro i
    have hsum_eq : (∑ k : Fin x.M, g i k) =
        ∑ k ∈ Finset.Icc 1 x.M,
          ((ArithmeticFunction.moebius k : ℚ) / (k : ℚ)) *
            (if ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ k : ℕ) : ℤ) then
              vonMangoldtDivLogRat (rootOf (x.eval i n) k) else 0) := by
      refine Finset.sum_bij (fun (k : Fin x.M) _ => k.val + 1) ?_ ?_ ?_ ?_
      · intro k _; simp only [mem_Icc]; omega
      · intro k₁ _ k₂ _ h; ext; omega
      · intro k hk
        simp only [mem_Icc] at hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hsum_eq]
    apply coord_mobius_sum
    have hbi := x.hbound i
    have hai : (x.a i : ℤ) * (n : ℤ) ≤ (x.a i * x.N : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (x.a i) hn_le
    unfold AffineSpec.eval
    linarith [le_abs_self (x.b i)]
  simp_rw [heach]
  by_cases hall : ∀ i : Fin r, 0 < x.eval i n ∧ (x.eval i n).toNat.Prime
  · simp [hall]
  · simp only [hall, ite_false, Nat.cast_zero]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
    have hnot : ¬ (0 < x.eval i₀ n ∧ (x.eval i₀ n).toNat.Prime) := fun h => hi₀ h.1 h.2
    simp [hnot]

/-- Common-denominator `L_M^r` integrality for `PiAffine_rat x j` (Lemma 11 / Theorem 3). -/
theorem L_M_pow_mul_PiAffine_rat_isInt {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ)
    (hj : ∀ i, 1 ≤ j i) :
    ∃ z : ℤ, ((L_M x.M : ℚ) ^ r) * PiAffine_rat x j = z := by
  unfold PiAffine_rat
  rw [Finset.mul_sum]
  suffices h : ∀ n ∈ Finset.Icc 1 x.N,
      ∃ z : ℤ, ((L_M x.M : ℚ) ^ r) *
        (if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ (j i) : ℕ) : ℤ) then
          ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) else 0) = z by
    choose f hf using h
    refine ⟨∑ n ∈ (Finset.Icc 1 x.N).attach, f n.1 n.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun n _ => hf n.1 n.2
  intro n hn
  have hn_le : n ≤ x.N := (mem_Icc.mp hn).2
  split_ifs with hall
  · rw [show ((L_M x.M : ℚ) ^ r) = ∏ _i : Fin r, (L_M x.M : ℚ) by simp, ← Finset.prod_mul_distrib]
    suffices hc : ∀ i : Fin r,
        ∃ z : ℤ, (L_M x.M : ℚ) * vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) = z by
      choose g hg using hc
      refine ⟨∏ i : Fin r, g i, ?_⟩
      rw [Int.cast_prod]
      exact Finset.prod_congr rfl fun i _ => hg i
    intro i
    obtain ⟨y, hy2, hyz⟩ := hall i
    rw [rootOf_eq (hj i) hy2 hyz]
    unfold vonMangoldtDivLogRat
    split_ifs with hpp
    · have hν_pos : 1 ≤ primePowExp y := primePowExp_pos_of_isPrimePow hpp
      have hy_le : y ≤ 2 ^ x.M := by
        have hbi := x.hbound i
        have hai : (x.a i : ℤ) * (n : ℤ) ≤ (x.a i * x.N : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_left (x.a i) hn_le
        have hze : x.eval i n ≤ (2 ^ x.M : ℤ) := by
          unfold AffineSpec.eval
          linarith [le_abs_self (x.b i)]
        have hyj_le : y ^ (j i) ≤ 2 ^ x.M := by exact_mod_cast (hyz ▸ hze)
        have hji_ne : j i ≠ 0 := Nat.ne_of_gt (hj i)
        exact le_trans (Nat.le_self_pow hji_ne y) hyj_le
      have hν_le : primePowExp y ≤ x.M := primePowExp_le_of_le_two_pow hpp hy_le
      have hdvd : primePowExp y ∣ L_M x.M := dvd_L_M hν_pos hν_le
      refine ⟨((L_M x.M / primePowExp y : ℕ) : ℤ), ?_⟩
      have hne : (primePowExp y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : ((L_M x.M / primePowExp y : ℕ) : ℚ) * (primePowExp y : ℚ) = (L_M x.M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [Int.cast_natCast, mul_one_div, div_eq_iff hne]
      exact hmul.symm
    · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

theorem PiAffine_rat_nonneg {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) :
    0 ≤ PiAffine_rat x j := by
  unfold PiAffine_rat
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => vonMangoldtDivLogRat_nonneg _
  · exact le_rfl

theorem PiAffine_rat_le_N {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) :
    PiAffine_rat x j ≤ (x.N : ℚ) := by
  unfold PiAffine_rat
  calc ∑ n ∈ Finset.Icc 1 x.N,
        (if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ (j i) : ℕ) : ℤ) then
          ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) else 0)
      ≤ ∑ _n ∈ Finset.Icc 1 x.N, (1 : ℚ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · exact prod_le_one_of_nonneg_le_one (fun i _ => vonMangoldtDivLogRat_nonneg _)
            (fun i _ => vonMangoldtDivLogRat_le_one _)
        · norm_num
    _ = (x.N : ℚ) := by simp

/-- Signed numerator of the `j`-th Möbius inversion term over common denominator `L_M^(2r)`. -/
noncomputable def mobiusAffineNum {r : ℕ} (x : AffineSpec r) (j : Fin r → Fin x.M) : ℚ :=
  ((L_M x.M : ℚ) ^ (2 * r)) *
    ((∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) *
      PiAffine_rat x (fun i => (j i).val + 1))

/-- Each Möbius inversion term multiplied by `L_M^(2r)` is an exact integer (Theorem 3 proof). -/
theorem mobiusAffineNum_isInt {r : ℕ} (x : AffineSpec r) (j : Fin r → Fin x.M) :
    ∃ z : ℤ, mobiusAffineNum x j = z := by
  obtain ⟨zPi, hzPi⟩ := L_M_pow_mul_PiAffine_rat_isInt x (fun i => (j i).val + 1) (fun _ => by omega)
  have hprod : ∃ zM : ℤ,
      ((L_M x.M : ℚ) ^ r) *
        (∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) = zM := by
    rw [show ((L_M x.M : ℚ) ^ r) = ∏ _i : Fin r, (L_M x.M : ℚ) by simp, ← Finset.prod_mul_distrib]
    suffices h : ∀ i : Fin r,
        ∃ z : ℤ, (L_M x.M : ℚ) *
          ((ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) = z by
      choose f hf using h
      exact ⟨∏ i, f i, by rw [Int.cast_prod]; exact Finset.prod_congr rfl fun i _ => hf i⟩
    intro i
    have hdvd : (j i).val + 1 ∣ L_M x.M := dvd_L_M (by omega) (by omega)
    refine ⟨ArithmeticFunction.moebius ((j i).val + 1) * ((L_M x.M / ((j i).val + 1) : ℕ) : ℤ), ?_⟩
    have hne : (((j i).val + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((L_M x.M / ((j i).val + 1) : ℕ) : ℚ) * (((j i).val + 1 : ℕ) : ℚ) = (L_M x.M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', div_eq_iff hne]
    calc (L_M x.M : ℚ) * (ArithmeticFunction.moebius ((j i).val + 1) : ℚ)
        = (((L_M x.M / ((j i).val + 1) : ℕ) : ℚ) * (((j i).val + 1 : ℕ) : ℚ)) *
            (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) := by rw [hmul]
      _ = (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) *
            ((L_M x.M / ((j i).val + 1) : ℕ) : ℚ) * (((j i).val + 1 : ℕ) : ℚ) := by ring
  obtain ⟨zM, hzM⟩ := hprod
  refine ⟨zM * zPi, ?_⟩
  unfold mobiusAffineNum
  rw [two_mul, pow_add]
  calc ((L_M x.M : ℚ) ^ r * (L_M x.M : ℚ) ^ r) *
        ((∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)) *
          PiAffine_rat x (fun i => (j i).val + 1))
      = (((L_M x.M : ℚ) ^ r) *
          (∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ))) *
        (((L_M x.M : ℚ) ^ r) * PiAffine_rat x (fun i => (j i).val + 1)) := by ring
    _ = (zM : ℚ) * (zPi : ℚ) := by rw [hzM, hzPi]
    _ = ((zM * zPi : ℤ) : ℚ) := by push_cast; ring

theorem L_M_pow_two_mul_piAffine_eq_sum {r : ℕ} (x : AffineSpec r) :
    ((L_M x.M : ℚ) ^ (2 * r)) * (piAffine x : ℚ) =
      ∑ j : Fin r → Fin x.M, mobiusAffineNum x j := by
  rw [piAffine_eq_mobius_sum x, Finset.mul_sum]
  rfl

/-- Every signed partial numerator of the `L_M^(2r)`-scaled Möbius sum has magnitude at most
`2^((5r + 1) M)` (Paper Theorem 3 proof). -/
theorem abs_partial_sum_mobiusAffineNum_le {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r)
    (S : Finset (Fin r → Fin x.M)) :
    |∑ j ∈ S, mobiusAffineNum x j| ≤ (2 : ℚ) ^ ((5 * r + 1) * x.M) := by
  have hN_le : x.N ≤ 2 ^ x.M := by
    let i0 : Fin r := ⟨0, by omega⟩
    have hbi := x.hbound i0
    have ha1 : 1 ≤ x.a i0 := x.ha_pos i0
    have hle : (x.N : ℤ) ≤ (2 ^ x.M : ℤ) := by
      have : x.N ≤ x.a i0 * x.N := Nat.le_mul_of_pos_left _ ha1
      have h1 : (x.N : ℤ) ≤ (x.a i0 * x.N : ℤ) := by exact_mod_cast this
      linarith [abs_nonneg (x.b i0)]
    exact_mod_cast hle
  have hL_le : (L_M x.M : ℚ) ≤ (2 : ℚ) ^ (2 * x.M) := by
    exact_mod_cast L_M_le_two_pow_two_mul x.M
  have hterm : ∀ j : Fin r → Fin x.M, |mobiusAffineNum x j| ≤ (L_M x.M : ℚ) ^ (2 * r) * (x.N : ℚ) := by
    intro j
    unfold mobiusAffineNum
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (PiAffine_rat_nonneg x _)]
    have hcoeff : |∏ i : Fin r,
        (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine prod_le_one_of_nonneg_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
      have hden_pos : (0 : ℚ) < (((j i).val + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.succ_pos (j i).val
      rw [abs_div, abs_of_pos hden_pos]
      have hmu : |(ArithmeticFunction.moebius ((j i).val + 1) : ℚ)| ≤ 1 := by
        have h1 : |ArithmeticFunction.moebius ((j i).val + 1)| ≤ 1 := by
          by_cases hsf : Squarefree ((j i).val + 1)
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
            simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
            simp
        exact_mod_cast h1
      have hden : (1 : ℚ) ≤ (((j i).val + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 1 ≤ (j i).val + 1)
      exact (div_le_one hden_pos).mpr (le_trans hmu hden)
    have hmul1 :
        |∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)| *
          PiAffine_rat x (fun i => (j i).val + 1) ≤ (x.N : ℚ) := by
      calc |∏ i : Fin r, (ArithmeticFunction.moebius ((j i).val + 1) : ℚ) / (((j i).val + 1 : ℕ) : ℚ)| *
            PiAffine_rat x (fun i => (j i).val + 1)
          ≤ 1 * (x.N : ℚ) :=
            mul_le_mul hcoeff (PiAffine_rat_le_N x _) (PiAffine_rat_nonneg x _) zero_le_one
        _ = (x.N : ℚ) := one_mul _
    exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
  have hcard : (S.card : ℚ) ≤ (x.M : ℚ) ^ r := by
    have hle : S.card ≤ Fintype.card (Fin r → Fin x.M) := Finset.card_le_univ S
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hM_le : (x.M : ℚ) ≤ (2 : ℚ) ^ x.M := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := x.M))
  calc |∑ j ∈ S, mobiusAffineNum x j|
      ≤ ∑ j ∈ S, |mobiusAffineNum x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, ((L_M x.M : ℚ) ^ (2 * r) * (x.N : ℚ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (S.card : ℚ) * ((L_M x.M : ℚ) ^ (2 * r) * (x.N : ℚ)) := by simp
    _ ≤ ((x.M : ℚ) ^ r) * ((((2 : ℚ) ^ (2 * x.M)) ^ (2 * r)) * ((2 : ℚ) ^ x.M)) := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) hL_le _)
          (by exact_mod_cast hN_le) (by positivity) (by positivity)
    _ ≤ (((2 : ℚ) ^ x.M) ^ r) * ((((2 : ℚ) ^ (2 * x.M)) ^ (2 * r)) * ((2 : ℚ) ^ x.M)) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM_le _) (by positivity)
    _ = (2 : ℚ) ^ ((5 * r + 1) * x.M) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

end PrimeDirichletTM2.QuadratureMath
