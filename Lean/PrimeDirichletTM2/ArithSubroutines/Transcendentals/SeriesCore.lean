import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith
import PrimeDirichletTM2.ArithSubroutines.PrimeListHelpers
import PrimeDirichletTM2.ArithSubroutines.CRTReconHelpers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-Point Geometric-Division Series Core (`Transcendentals.SeriesCore`)

Provides the shared building blocks for all certified `FinTM2` transcendental evaluators:
1. `roundHalfUp_err_le`: master rounding lemma turning a `≤ 2^(-B)/2` approximation at
   guard precision `B + g` into a `≤ 2^(-B)` approximation after `roundHalfUp · g`.
2. `ratGeomSum` and `ratGeomSum_bounds`: exact integer geometric-division series
   `∑_{k=0}^{K-1} ⌊u_k / (d0 + dStep * k)⌋` with `u_{k+1} = ⌊u_k * numMul / denDiv⌋`,
   uniformly certifying `0 ≤ exact_sum - ratGeomSum ≤ 3 * K` whenever `2 * numMul ≤ denDiv`.
3. `[irreducible]` `tmRatGeomSum`, `tmTwoPow`, `tmNatMulConst`, `tmNatDivConst`, `tmIntMulConst`:
   clean polynomial-time, linear-space `FinTM2` realizations.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Master Rounding Lemma & Exact Series Error Bounds -/

/-- If `u / 2^(B + g)` approximates `target` within `2^(-B) / 2`, then
`roundHalfUp u g / 2^B` approximates `target` within `2^(-B)`. -/
theorem roundHalfUp_err_le {u : ℤ} {B g : ℕ} {target : ℝ}
    (h : |(u : ℝ) / (2 : ℝ) ^ (B + g) - target| ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2) :
    |(roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - target| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have h1 := roundHalfUp_abs_sub_le u g
  have hdiff : (roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - (u : ℝ) / (2 : ℝ) ^ (B + g) =
      ((roundHalfUp u g : ℝ) - (u : ℝ) / (2 : ℝ) ^ g) / (2 : ℝ) ^ B := by
    rw [pow_add, sub_div, div_div, mul_comm ((2 : ℝ) ^ g)]
  have hpart1 : |(roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - (u : ℝ) / (2 : ℝ) ^ (B + g)| ≤
      (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
    calc |(roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - (u : ℝ) / (2 : ℝ) ^ (B + g)|
        = |(roundHalfUp u g : ℝ) - (u : ℝ) / (2 : ℝ) ^ g| / (2 : ℝ) ^ B := by
          rw [hdiff, abs_div, abs_of_pos h2B]
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right h1 (le_of_lt h2B)
      _ = (2 : ℝ) ^ (-(B : ℤ)) / 2 := by rw [zpow_neg, zpow_natCast]; ring
  calc |(roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - target|
      = |((roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - (u : ℝ) / (2 : ℝ) ^ (B + g)) +
          ((u : ℝ) / (2 : ℝ) ^ (B + g) - target)| := by ring_nf
    _ ≤ |(roundHalfUp u g : ℝ) / (2 : ℝ) ^ B - (u : ℝ) / (2 : ℝ) ^ (B + g)| +
          |(u : ℝ) / (2 : ℝ) ^ (B + g) - target| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 + (2 : ℝ) ^ (-(B : ℤ)) / 2 := add_le_add hpart1 h
    _ = (2 : ℝ) ^ (-(B : ℤ)) := by ring

/-- Safe next-term map for `ratGeomSum`: divides `pow * numMul` by `denDiv` when `numMul ≤ denDiv`
(guaranteeing `pow' ≤ pow` unconditionally for all inputs). -/
def ratGeomNextPow (numMul denDiv pow : ℕ) : ℕ :=
  if numMul ≤ denDiv then (pow * numMul) / denDiv else 0

lemma ratGeomNextPow_le (numMul denDiv pow : ℕ) : ratGeomNextPow numMul denDiv pow ≤ pow := by
  unfold ratGeomNextPow
  split_ifs with h
  · by_cases hd : denDiv = 0
    · subst hd; simp
    · exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right pow h)
  · exact Nat.zero_le _

/-- Rational-ratio geometric-division partial sum:
`∑_{k=0}^{K-1} ⌊u_k / (d0 + dStep * k)⌋` with `u_0 = pow0`, `u_{k+1} = ratGeomNextPow numMul denDiv u_k`. -/
def ratGeomSum (numMul denDiv dStep : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | pow, d, K + 1 =>
    pow / d + ratGeomSum numMul denDiv dStep (ratGeomNextPow numMul denDiv pow) (d + dStep) K

lemma ratGeomSum_le_mul (numMul denDiv dStep pow0 d0 K : ℕ) :
    ratGeomSum numMul denDiv dStep pow0 d0 K ≤ K * pow0 := by
  induction K generalizing pow0 d0 with
  | zero => simp [ratGeomSum]
  | succ K ih =>
    unfold ratGeomSum
    have h1 : pow0 / d0 ≤ pow0 := Nat.div_le_self pow0 d0
    have h2 : ratGeomSum numMul denDiv dStep (ratGeomNextPow numMul denDiv pow0) (d0 + dStep) K ≤
        K * pow0 :=
      le_trans (ih _ _) (Nat.mul_le_mul_left K (ratGeomNextPow_le numMul denDiv pow0))
    have heq : (K + 1) * pow0 = pow0 + K * pow0 := by ring
    omega

/-- Uniform two-sided error bound for `ratGeomSum`: whenever `0 < denDiv`, `2 * numMul ≤ denDiv`,
`1 ≤ d0`, and `pow0 ≤ v0 ≤ pow0 + 2`, the integer sum under-approximates the exact real partial sum
by at most `3 * K`. -/
theorem ratGeomSum_bounds {numMul denDiv dStep pow0 d0 K : ℕ} {v0 : ℝ}
    (hden : 0 < denDiv) (hratio : 2 * numMul ≤ denDiv) (hd0 : 1 ≤ d0)
    (hvlo : (pow0 : ℝ) ≤ v0) (hvhi : v0 ≤ (pow0 : ℝ) + 2) :
    (ratGeomSum numMul denDiv dStep pow0 d0 K : ℝ) ≤
      ∑ k ∈ Finset.range K, v0 * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep * k : ℕ) : ℝ) ∧
    (∑ k ∈ Finset.range K, v0 * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep * k : ℕ) : ℝ)) -
      (ratGeomSum numMul denDiv dStep pow0 d0 K : ℝ) ≤ 3 * (K : ℝ) := by
  induction K generalizing pow0 d0 v0 with
  | zero => simp [ratGeomSum]
  | succ K ih =>
    have hdenR : (0 : ℝ) < (denDiv : ℝ) := by exact_mod_cast hden
    have hd0R : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast (show 0 < d0 by omega)
    have hd0ge1 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
    have hr0 : (0 : ℝ) ≤ (numMul : ℝ) / (denDiv : ℝ) := by positivity
    have hrHalf : (numMul : ℝ) / (denDiv : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
      have : (2 * numMul : ℝ) ≤ (denDiv : ℝ) := by exact_mod_cast hratio
      linarith
    have hle_nd : numMul ≤ denDiv := by omega
    have hpow1_eq : ratGeomNextPow numMul denDiv pow0 = (pow0 * numMul) / denDiv := by
      unfold ratGeomNextPow; simp [hle_nd]
    set pow1 := ratGeomNextPow numMul denDiv pow0
    set v1 := v0 * ((numMul : ℝ) / (denDiv : ℝ))
    have hpow1_le : (pow1 : ℝ) ≤ v1 := by
      rw [show pow1 = (pow0 * numMul) / denDiv from hpow1_eq]
      have hdiv : (((pow0 * numMul) / denDiv : ℕ) : ℝ) ≤ (pow0 : ℝ) * (numMul : ℝ) / (denDiv : ℝ) := by
        rw [le_div_iff₀ hdenR]
        exact_mod_cast Nat.div_mul_le_self (pow0 * numMul) denDiv
      calc (((pow0 * numMul) / denDiv : ℕ) : ℝ)
          ≤ (pow0 : ℝ) * (numMul : ℝ) / (denDiv : ℝ) := hdiv
        _ = (pow0 : ℝ) * ((numMul : ℝ) / (denDiv : ℝ)) := by ring
        _ ≤ v0 * ((numMul : ℝ) / (denDiv : ℝ)) := mul_le_mul_of_nonneg_right hvlo hr0
    have hpow1_hi : v1 ≤ (pow1 : ℝ) + 2 := by
      have hdiv_hi : (pow0 : ℝ) * (numMul : ℝ) / (denDiv : ℝ) ≤ (((pow0 * numMul) / denDiv : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hdenR]
        have hnat : pow0 * numMul < ((pow0 * numMul) / denDiv + 1) * denDiv := by
          have := Nat.lt_div_mul_add (a := pow0 * numMul) (b := denDiv) hden; linarith
        have hcast : ((pow0 * numMul : ℕ) : ℝ) < ((((pow0 * numMul) / denDiv : ℕ) : ℝ) + 1) * (denDiv : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast; linarith
      calc v1 = v0 * ((numMul : ℝ) / (denDiv : ℝ)) := rfl
        _ ≤ ((pow0 : ℝ) + 2) * ((numMul : ℝ) / (denDiv : ℝ)) := mul_le_mul_of_nonneg_right hvhi hr0
        _ = (pow0 : ℝ) * (numMul : ℝ) / (denDiv : ℝ) + 2 * ((numMul : ℝ) / (denDiv : ℝ)) := by ring
        _ ≤ ((pow1 : ℝ) + 1) + 2 * (1 / 2 : ℝ) := by
            rw [hpow1_eq]; linarith
        _ = (pow1 : ℝ) + 2 := by ring
    have hrec := ih (pow0 := pow1) (d0 := d0 + dStep) (v0 := v1) (by omega) hpow1_le hpow1_hi
    have hsum_split :
        (∑ k ∈ Finset.range (K + 1), v0 * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep * k : ℕ) : ℝ)) =
        v0 / (d0 : ℝ) +
          ∑ k ∈ Finset.range K, v1 * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep + dStep * k : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd_eq : d0 + dStep * (k + 1) = d0 + dStep + dStep * k := by ring
      rw [hd_eq, pow_succ', ← mul_assoc]
    have hhead_lo : ((pow0 / d0 : ℕ) : ℝ) ≤ v0 / (d0 : ℝ) := by
      have h1 : ((pow0 / d0 : ℕ) : ℝ) ≤ (pow0 : ℝ) / (d0 : ℝ) := by
        rw [le_div_iff₀ hd0R]; exact_mod_cast Nat.div_mul_le_self pow0 d0
      exact le_trans h1 (div_le_div_of_nonneg_right hvlo (le_of_lt hd0R))
    have hhead_hi : v0 / (d0 : ℝ) - ((pow0 / d0 : ℕ) : ℝ) ≤ 3 := by
      have h1 : (pow0 : ℝ) / (d0 : ℝ) ≤ ((pow0 / d0 : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd0R]
        have hnat : pow0 < (pow0 / d0 + 1) * d0 := by
          have := Nat.lt_div_mul_add (a := pow0) (b := d0) (by omega); linarith
        have hcast : (pow0 : ℝ) < (((pow0 / d0 : ℕ) : ℝ) + 1) * (d0 : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (2 : ℝ) / (d0 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hd0R]; linarith
      have h3 : v0 / (d0 : ℝ) ≤ (pow0 : ℝ) / (d0 : ℝ) + 2 / (d0 : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hvhi (le_of_lt hd0R)
      linarith
    rw [hsum_split]
    unfold ratGeomSum
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

/-! ## Section 2: Constant-Factor & Power-of-Two `FinTM2` Helpers -/

noncomputable def tmNatMulConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => c * n) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc c) (TM2Spec.id natEnc)) tmSchoolMul
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatMulConst_cost (c n : ℕ) :
    (tmNatMulConst c).timeOf n ≤ 5 * 10 ^ 6 * ((natEnc n).length + (natEnc c).length + 1) ^ 2 + 5 * 10 ^ 6 ∧
    (tmNatMulConst c).spaceOf n ≤ 2 * 10 ^ 4 * ((natEnc n).length + (natEnc c).length + 1) + 2 * 10 ^ 4 := by
  dsimp only [tmNatMulConst, TM2Spec.weaken]
  set W := (natEnc n).length + (natEnc c).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hM := natEnc_length_mul_le c n
  have hP := pair_ts_poly (TM2Spec.const natEnc natEnc c) (TM2Spec.id natEnc) n (X := W ^ 2) (Y := W)
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
    ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega⟩
    (c₁ := 10) (s₁ := 10) (c₂ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hMulT := tmSchoolMul_timeOf_le (c, n); have hMulS := tmSchoolMul_spaceOf_le (c, n)
  dsimp only at hMulT hMulS
  have heqW : (natEnc c).length + (natEnc n).length + 1 = W := by omega
  rw [heqW] at hMulT hMulS
  exact comp_ts_poly _ tmSchoolMul n hP ⟨le_trans hMulT (by omega), le_trans hMulS (by omega)⟩
    (c₂ := 2 * 10 ^ 6) (s₂ := 15000) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmNatMulConst

noncomputable def tmNatDivConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => n / c) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatDiv

lemma tmNatDivConst_cost (c n : ℕ) :
    (tmNatDivConst c).timeOf n ≤ 10 ^ 9 * ((natEnc n).length + (natEnc c).length + 1) ^ 2 + 10 ^ 9 ∧
    (tmNatDivConst c).spaceOf n ≤ 5 * 10 ^ 4 * ((natEnc n).length + (natEnc c).length + 1) + 5 * 10 ^ 4 := by
  dsimp only [tmNatDivConst]
  set W := (natEnc n).length + (natEnc c).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hD := natEnc_length_div_le n c
  have hP := pair_ts_poly (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c) n (X := W ^ 2) (Y := W)
    ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega⟩
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
    (c₁ := 10) (s₁ := 10) (c₂ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hDivT := tmNatDiv_timeOf_le (n, c); have hDivS := tmNatDiv_spaceOf_le (n, c)
  dsimp only at hDivT hDivS
  have heqW : (natEnc n).length + (natEnc c).length + 1 = W := rfl
  rw [heqW] at hDivT hDivS
  exact comp_ts_poly _ tmNatDiv n hP ⟨le_trans hDivT (by omega), le_trans hDivS (by omega)⟩
    (c₂ := 4 * 10 ^ 8) (s₂ := 3 * 10 ^ 4) (cT := 10 ^ 9) (cS := 5 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmNatDivConst

noncomputable def tmTwoPow : TM2Spec natEnc natEnc (fun n => 2 ^ n) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 1) (TM2Spec.id natEnc)) tmNatShiftL
  m.weaken (fun n => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma natEnc_length_two_pow_le (n : ℕ) : (natEnc (2 ^ n)).length ≤ n + 1 := by
  induction n with
  | zero => simp [natEnc_length_one]
  | succ k ih =>
    rw [pow_succ', two_mul]
    have := natEnc_length_add_le (2 ^ k) (2 ^ k); omega

lemma tmTwoPow_cost (n : ℕ) :
    tmTwoPow.timeOf n ≤ 10 ^ 6 * (n + 1) ^ 2 + 10 ^ 6 ∧
    tmTwoPow.spaceOf n ≤ 5000 * (n + 1) + 5000 := by
  dsimp only [tmTwoPow, TM2Spec.weaken]
  set W := n + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hnL : (natEnc n).length ≤ W := le_trans (natEnc_length_le_self n) (by omega)
  have h2L : (natEnc (1 * 2 ^ n)).length ≤ W := by rw [one_mul]; exact natEnc_length_two_pow_le n
  have hP := pair_ts_poly (TM2Spec.const natEnc natEnc 1) (TM2Spec.id natEnc) n (X := W ^ 2) (Y := W)
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf, natEnc_length_one]; omega⟩
    ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega⟩
    (c₁ := 10) (s₁ := 10) (c₂ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    (by rw [natEnc_length_one]; omega) (by rw [natEnc_length_one]; omega) (by norm_num) (by norm_num)
  have hShT := tmNatShiftL_timeOf_le (1, n); have hShS := tmNatShiftL_spaceOf_le (1, n)
  dsimp only at hShT hShS; rw [natEnc_length_one] at hShT hShS
  have hW2 : (n + 1) * (1 + n + 1) ≤ 2 * W ^ 2 := by
    have : 1 + n + 1 ≤ 2 * W := by omega
    have h := Nat.mul_le_mul_left W this
    have heq : W * (2 * W) = 2 * W ^ 2 := by ring
    rwa [heq] at h
  exact comp_ts_poly _ tmNatShiftL n hP
    ⟨le_trans hShT (by nlinarith), le_trans hShS (by omega)⟩
    (c₂ := 3 * 10 ^ 5) (s₂ := 3000) (cT := 10 ^ 6) (cS := 5000)
    (by rw [nat2Enc_len, natEnc_length_one]; dsimp only; omega)
    (by rw [nat2Enc_len, natEnc_length_one]; dsimp only; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmTwoPow

/-! ## Section 3: `FinTM2` Realization of `ratGeomSum` (`tmRatGeomSum`) -/

abbrev ratGeomInEnc : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → List Bool :=
  pairBitEnc nat3Enc nat3Enc

private abbrev ratGeomStateEnc : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → List Bool :=
  pairBitEnc nat3Enc nat4Enc

private noncomputable def tmRatGeomMulDiv :
    TM2Spec nat3Enc natEnc (fun p : ℕ × (ℕ × ℕ) => (p.2.2 * p.1) / p.2.1) :=
  let mMul := TM2Spec.comp (TM2Spec.pair tmP3_3 tmP3_1) tmSchoolMul
  TM2Spec.comp (TM2Spec.pair mMul tmP3_2) tmNatDiv

private lemma tmRatGeomMulDiv_cost (p : ℕ × (ℕ × ℕ)) :
    tmRatGeomMulDiv.timeOf p ≤
      11 * 10 ^ 9 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 + 11 * 10 ^ 9 ∧
    tmRatGeomMulDiv.spaceOf p ≤
      18 * 10 ^ 4 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 18 * 10 ^ 4 := by
  dsimp only [tmRatGeomMulDiv]
  set W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2.1).length ≤ W := by omega
  have h3W : (natEnc p.2.2).length ≤ W := by omega
  have hpL : (nat3Enc p).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; omega
  have hmulL : (natEnc (p.2.2 * p.1)).length ≤ 2 * W := by
    have := natEnc_length_mul_le p.2.2 p.1; omega
  have hdivL : (natEnc (p.2.2 * p.1 / p.2.1)).length ≤ 2 * W :=
    le_trans (natEnc_length_div_le _ _) hmulL
  have hpL15 : (nat3Enc p).length ≤ 15 * W + 12 := by omega
  have hdivpL15 : (nat2Enc (p.2.2 * p.1, p.2.1)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hdivL15 : (natEnc (p.2.2 * p.1 / p.2.1)).length ≤ 15 * W + 12 := by omega
  have hP3c := tmP3_cost p; dsimp only at hP3c
  have hP1 : tmP3_1.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_1.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.1.1 (by omega), le_trans hP3c.1.2 (by omega)⟩
  have hP2 : tmP3_2.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_2.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.2.1.1 (by omega), le_trans hP3c.2.1.2 (by omega)⟩
  have hP3 : tmP3_3.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_3.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.2.2.1 (by omega), le_trans hP3c.2.2.2 (by omega)⟩
  have hMulP := pair_ts_poly _ _ p hP3 hP1 (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hMulC : tmSchoolMul.timeOf (p.2.2, p.1) ≤ 2 * 10 ^ 7 * W ^ 2 + 2 * 10 ^ 7 ∧
      tmSchoolMul.spaceOf (p.2.2, p.1) ≤ 5 * 10 ^ 4 * W + 5 * 10 ^ 4 := by
    have hle : (natEnc p.2.2).length + (natEnc p.1).length + 1 ≤ 3 * W := by omega
    have hsq : ((natEnc p.2.2).length + (natEnc p.1).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have h0 := Nat.pow_le_pow_left hle 2; have heq : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
      rwa [heq] at h0
    have h1 := tmSchoolMul_timeOf_le (p.2.2, p.1); have h2 := tmSchoolMul_spaceOf_le (p.2.2, p.1)
    dsimp only at h1 h2
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hle) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  have hMul := comp_ts_poly _ tmSchoolMul p hMulP hMulC (cT := 5 * 10 ^ 7) (cS := 6 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hDivP := pair_ts_poly _ _ p hMul hP2 (cT := 11 * 10 ^ 7) (cS := 7 * 10 ^ 4)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hDivC : tmNatDiv.timeOf (p.2.2 * p.1, p.2.1) ≤ 5 * 10 ^ 9 * W ^ 2 + 5 * 10 ^ 9 ∧
      tmNatDiv.spaceOf (p.2.2 * p.1, p.2.1) ≤ 10 ^ 5 * W + 10 ^ 5 := by
    have hle : (natEnc (p.2.2 * p.1)).length + (natEnc p.2.1).length + 1 ≤ 4 * W := by omega
    have hsq : ((natEnc (p.2.2 * p.1)).length + (natEnc p.2.1).length + 1) ^ 2 ≤ 16 * W ^ 2 := by
      have h0 := Nat.pow_le_pow_left hle 2; have heq : (4 * W) ^ 2 = 16 * W ^ 2 := by ring
      rwa [heq] at h0
    have h1 := tmNatDiv_timeOf_le (p.2.2 * p.1, p.2.1); have h2 := tmNatDiv_spaceOf_le (p.2.2 * p.1, p.2.1)
    dsimp only at h1 h2
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hle) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  exact comp_ts_poly _ tmNatDiv p hDivP hDivC (cT := 11 * 10 ^ 9) (cS := 18 * 10 ^ 4)
    (hl_comp_t hWsq hpL15 hdivpL15 hdivL15) (hl_comp_s hpL15 hdivpL15 hdivL15) (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomMulDiv

noncomputable def tmRatGeomNextPow :
    TM2Spec nat3Enc natEnc (fun p : ℕ × (ℕ × ℕ) => ratGeomNextPow p.1 p.2.1 p.2.2) :=
  let mLe := TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmNatLe
  let m := TM2Spec.cond mLe tmRatGeomMulDiv (TM2Spec.const nat3Enc natEnc 0)
  m.weaken (fun p => by unfold ratGeomNextPow; by_cases h : p.1 ≤ p.2.1 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmRatGeomNextPow_cost (p : ℕ × (ℕ × ℕ)) :
    tmRatGeomNextPow.timeOf p ≤
      25 * 10 ^ 9 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 + 25 * 10 ^ 9 ∧
    tmRatGeomNextPow.spaceOf p ≤
      2 * 10 ^ 5 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 2 * 10 ^ 5 := by
  dsimp only [tmRatGeomNextPow, TM2Spec.weaken]
  set W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2.1).length ≤ W := by omega
  have h3W : (natEnc p.2.2).length ≤ W := by omega
  have hpL : (nat3Enc p).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; omega
  have hdivL : (natEnc (p.2.2 * p.1 / p.2.1)).length ≤ 2 * W :=
    le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le p.2.2 p.1; omega)
  have hpL15 : (nat3Enc p).length ≤ 15 * W + 12 := by omega
  have hOut20 : (natEnc (if decide (p.1 ≤ p.2.1) = true then p.2.2 * p.1 / p.2.1 else 0)).length ≤
      20 * W + 16 := by
    split_ifs
    · omega
    · rw [natEnc_length_zero]; omega
  have hP3c := tmP3_cost p; dsimp only at hP3c
  have hP1 : tmP3_1.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_1.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.1.1 (by omega), le_trans hP3c.1.2 (by omega)⟩
  have hP2 : tmP3_2.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_2.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.2.1.1 (by omega), le_trans hP3c.2.1.2 (by omega)⟩
  have hLeP := pair_ts_poly _ _ p hP1 hP2 (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hLe := comp_ts_poly _ tmNatLe p hLeP
    ⟨le_trans (tmNatLe_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatLe_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 2000) (cS := 500)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hZeroT : (TM2Spec.const nat3Enc natEnc 0).timeOf p ≤ 11 * 10 ^ 9 * W ^ 2 + 11 * 10 ^ 9 := by
    rw [tm2Spec_const_timeOf]
    exact le_trans (show 2 * (nat3Enc p).length + 5 ≤ 20 * W ^ 2 + 20 by omega)
      (Nat.add_le_add (Nat.mul_le_mul_right (W ^ 2) (show 20 ≤ 11 * 10 ^ 9 by norm_num))
        (show 20 ≤ 11 * 10 ^ 9 by norm_num))
  have hZeroS : (TM2Spec.const nat3Enc natEnc 0).spaceOf p ≤ 18 * 10 ^ 4 * W + 18 * 10 ^ 4 := by
    rw [tm2Spec_const_spaceOf, natEnc_length_zero]
    exact le_trans (show (nat3Enc p).length + 0 + 1 ≤ 20 * W + 20 by clear hZeroT; omega)
      (Nat.add_le_add (Nat.mul_le_mul_right W (show 20 ≤ 18 * 10 ^ 4 by norm_num))
        (show 20 ≤ 18 * 10 ^ 4 by norm_num))
  have hMD := tmRatGeomMulDiv_cost p
  exact cond_ts_poly _ tmRatGeomMulDiv (TM2Spec.const nat3Enc natEnc 0) p hLe
    ⟨by split_ifs
        · exact hMD.1
        · exact hZeroT,
     by split_ifs
        · exact hMD.2
        · exact hZeroS⟩
    (c₂ := 11 * 10 ^ 9) (s₂ := 18 * 10 ^ 4) (cT := 25 * 10 ^ 9) (cS := 2 * 10 ^ 5)
    (hl_cond_t hWsq hpL15 hOut20) (hl_cond_s hpL15 hOut20) (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomNextPow


end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
