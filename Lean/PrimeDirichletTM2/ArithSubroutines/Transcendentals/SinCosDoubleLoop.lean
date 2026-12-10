import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SinCosTaylorLoop

/-!
# `FinTM2` Realization of `sinCosDoubleLoop` (`Transcendentals.SinCosDoubleLoop`)

Provides `[irreducible]` `tmSinCosDoubleStep` and `[irreducible]` `tmSinCosDoubleLoop`
computing `sinCosDoubleLoop B' rem (c, s)` in `O((rem + 1) * W^2)` time and `O(W)` space
whenever intermediate magnitudes stay bounded by `2 ^ (B' + 1)`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: `tmSinCosDoubleStep` -/

lemma sinCosDoubleStep_len_le (B' : ℕ) (p : ℤ × ℤ) :
    (natEnc (sinCosDoubleStep B' p).1.natAbs).length ≤
      2 * max (natEnc p.1.natAbs).length (natEnc p.2.natAbs).length + 2 ∧
    (natEnc (sinCosDoubleStep B' p).2.natAbs).length ≤
      (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 2 := by
  unfold sinCosDoubleStep; dsimp only
  have hc2 : (natEnc (Int.fdiv (p.1 * p.1) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * (natEnc p.1.natAbs).length + 1 := by
    have h1 := natEnc_length_intShiftR_le (p.1 * p.1) B'
    have h2 : (natEnc (p.1 * p.1).natAbs).length ≤ (natEnc p.1.natAbs).length + (natEnc p.1.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    omega
  have hs2 : (natEnc (Int.fdiv (p.2 * p.2) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * (natEnc p.2.natAbs).length + 1 := by
    have h1 := natEnc_length_intShiftR_le (p.2 * p.2) B'
    have h2 : (natEnc (p.2 * p.2).natAbs).length ≤ (natEnc p.2.natAbs).length + (natEnc p.2.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    omega
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have h2c : (natEnc (p.1 + p.1).natAbs).length ≤ (natEnc p.1.natAbs).length + 1 := by
    have := natEnc_length_intAdd_le p.1 p.1; omega
  have hsin : (natEnc (Int.fdiv ((p.1 + p.1) * p.2) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤
      (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 2 := by
    have h1 := natEnc_length_intShiftR_le ((p.1 + p.1) * p.2) B'
    have h2 : (natEnc ((p.1 + p.1) * p.2).natAbs).length ≤ (natEnc (p.1 + p.1).natAbs).length + (natEnc p.2.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    omega
  exact ⟨le_trans (hsub _ _) (by omega), hsin⟩

private noncomputable def tmScDblCos :
    TM2Spec (pairBitEnc natEnc int2Enc) intBitEnc
      (fun p : ℕ × (ℤ × ℤ) => Int.fdiv (p.2.1 * p.2.1) ((2 ^ p.1 : ℕ) : ℤ) - Int.fdiv (p.2.2 * p.2.2) ((2 ^ p.1 : ℕ) : ℤ)) :=
  let mB' := TM2Spec.fst natEnc int2Enc
  let mP := TM2Spec.snd natEnc int2Enc
  let mC := TM2Spec.comp mP (TM2Spec.fst intBitEnc intBitEnc)
  let mS := TM2Spec.comp mP (TM2Spec.snd intBitEnc intBitEnc)
  let mC2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mC mC) mB') tmIntScaleMul
  let mS2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mS mS) mB') tmIntScaleMul
  TM2Spec.comp (TM2Spec.pair mC2 mS2) tmIntSub

private lemma tmScDblCos_cost (p : ℕ × (ℤ × ℤ)) :
    let W := (natEnc p.1).length + (natEnc p.2.1.natAbs).length + (natEnc p.2.2.natAbs).length + 1
    tmScDblCos.timeOf p ≤ 5 * 10 ^ 10 * W ^ 2 + 5 * 10 ^ 10 ∧
    tmScDblCos.spaceOf p ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 := by
  rcases p with ⟨B', ⟨c, s⟩⟩
  set W := (natEnc B').length + (natEnc c.natAbs).length + (natEnc s.natAbs).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hpL : (pairBitEnc natEnc int2Enc (B', (c, s))).length ≤ 10 * W + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hc2L : (natEnc (Int.fdiv (c * c) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have h1 := natEnc_length_intShiftR_le (c * c) B'
    have h2 : (natEnc (c * c).natAbs).length ≤ (natEnc c.natAbs).length + (natEnc c.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    omega
  have hs2L : (natEnc (Int.fdiv (s * s) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have h1 := natEnc_length_intShiftR_le (s * s) B'
    have h2 : (natEnc (s * s).natAbs).length ≤ (natEnc s.natAbs).length + (natEnc s.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    omega
  have hCosL : (natEnc (Int.fdiv (c * c) ((2 ^ B' : ℕ) : ℤ) - Int.fdiv (s * s) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 3 * W := by
    have := (sinCosDoubleStep_len_le B' (c, s)).1; unfold sinCosDoubleStep at this; dsimp only at this; omega
  have hSMBound : ∀ (a : ℤ), (natEnc a.natAbs).length ≤ W →
      tmIntScaleMul.timeOf ((a, a), B') ≤ 2 * 10 ^ 9 * W ^ 2 + 2 * 10 ^ 9 ∧
      tmIntScaleMul.spaceOf ((a, a), B') ≤ 6 * 10 ^ 4 * W + 6 * 10 ^ 4 := by
    intro a ha
    have hSM := tmIntScaleMul_cost ((a, a), B'); dsimp only at hSM
    have hW3 : (natEnc a.natAbs).length + (natEnc a.natAbs).length + (natEnc B').length + 1 ≤ 3 * W := by omega
    refine ⟨le_trans hSM.1 ?_, le_trans hSM.2 (scale_lin_le hW3 (by norm_num) (by norm_num))⟩
    have hsq : ((natEnc a.natAbs).length + (natEnc a.natAbs).length + (natEnc B').length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have := Nat.pow_le_pow_left hW3 2; rwa [mul_pow] at this
    exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num))) (by norm_num)
  dsimp only [tmScDblCos]
  have hB' : (TM2Spec.fst natEnc int2Enc).timeOf (B', (c, s)) ≤ 100 * W + 100 ∧
      (TM2Spec.fst natEnc int2Enc).spaceOf (B', (c, s)) ≤ 60 * W + 60 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hP : (TM2Spec.snd natEnc int2Enc).timeOf (B', (c, s)) ≤ 100 * W + 100 ∧
      (TM2Spec.snd natEnc int2Enc).spaceOf (B', (c, s)) ≤ 60 * W + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hC := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hP
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hP
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hCC := pair_ts_big (cT := 2 * 10 ^ 4) (cS := 4000) _ _ _ hC hC
    (by simp only [intBitEnc_length]; omega) (by simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hSS := pair_ts_big (cT := 2 * 10 ^ 4) (cS := 4000) _ _ _ hS hS
    (by simp only [intBitEnc_length]; omega) (by simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgC0 := pair_ts_big (cT := 5 * 10 ^ 4) (cS := 6000) _ _ _ hCC hB'
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgS0 := pair_ts_big (cT := 5 * 10 ^ 4) (cS := 6000) _ _ _ hSS hB'
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgC : (TM2Spec.pair (TM2Spec.pair _ _) _).timeOf (B', (c, s)) ≤ 5 * 10 ^ 4 * W ^ 2 + 5 * 10 ^ 4 ∧
      (TM2Spec.pair (TM2Spec.pair _ _) _).spaceOf (B', (c, s)) ≤ 6000 * W + 6000 :=
    ⟨le_trans hArgC0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArgC0.2⟩
  have hArgS : (TM2Spec.pair (TM2Spec.pair _ _) _).timeOf (B', (c, s)) ≤ 5 * 10 ^ 4 * W ^ 2 + 5 * 10 ^ 4 ∧
      (TM2Spec.pair (TM2Spec.pair _ _) _).spaceOf (B', (c, s)) ≤ 6000 * W + 6000 :=
    ⟨le_trans hArgS0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArgS0.2⟩
  have hC2 := comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 6 * 10 ^ 4) (cT := 5 * 10 ^ 9) (cS := 8 * 10 ^ 4)
    _ tmIntScaleMul _ hArgC (hSMBound c (by omega))
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)
  have hS2 := comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 6 * 10 ^ 4) (cT := 5 * 10 ^ 9) (cS := 8 * 10 ^ 4)
    _ tmIntScaleMul _ hArgS (hSMBound s (by omega))
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)
  have hC2S2 := pair_ts_big (cT := 21 * 10 ^ 9) (cS := 18 * 10 ^ 4) _ _ _ hC2 hS2
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; rw [intBitEnc_length]; omega)).2.2.1
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; rw [intBitEnc_length]; omega)).2.2.2
    (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 10 ^ 6) (s₂ := 10 ^ 4) (cT := 5 * 10 ^ 10) (cS := 2 * 10 ^ 5)
    _ tmIntSub _ hC2S2
    ⟨le_trans (tmIntSub_cost _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _)),
     le_trans (tmIntSub_cost _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScDblCos

private noncomputable def tmScDblSin :
    TM2Spec (pairBitEnc natEnc int2Enc) intBitEnc
      (fun p : ℕ × (ℤ × ℤ) => Int.fdiv ((p.2.1 + p.2.1) * p.2.2) ((2 ^ p.1 : ℕ) : ℤ)) :=
  let mB' := TM2Spec.fst natEnc int2Enc
  let mP := TM2Spec.snd natEnc int2Enc
  let mC := TM2Spec.comp mP (TM2Spec.fst intBitEnc intBitEnc)
  let mS := TM2Spec.comp mP (TM2Spec.snd intBitEnc intBitEnc)
  let m2C := TM2Spec.comp (TM2Spec.pair mC mC) tmIntAdd
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2C mS) mB') tmIntScaleMul

private lemma tmScDblSin_cost (p : ℕ × (ℤ × ℤ)) :
    let W := (natEnc p.1).length + (natEnc p.2.1.natAbs).length + (natEnc p.2.2.natAbs).length + 1
    tmScDblSin.timeOf p ≤ 5 * 10 ^ 9 * W ^ 2 + 5 * 10 ^ 9 ∧
    tmScDblSin.spaceOf p ≤ 9 * 10 ^ 4 * W + 9 * 10 ^ 4 := by
  rcases p with ⟨B', ⟨c, s⟩⟩
  set W := (natEnc B').length + (natEnc c.natAbs).length + (natEnc s.natAbs).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hpL : (pairBitEnc natEnc int2Enc (B', (c, s))).length ≤ 10 * W + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have h2cL : (natEnc (c + c).natAbs).length ≤ W := by
    have := natEnc_length_intAdd_le c c; omega
  have hSinL : (natEnc (Int.fdiv ((c + c) * s) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have := (sinCosDoubleStep_len_le B' (c, s)).2; unfold sinCosDoubleStep at this; dsimp only at this; omega
  have hSM : tmIntScaleMul.timeOf ((c + c, s), B') ≤ 2 * 10 ^ 9 * W ^ 2 + 2 * 10 ^ 9 ∧
      tmIntScaleMul.spaceOf ((c + c, s), B') ≤ 6 * 10 ^ 4 * W + 6 * 10 ^ 4 := by
    have h0 := tmIntScaleMul_cost ((c + c, s), B'); dsimp only at h0
    have hW3 : (natEnc (c + c).natAbs).length + (natEnc s.natAbs).length + (natEnc B').length + 1 ≤ 3 * W := by omega
    refine ⟨le_trans h0.1 ?_, le_trans h0.2 (scale_lin_le hW3 (by norm_num) (by norm_num))⟩
    have hsq : ((natEnc (c + c).natAbs).length + (natEnc s.natAbs).length + (natEnc B').length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have := Nat.pow_le_pow_left hW3 2; rwa [mul_pow] at this
    exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num))) (by norm_num)
  dsimp only [tmScDblSin]
  have hB' : (TM2Spec.fst natEnc int2Enc).timeOf (B', (c, s)) ≤ 100 * W + 100 ∧
      (TM2Spec.fst natEnc int2Enc).spaceOf (B', (c, s)) ≤ 60 * W + 60 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hP : (TM2Spec.snd natEnc int2Enc).timeOf (B', (c, s)) ≤ 100 * W + 100 ∧
      (TM2Spec.snd natEnc int2Enc).spaceOf (B', (c, s)) ≤ 60 * W + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hC := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hP
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hP
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hCC := pair_ts_big (cT := 2 * 10 ^ 4) (cS := 4000) _ _ _ hC hC
    (by simp only [intBitEnc_length]; omega) (by simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have h2C := comp_ts_big (c₂ := 2 * 10 ^ 5) (s₂ := 3000) (cT := 5 * 10 ^ 5) (cS := 10 ^ 4) _ tmIntAdd _ hCC
    ⟨le_trans (tmIntAdd_cost (c, c)).1 (by dsimp only; omega),
     le_trans (tmIntAdd_cost (c, c)).2 (by dsimp only; omega)⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have h2CS := pair_ts_big (cT := 11 * 10 ^ 5) (cS := 15 * 10 ^ 3) _ _ _ h2C hS
    (by dsimp only; simp only [intBitEnc_length]; omega) (by dsimp only; simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgSin0 := pair_ts_big (cT := 25 * 10 ^ 5) (cS := 2 * 10 ^ 4) _ _ _ h2CS hB'
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgSin : (TM2Spec.pair (TM2Spec.pair _ _) _).timeOf (B', (c, s)) ≤ 25 * 10 ^ 5 * W ^ 2 + 25 * 10 ^ 5 ∧
      (TM2Spec.pair (TM2Spec.pair _ _) _).spaceOf (B', (c, s)) ≤ 2 * 10 ^ 4 * W + 2 * 10 ^ 4 :=
    ⟨le_trans hArgSin0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArgSin0.2⟩
  exact comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 6 * 10 ^ 4) (cT := 5 * 10 ^ 9) (cS := 9 * 10 ^ 4)
    _ tmIntScaleMul _ hArgSin hSM
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hpL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScDblSin

noncomputable def tmSinCosDoubleStep :
    TM2Spec (pairBitEnc natEnc int2Enc) int2Enc (fun p : ℕ × (ℤ × ℤ) => sinCosDoubleStep p.1 p.2) :=
  TM2Spec.pair tmScDblCos tmScDblSin

lemma tmSinCosDoubleStep_cost (p : ℕ × (ℤ × ℤ)) :
    let W := (natEnc p.1).length + (natEnc p.2.1.natAbs).length + (natEnc p.2.2.natAbs).length + 1
    tmSinCosDoubleStep.timeOf p ≤ 12 * 10 ^ 10 * W ^ 2 + 12 * 10 ^ 10 ∧
    tmSinCosDoubleStep.spaceOf p ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 := by
  rcases p with ⟨B', ⟨c, s⟩⟩
  set W := (natEnc B').length + (natEnc c.natAbs).length + (natEnc s.natAbs).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hpL : (pairBitEnc natEnc int2Enc (B', (c, s))).length ≤ 10 * W + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hOutL := sinCosDoubleStep_len_le B' (c, s)
  have hCosL : (natEnc (Int.fdiv (c * c) ((2 ^ B' : ℕ) : ℤ) - Int.fdiv (s * s) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 3 * W := by
    have := hOutL.1; unfold sinCosDoubleStep at this; dsimp only at this; omega
  have hSinL : (natEnc (Int.fdiv ((c + c) * s) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have := hOutL.2; unfold sinCosDoubleStep at this; dsimp only at this; omega
  have hLL := lin_le_2000 hWsq
    (a := (pairBitEnc natEnc int2Enc (B', (c, s))).length)
    (b := (intBitEnc (Int.fdiv (c * c) ((2 ^ B' : ℕ) : ℤ) - Int.fdiv (s * s) ((2 ^ B' : ℕ) : ℤ))).length)
    (c := (intBitEnc (Int.fdiv ((c + c) * s) ((2 ^ B' : ℕ) : ℤ))).length)
    (le_trans hpL (by omega)) (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hCos : tmScDblCos.timeOf (B', (c, s)) ≤ 5 * 10 ^ 10 * W ^ 2 + 5 * 10 ^ 10 ∧
      tmScDblCos.spaceOf (B', (c, s)) ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 := tmScDblCos_cost (B', (c, s))
  have hSin : tmScDblSin.timeOf (B', (c, s)) ≤ 5 * 10 ^ 9 * W ^ 2 + 5 * 10 ^ 9 ∧
      tmScDblSin.spaceOf (B', (c, s)) ≤ 9 * 10 ^ 4 * W + 9 * 10 ^ 4 := tmScDblSin_cost (B', (c, s))
  dsimp only [tmSinCosDoubleStep]
  exact pair_ts_big (cT := 12 * 10 ^ 10) (cS := 4 * 10 ^ 5) tmScDblCos tmScDblSin (B', (c, s))
    hCos hSin hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmSinCosDoubleStep

/-! ## Section 2: `tmScDblStep` & `tmSinCosDoubleLoop` -/

abbrev ScDblS := ℕ × ((ℤ × ℤ) × ℕ)

abbrev scDblEnc : ScDblS → List Bool :=
  pairBitEnc natEnc (pairBitEnc int2Enc natEnc)

private def scDblStepFn (s : ScDblS) : ScDblS ⊕ (ℤ × ℤ) :=
  if s.2.2 = 0 then Sum.inr s.2.1
  else Sum.inl (s.1, (sinCosDoubleStep s.1 s.2.1, s.2.2 - 1))

private noncomputable def tmScDblNext :
    TM2Spec scDblEnc scDblEnc (fun s : ScDblS => (s.1, (sinCosDoubleStep s.1 s.2.1, s.2.2 - 1))) :=
  let mB' := TM2Spec.fst natEnc (pairBitEnc int2Enc natEnc)
  let mS := TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)
  let mP := TM2Spec.comp mS (TM2Spec.fst int2Enc natEnc)
  let mR := TM2Spec.comp mS (TM2Spec.snd int2Enc natEnc)
  let mDbl := TM2Spec.comp (TM2Spec.pair mB' mP) tmSinCosDoubleStep
  let mR1 := TM2Spec.comp mR (tmSubConst 1)
  TM2Spec.pair mB' (TM2Spec.pair mDbl mR1)

private lemma tmScDblNext_cost (s : ScDblS) :
    let W := (natEnc s.1).length + (natEnc s.2.1.1.natAbs).length +
      (natEnc s.2.1.2.natAbs).length + (natEnc s.2.2).length + 1
    tmScDblNext.timeOf s ≤ 11 * 10 ^ 11 * W ^ 2 + 11 * 10 ^ 11 ∧
    tmScDblNext.spaceOf s ≤ 10 ^ 6 * W + 10 ^ 6 := by
  rcases s with ⟨B', ⟨⟨c, si⟩, rem⟩⟩
  set W := (natEnc B').length + (natEnc c.natAbs).length + (natEnc si.natAbs).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hsL : (pairBitEnc natEnc (pairBitEnc int2Enc natEnc) (B', ((c, si), rem))).length ≤ 14 * W + 24 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hsL' : (scDblEnc (B', ((c, si), rem))).length ≤ 14 * W + 24 := hsL
  have hdblL := sinCosDoubleStep_len_le B' (c, si); dsimp only at hdblL
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  dsimp only [tmScDblNext]
  have hB' : (TM2Spec.fst natEnc (pairBitEnc int2Enc natEnc)).timeOf (B', ((c, si), rem)) ≤ 200 * W + 200 ∧
      (TM2Spec.fst natEnc (pairBitEnc int2Enc natEnc)).spaceOf (B', ((c, si), rem)) ≤ 100 * W + 100 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)).timeOf (B', ((c, si), rem)) ≤ 200 * W + 200 ∧
      (TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)).spaceOf (B', ((c, si), rem)) ≤ 100 * W + 100 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hP := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg0 := pair_ts_big (cT := 10 ^ 4) (cS := 3000) _ _ _ hB' hP
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg : (TM2Spec.pair _ _).timeOf (B', ((c, si), rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.pair _ _).spaceOf (B', ((c, si), rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hArg0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArg0.2⟩
  have hStep0 := tmSinCosDoubleStep_cost (B', (c, si)); dsimp only at hStep0
  have hWle : (natEnc B').length + (natEnc c.natAbs).length + (natEnc si.natAbs).length + 1 ≤ W := by omega
  have hStep : tmSinCosDoubleStep.timeOf (B', (c, si)) ≤ 12 * 10 ^ 10 * W ^ 2 + 12 * 10 ^ 10 ∧
      tmSinCosDoubleStep.spaceOf (B', (c, si)) ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 :=
    ⟨le_trans hStep0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWle 2)) _),
     le_trans hStep0.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWle) _)⟩
  have hDbl := comp_ts_big (c₂ := 12 * 10 ^ 10) (s₂ := 4 * 10 ^ 5) (cT := 25 * 10 ^ 10) (cS := 5 * 10 ^ 5)
    _ tmSinCosDoubleStep _ hArg hStep
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)
  have hR10 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 10 ^ 4) (cS := 3000) _ (tmSubConst 1) _ hR
    ⟨le_trans (tmSubConst_cost 1 rem).1 (by omega), le_trans (tmSubConst_cost 1 rem).2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hR1 : (TM2Spec.comp _ (tmSubConst 1)).timeOf (B', ((c, si), rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ (tmSubConst 1)).spaceOf (B', ((c, si), rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hR10.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hR10.2⟩
  have hP1 := pair_ts_big (cT := 51 * 10 ^ 10) (cS := 6 * 10 ^ 5) _ _ _ hDbl hR1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2
    (by norm_num) (by norm_num)
  have hB'sq : (TM2Spec.fst natEnc (pairBitEnc int2Enc natEnc)).timeOf (B', ((c, si), rem)) ≤ 200 * W ^ 2 + 200 ∧
      (TM2Spec.fst natEnc (pairBitEnc int2Enc natEnc)).spaceOf (B', ((c, si), rem)) ≤ 100 * W + 100 :=
    ⟨le_trans hB'.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hB'.2⟩
  have hLL := lin_le_2000 hWsq
    (a := (pairBitEnc natEnc (pairBitEnc int2Enc natEnc) (B', ((c, si), rem))).length)
    (b := (natEnc B').length)
    (c := (pairBitEnc int2Enc natEnc (sinCosDoubleStep B' (c, si), rem - 1)).length)
    (le_trans hsL (by omega)) (by omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
  exact pair_ts_big (cT := 11 * 10 ^ 11) (cS := 10 ^ 6) _ _ _ hB'sq hP1 hLL.2.2.1 hLL.2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmScDblNext

private noncomputable def tmScDblStep :
    TM2Spec scDblEnc (sumBitEnc scDblEnc int2Enc) scDblStepFn :=
  let mS := TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)
  let mP := TM2Spec.comp mS (TM2Spec.fst int2Enc natEnc)
  let mR := TM2Spec.comp mS (TM2Spec.snd int2Enc natEnc)
  let mC := TM2Spec.comp mR tmIsZero
  let mT := TM2Spec.comp mP (tmInr scDblEnc int2Enc)
  let mF := TM2Spec.comp tmScDblNext (tmInl scDblEnc int2Enc)
  let m := TM2Spec.cond mC mT mF
  m.weaken (fun s => by unfold scDblStepFn; by_cases h : s.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScDblStep_cost (s : ScDblS) :
    let W := (natEnc s.1).length + (natEnc s.2.1.1.natAbs).length +
      (natEnc s.2.1.2.natAbs).length + (natEnc s.2.2).length + 1
    tmScDblStep.timeOf s ≤ 6 * 10 ^ 12 * W ^ 2 + 6 * 10 ^ 12 ∧
    tmScDblStep.spaceOf s ≤ 2 * 10 ^ 6 * W + 2 * 10 ^ 6 := by
  rcases s with ⟨B', ⟨⟨c, si⟩, rem⟩⟩
  set W := (natEnc B').length + (natEnc c.natAbs).length + (natEnc si.natAbs).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (pairBitEnc natEnc (pairBitEnc int2Enc natEnc) (B', ((c, si), rem))).length ≤ 14 * W + 24 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hsL' : (scDblEnc (B', ((c, si), rem))).length ≤ 14 * W + 24 := hsL
  have hdblL := sinCosDoubleStep_len_le B' (c, si); dsimp only at hdblL
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hnextL : (scDblEnc (B', (sinCosDoubleStep B' (c, si), rem - 1))).length ≤ 28 * W + 36 := by
    simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hOutL : (sumBitEnc scDblEnc int2Enc
      (if decide (rem = 0) = true then Sum.inr (c, si)
       else Sum.inl (B', (sinCosDoubleStep B' (c, si), rem - 1)))).length ≤ 28 * W + 38 := by
    by_cases h : rem = 0
    · simp only [h, decide_true, ↓reduceIte, sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc_inl_len]; omega
  have hLF := lin_le_2000 hWsq
    (a := (pairBitEnc natEnc (pairBitEnc int2Enc natEnc) (B', ((c, si), rem))).length)
    (b := (scDblEnc (B', (sinCosDoubleStep B' (c, si), rem - 1))).length)
    (c := (sumBitEnc scDblEnc int2Enc (Sum.inl (B', (sinCosDoubleStep B' (c, si), rem - 1)))).length)
    (le_trans hsL (by omega)) (le_trans hnextL (by omega)) (by rw [sumBitEnc_inl_len]; omega)
  have hLC := lin_le_2000 hWsq
    (a := (pairBitEnc natEnc (pairBitEnc int2Enc natEnc) (B', ((c, si), rem))).length)
    (b := 0)
    (c := (sumBitEnc scDblEnc int2Enc
      (if decide (rem = 0) = true then Sum.inr (c, si)
       else Sum.inl (B', (sinCosDoubleStep B' (c, si), rem - 1)))).length)
    (le_trans hsL (by omega)) (by omega) (le_trans hOutL (by omega))
  dsimp only [tmScDblStep, TM2Spec.weaken]
  have hS : (TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)).timeOf (B', ((c, si), rem)) ≤ 200 * W + 200 ∧
      (TM2Spec.snd natEnc (pairBitEnc int2Enc natEnc)).spaceOf (B', ((c, si), rem)) ≤ 100 * W + 100 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hP := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hC0 := comp_ts_big (c₂ := 200) (s₂ := 60) (cT := 10 ^ 4) (cS := 3000) _ tmIsZero _ hR
    ⟨le_trans (tmIsZero_cost rem).1 (by omega), le_trans (tmIsZero_cost rem).2 (by omega)⟩
    (by simp only [boolBitEnc, List.length_singleton]; omega) (by simp only [boolBitEnc, List.length_singleton]; omega)
    (by norm_num) (by norm_num)
  have hC : (TM2Spec.comp _ tmIsZero).timeOf (B', ((c, si), rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ tmIsZero).spaceOf (B', ((c, si), rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hC0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hC0.2⟩
  have hT0 := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 10 ^ 4) (cS := 3000) _ (tmInr scDblEnc int2Enc) _ hP
    ⟨le_trans (tmInr_timeOf_le scDblEnc int2Enc (c, si)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega),
     le_trans (tmInr_spaceOf_le scDblEnc int2Enc (c, si)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)⟩
    (by simp only [sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT : (TM2Spec.comp _ (tmInr scDblEnc int2Enc)).timeOf (B', ((c, si), rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ (tmInr scDblEnc int2Enc)).spaceOf (B', ((c, si), rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hT0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hT0.2⟩
  have hN : tmScDblNext.timeOf (B', ((c, si), rem)) ≤ 11 * 10 ^ 11 * W ^ 2 + 11 * 10 ^ 11 ∧
      tmScDblNext.spaceOf (B', ((c, si), rem)) ≤ 10 ^ 6 * W + 10 ^ 6 := tmScDblNext_cost (B', ((c, si), rem))
  have hF := comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 25 * 10 ^ 11) (cS := 12 * 10 ^ 5)
    tmScDblNext (tmInl scDblEnc int2Enc) _ hN
    ⟨le_trans (tmInl_timeOf_le scDblEnc int2Enc _) (le_trans (by dsimp only; omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 300 hWsq) _)),
     le_trans (tmInl_spaceOf_le scDblEnc int2Enc _) (by dsimp only; omega)⟩
    hLF.1 hLF.2.1 (by norm_num) (by norm_num)
  exact cond_ts_big (cOut := 6 * 10 ^ 12) (sOut := 2 * 10 ^ 6) _ _ _ _ hC hT hF
    (by dsimp only; exact le_trans (by omega) hLC.2.2.1)
    (by dsimp only; exact le_trans (by omega) hLC.2.2.2) (by norm_num) (by norm_num)

attribute [irreducible] tmScDblStep

open Classical in
noncomputable def scDblMaxW (s0 : ScDblS) : ℕ :=
  if ∀ j ≤ s0.2.2, (sinCosDoubleLoop s0.1 j s0.2.1).1.natAbs ≤ 2 ^ (s0.1 + 1) ∧
      (sinCosDoubleLoop s0.1 j s0.2.1).2.natAbs ≤ 2 ^ (s0.1 + 1)
  then 4 * s0.1 + (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + s0.2.2 + 8
  else 4 ^ s0.2.2 * ((natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + 4) + s0.1 + s0.2.2 + 8

private lemma sinCosDoubleLoop_succ (B' : ℕ) :
    ∀ (j : ℕ) (p : ℤ × ℤ),
      sinCosDoubleLoop B' (j + 1) p = sinCosDoubleStep B' (sinCosDoubleLoop B' j p)
  | 0, _ => rfl
  | j + 1, _ => sinCosDoubleLoop_succ B' j _

private lemma sinCosDoubleLoop_len_le (B' : ℕ) (p0 : ℤ × ℤ) (j : ℕ) :
    (natEnc (sinCosDoubleLoop B' j p0).1.natAbs).length +
      (natEnc (sinCosDoubleLoop B' j p0).2.natAbs).length + 4 ≤
      4 ^ j * ((natEnc p0.1.natAbs).length + (natEnc p0.2.natAbs).length + 4) := by
  induction j with
  | zero => simp [sinCosDoubleLoop]
  | succ j ih =>
    rw [sinCosDoubleLoop_succ]
    have h := sinCosDoubleStep_len_le B' (sinCosDoubleLoop B' j p0)
    rw [pow_succ', mul_assoc]; omega

private def scDblInv (s0 s : ScDblS) : Prop :=
  s.1 = s0.1 ∧
  s.2.2 ≤ s0.2.2 ∧
  s.2.1 = sinCosDoubleLoop s0.1 (s0.2.2 - s.2.2) s0.2.1 ∧
  sinCosDoubleLoop s.1 s.2.2 s.2.1 = sinCosDoubleLoop s0.1 s0.2.2 s0.2.1

private lemma scDblInv_width_le (s0 s : ScDblS) (h : scDblInv s0 s) :
    (natEnc s.1).length + (natEnc s.2.1.1.natAbs).length +
      (natEnc s.2.1.2.natAbs).length + (natEnc s.2.2).length + 1 ≤ scDblMaxW s0 := by
  rcases h with ⟨h1, hrem, hp, _⟩
  have hBL : (natEnc s.1).length ≤ s0.1 := by rw [h1]; exact natEnc_length_le_self _
  have hRL : (natEnc s.2.2).length ≤ s0.2.2 := le_trans (natEnc_length_le_self _) hrem
  unfold scDblMaxW
  split_ifs with hcap
  · have hcp := hcap (s0.2.2 - s.2.2) (by omega)
    have hcL : (natEnc s.2.1.1.natAbs).length ≤ s0.1 + 2 := by
      rw [hp]; exact le_trans (natEnc_length_mono hcp.1) (natEnc_length_two_pow_le _)
    have hsL : (natEnc s.2.1.2.natAbs).length ≤ s0.1 + 2 := by
      rw [hp]; exact le_trans (natEnc_length_mono hcp.2) (natEnc_length_two_pow_le _)
    omega
  · have hlen := sinCosDoubleLoop_len_le s0.1 s0.2.1 (s0.2.2 - s.2.2)
    have hpow : 4 ^ (s0.2.2 - s.2.2) ≤ 4 ^ s0.2.2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 4 ^ (s0.2.2 - s.2.2) * ((natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + 4) ≤
        4 ^ s0.2.2 * ((natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + 4) :=
      Nat.mul_le_mul_right _ hpow
    rw [hp]; omega

private lemma scDblLoop_step_time (s0 s : ScDblS) (h : scDblInv s0 s) :
    2 * tmScDblStep.timeOf s + 4 * (scDblEnc s).length +
      4 * Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s) + 12 ≤
      15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12 := by
  have hw := scDblInv_width_le s0 s h
  have hW1 : 1 ≤ scDblMaxW s0 := by omega
  have hWsq : scDblMaxW s0 ≤ (scDblMaxW s0) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
  have hsL : (scDblEnc s).length ≤ 14 * scDblMaxW s0 + 24 := by
    simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s) ≤
      28 * scDblMaxW s0 + 36 := by
    dsimp only [scDblStepFn]; split_ifs
    · simp only [Sum.elim_inr, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := sinCosDoubleStep_len_le s.1 s.2.1
      have h2 := natEnc_length_sub_le s.2.2 1; omega
  have hsm : 4 * (scDblEnc s).length +
      4 * Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s) + 12 ≤
      3 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 3 * 10 ^ 12 := by
    have h0 : 4 * (scDblEnc s).length +
        4 * Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s) + 12 ≤
        200 * scDblMaxW s0 + 300 := by omega
    exact le_trans h0 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left 200 hWsq)
      (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num))
  have hst := le_trans (tmScDblStep_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) _)
  have h2st : 2 * tmScDblStep.timeOf s ≤ 12 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 12 * 10 ^ 12 := by
    have hm := Nat.mul_le_mul_left 2 hst
    have heq : 2 * (6 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 6 * 10 ^ 12) =
        12 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 12 * 10 ^ 12 := (fun a w => by ring) (10 ^ 12) ((scDblMaxW s0) ^ 2)
    rwa [heq] at hm
  have hre : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
  rw [hre]
  refine le_trans (Nat.add_le_add h2st hsm) ?_
  have hfin : 12 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 12 * 10 ^ 12 + (3 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 3 * 10 ^ 12) =
      15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12 := (fun a w => by ring) (10 ^ 12) ((scDblMaxW s0) ^ 2)
  rw [hfin]

private lemma scDblLoop_step_space (s0 s : ScDblS) (h : scDblInv s0 s) :
    max (tmScDblStep.spaceOf s) (max (scDblEnc s).length
      (Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s))) ≤
      2 * 10 ^ 6 * scDblMaxW s0 + 2 * 10 ^ 6 := by
  have hw := scDblInv_width_le s0 s h
  have hst := le_trans (tmScDblStep_cost s).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
  have hsL : (scDblEnc s).length ≤ 14 * scDblMaxW s0 + 24 := by
    simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (scDblEnc x').length) (fun y => (int2Enc y).length) (scDblStepFn s) ≤
      28 * scDblMaxW s0 + 36 := by
    dsimp only [scDblStepFn]; split_ifs
    · simp only [Sum.elim_inr, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := sinCosDoubleStep_len_le s.1 s.2.1
      have h2 := natEnc_length_sub_le s.2.2 1; omega
  exact max_le hst (max_le (by omega) (by omega))

noncomputable def tmSinCosDoubleLoop :
    TM2Spec scDblEnc int2Enc (fun s : ScDblS => sinCosDoubleLoop s.1 s.2.2 s.2.1) :=
  tmLoopBounded (fun s : ScDblS => sinCosDoubleLoop s.1 s.2.2 s.2.1)
    tmScDblStep
    (fun s0 => (s0.2.2 + 1) * (15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12))
    (fun s0 => 2 * 10 ^ 6 * scDblMaxW s0 + 2 * 10 ^ 6)
    (fun s0 => loopTrace_of_measure_le (scDblInv s0) (fun s => s.2.2)
      (fun _ => sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)
      (s0.2.2 + 1) (15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12)
      (2 * 10 ^ 6 * scDblMaxW s0 + 2 * 10 ^ 6)
      (fun s hs => by
        have ht := scDblLoop_step_time s0 s hs
        have hsp := scDblLoop_step_space s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hf : scDblStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at ht; exact ht
          | inr y => simp only [hf, Sum.elim_inr] at ht; exact ht
        · cases hf : scDblStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at hsp; exact hsp
          | inr y => simp only [hf, Sum.elim_inr] at hsp; exact hsp
        · rcases hs with ⟨h1, hrem, hp, hinv⟩
          dsimp only [scDblStepFn]
          split_ifs with hr0
          · rw [← hinv, hr0]; rfl
          · obtain ⟨r', hr'⟩ : ∃ r', s.2.2 = r' + 1 := ⟨s.2.2 - 1, by omega⟩
            have hsub : s0.2.2 - (s.2.2 - 1) = (s0.2.2 - s.2.2) + 1 := by omega
            refine ⟨⟨h1, by dsimp only; omega, ?_, ?_⟩, rfl, by dsimp only; omega⟩
            · rw [hsub, sinCosDoubleLoop_succ, ← hp, h1]
            · rw [← hinv, hr', Nat.add_sub_cancel]; rfl)
      s0 ⟨rfl, le_rfl, by simp [sinCosDoubleLoop], rfl⟩ (Nat.lt_succ_self _))

lemma tmSinCosDoubleLoop_cost (s0 : ScDblS)
    (hcap : ∀ j ≤ s0.2.2, (sinCosDoubleLoop s0.1 j s0.2.1).1.natAbs ≤ 2 ^ (s0.1 + 1) ∧
      (sinCosDoubleLoop s0.1 j s0.2.1).2.natAbs ≤ 2 ^ (s0.1 + 1))
    {W : ℕ} (hW : 4 * s0.1 + (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + s0.2.2 + 8 ≤ W) :
    tmSinCosDoubleLoop.timeOf s0 ≤
      2 * 10 ^ 13 * ((s0.2.2 + 1) * W ^ 2) + 2 * 10 ^ 13 * (s0.2.2 + 1) + 10 ^ 6 * W + 10 ^ 6 ∧
    tmSinCosDoubleLoop.spaceOf s0 ≤ 3 * 10 ^ 6 * W + 3 * 10 ^ 6 := by
  have hmax : scDblMaxW s0 ≤ W := by
    unfold scDblMaxW; rw [ite_eq_left_iff.mpr (fun h => (h hcap).elim)]; exact hW
  have hs0L : (scDblEnc s0).length ≤ 14 * W + 24 := by
    simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]
    have h1 := natEnc_length_le_self s0.1; have h2 := natEnc_length_le_self s0.2.2; omega
  have hOutL : (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length ≤ 10 * W + 20 := by
    have h1 := le_trans (natEnc_length_mono (hcap s0.2.2 le_rfl).1) (natEnc_length_two_pow_le _)
    have h2 := le_trans (natEnc_length_mono (hcap s0.2.2 le_rfl).2) (natEnc_length_two_pow_le _)
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmSinCosDoubleLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hsq : (scDblMaxW s0) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hmax 2
    have hstep : 15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12 ≤ 2 * 10 ^ 13 * W ^ 2 + 2 * 10 ^ 13 :=
      Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)
    have hmul := Nat.mul_le_mul_left (s0.2.2 + 1) hstep
    have hdist : (s0.2.2 + 1) * (2 * 10 ^ 13 * W ^ 2 + 2 * 10 ^ 13) =
        2 * 10 ^ 13 * ((s0.2.2 + 1) * W ^ 2) + 2 * 10 ^ 13 * (s0.2.2 + 1) :=
      (fun a c d => by ring) (2 * 10 ^ 13) (s0.2.2 + 1) (W ^ 2)
    rw [hdist] at hmul
    have hC : 4 * (scDblEnc s0).length +
        4 * (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length + 14 ≤ 10 ^ 6 * W + 10 ^ 6 := by omega
    have hL : 4 * (scDblEnc s0).length +
        (s0.2.2 + 1) * (15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12) +
        4 * (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length + 14 =
        (s0.2.2 + 1) * (15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12) +
        (4 * (scDblEnc s0).length + 4 * (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length + 14) :=
      (fun a b c d => by ring) (4 * (scDblEnc s0).length)
        ((s0.2.2 + 1) * (15 * 10 ^ 12 * (scDblMaxW s0) ^ 2 + 15 * 10 ^ 12))
        (4 * (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length) 14
    have hR : 2 * 10 ^ 13 * ((s0.2.2 + 1) * W ^ 2) + 2 * 10 ^ 13 * (s0.2.2 + 1) + 10 ^ 6 * W + 10 ^ 6 =
        (2 * 10 ^ 13 * ((s0.2.2 + 1) * W ^ 2) + 2 * 10 ^ 13 * (s0.2.2 + 1)) + (10 ^ 6 * W + 10 ^ 6) :=
      (fun a b c d => by ring) (2 * 10 ^ 13 * ((s0.2.2 + 1) * W ^ 2))
        (2 * 10 ^ 13 * (s0.2.2 + 1)) (10 ^ 6 * W) (10 ^ 6)
    rw [hL, hR]; exact Nat.add_le_add hmul hC
  · have h1 : max (2 * 10 ^ 6 * scDblMaxW s0 + 2 * 10 ^ 6)
        (max (scDblEnc s0).length (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length) ≤
        2 * 10 ^ 6 * W + 2 * 10 ^ 6 :=
      max_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmax) _) (max_le (by omega) (by omega))
    have h2 : 1 + (scDblEnc s0).length + (int2Enc (sinCosDoubleLoop s0.1 s0.2.2 s0.2.1)).length ≤
        10 ^ 6 * W + 10 ^ 6 := by omega
    have hL : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hL]
    have h3 : 2 * 10 ^ 6 * W + 2 * 10 ^ 6 + (10 ^ 6 * W + 10 ^ 6) = 3 * 10 ^ 6 * W + 3 * 10 ^ 6 :=
      (fun a w => by ring) (10 ^ 6) W
    exact le_trans (Nat.add_le_add h1 h2) (by rw [h3])

attribute [irreducible] tmSinCosDoubleLoop

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
