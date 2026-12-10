import PrimeDirichletTM2.ArithSubroutines.Transcendentals.TaylorStep

/-!
# `FinTM2` Realization of `expTaylorLoop` (`Transcendentals.ExpTaylorLoop`)

Provides `[irreducible]` `tmExpTaylorLoop` and `tmExpTaylorLoop_cost` computing
`expTaylorLoop y B' rem acc term k` in `O((rem + 1) * W^2)` time and `O(W)` space
whenever `y.natAbs ≤ 2 ^ B'`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

abbrev ExpTayS := (ℤ × ℕ) × ((ℤ × ℤ) × (ℕ × ℕ))

abbrev expTayEnc : ExpTayS → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)

private def expTayStepFn (s : ExpTayS) : ExpTayS ⊕ ℤ :=
  if s.2.2.2 = 0 then Sum.inr s.2.1.1
  else Sum.inl (s.1, ((s.2.1.1 + s.2.1.2, taylorTermStep s.1.1 s.1.2 s.2.1.2 s.2.2.1),
    (s.2.2.1 + 1, s.2.2.2 - 1)))

private noncomputable def tmExpTayAcc : TM2Spec expTayEnc intBitEnc (fun s : ExpTayS => s.2.1.1 + s.2.1.2) :=
  let mS := TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  let mAT := TM2Spec.comp mS (TM2Spec.fst int2Enc nat2Enc)
  TM2Spec.comp mAT tmIntAdd

private lemma tmExpTayAcc_cost (s : ExpTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExpTayAcc.timeOf s ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 ∧
    tmExpTayAcc.spaceOf s ≤ 6000 * W + 6000 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨acc, t⟩, ⟨k, rem⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc acc.natAbs).length +
    (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have haddL : (natEnc (acc + t).natAbs).length ≤ W := by
    have := natEnc_length_intAdd_le acc t; omega
  dsimp only [tmExpTayAcc]
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W + 300 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hAT := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 15 * 10 ^ 4) (s₂ := 3000) (cT := 4 * 10 ^ 5) (cS := 6000) _ tmIntAdd _ hAT
    ⟨le_trans (tmIntAdd_cost (acc, t)).1 (by dsimp only; omega),
     le_trans (tmIntAdd_cost (acc, t)).2 (by dsimp only; omega)⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayAcc

private noncomputable def tmExpTayIdx :
    TM2Spec expTayEnc nat2Enc (fun s : ExpTayS => (s.2.2.1 + 1, s.2.2.2 - 1)) :=
  let mS := TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  let mKR := TM2Spec.comp mS (TM2Spec.snd int2Enc nat2Enc)
  let mK1 := TM2Spec.comp (TM2Spec.comp mKR (TM2Spec.fst natEnc natEnc)) (tmAddConst 1)
  let mR1 := TM2Spec.comp (TM2Spec.comp mKR (TM2Spec.snd natEnc natEnc)) (tmSubConst 1)
  TM2Spec.pair mK1 mR1

private lemma tmExpTayIdx_cost (s : ExpTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExpTayIdx.timeOf s ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 ∧
    tmExpTayIdx.spaceOf s ≤ 2 * 10 ^ 4 * W + 2 * 10 ^ 4 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨acc, t⟩, ⟨k, rem⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc acc.natAbs).length +
    (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  dsimp only [tmExpTayIdx]
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W + 300 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hKR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hKR
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 3 * 10 ^ 4) (cS := 5000) _ (tmAddConst 1) _ hK
    ⟨le_trans (tmAddConst_cost 1 k).1 (by omega), le_trans (tmAddConst_cost 1 k).2 (by omega)⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hKR
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 3 * 10 ^ 4) (cS := 5000) _ (tmSubConst 1) _ hR
    ⟨le_trans (tmSubConst_cost 1 rem).1 (by omega), le_trans (tmSubConst_cost 1 rem).2 (by omega)⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 2 * 10 ^ 5) (cS := 2 * 10 ^ 4) _ _ _ hK1 hR1
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayIdx

private noncomputable def tmExpTayNextTerm :
    TM2Spec expTayEnc intBitEnc (fun s : ExpTayS => taylorTermStep s.1.1 s.1.2 s.2.1.2 s.2.2.1) :=
  let mF := TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  let mS := TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  let mT := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.fst int2Enc nat2Enc)) (TM2Spec.snd intBitEnc intBitEnc)
  let mK := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd int2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  TM2Spec.comp (TM2Spec.pair mF (TM2Spec.pair mT mK)) tmTaylorTermStep

private lemma tmExpTayNextTerm_cost (s : ExpTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExpTayNextTerm.timeOf s ≤ 2 * 10 ^ 12 * W ^ 2 + 2 * 10 ^ 12 ∧
    tmExpTayNextTerm.spaceOf s ≤ 2 * 10 ^ 6 * W + 2 * 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨acc, t⟩, ⟨k, rem⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc acc.natAbs).length +
    (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length ≤ 60 * W + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  dsimp only [tmExpTayNextTerm]
  have hF : (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W + 300 ∧
      (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W + 300 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hAT := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hAT
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hKR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hKR
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hTK := pair_ts_big (cT := 5 * 10 ^ 4) (cS := 8000) _ _ _ hT hK
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg := pair_ts_big (cT := 15 * 10 ^ 4) (cS := 15000) _ _ _ hF hTK
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgSq : (TM2Spec.pair _ _).timeOf ((y, B'), ((acc, t), (k, rem))) ≤ 15 * 10 ^ 4 * W ^ 2 + 15 * 10 ^ 4 ∧
      (TM2Spec.pair _ _).spaceOf ((y, B'), ((acc, t), (k, rem))) ≤ 15000 * W + 15000 :=
    ⟨le_trans hArg.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArg.2⟩
  have hTS := tmTaylorTermStep_cost ((y, B'), (t, k))
  dsimp only at hTS
  have hTSW : (natEnc y.natAbs).length + (natEnc B').length + (natEnc t.natAbs).length + (natEnc k).length + 1 ≤ W := by omega
  have hTS2 : tmTaylorTermStep.timeOf ((y, B'), (t, k)) ≤ 5 * 10 ^ 11 * W ^ 2 + 5 * 10 ^ 11 ∧
      tmTaylorTermStep.spaceOf ((y, B'), (t, k)) ≤ 5 * 10 ^ 5 * W + 5 * 10 ^ 5 :=
    ⟨le_trans hTS.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTSW 2)) _),
     le_trans hTS.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hTSW) _)⟩
  have hLL := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := (taylorStepInEnc ((y, B'), (t, k))).length)
    (c := (intBitEnc (taylorTermStep y B' t k)).length)
    (by omega)
    (by simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega)
  exact comp_ts_big (c₂ := 5 * 10 ^ 11) (s₂ := 5 * 10 ^ 5) (cT := 2 * 10 ^ 12) (cS := 2 * 10 ^ 6)
    _ tmTaylorTermStep _ hArgSq hTS2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayNextTerm

private noncomputable def tmExpTayNext : TM2Spec expTayEnc expTayEnc
    (fun s : ExpTayS => (s.1, ((s.2.1.1 + s.2.1.2, taylorTermStep s.1.1 s.1.2 s.2.1.2 s.2.2.1),
      (s.2.2.1 + 1, s.2.2.2 - 1)))) :=
  let mF := TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  TM2Spec.pair mF (TM2Spec.pair (TM2Spec.pair tmExpTayAcc tmExpTayNextTerm) tmExpTayIdx)

private lemma tmExpTayNext_cost (s : ExpTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExpTayNext.timeOf s ≤ 3 * 10 ^ 13 * W ^ 2 + 3 * 10 ^ 13 ∧
    tmExpTayNext.spaceOf s ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨acc, t⟩, ⟨k, rem⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc acc.natAbs).length +
    (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length ≤ 60 * W + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have haddL : (natEnc (acc + t).natAbs).length ≤ W := by
    have := natEnc_length_intAdd_le acc t; omega
  have htermL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  dsimp only [tmExpTayNext]
  have hF : (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W ^ 2 + 300 ∧
      (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), by omega⟩
  have hAcc0 := tmExpTayAcc_cost ((y, B'), ((acc, t), (k, rem)))
  dsimp only at hAcc0
  have hAcc : tmExpTayAcc.timeOf ((y, B'), ((acc, t), (k, rem))) ≤ 4 * 10 ^ 5 * W ^ 2 + 4 * 10 ^ 5 ∧
      tmExpTayAcc.spaceOf ((y, B'), ((acc, t), (k, rem))) ≤ 6000 * W + 6000 :=
    ⟨le_trans hAcc0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hAcc0.2⟩
  have hIdx0 := tmExpTayIdx_cost ((y, B'), ((acc, t), (k, rem)))
  dsimp only at hIdx0
  have hIdx : tmExpTayIdx.timeOf ((y, B'), ((acc, t), (k, rem))) ≤ 2 * 10 ^ 5 * W ^ 2 + 2 * 10 ^ 5 ∧
      tmExpTayIdx.spaceOf ((y, B'), ((acc, t), (k, rem))) ≤ 2 * 10 ^ 4 * W + 2 * 10 ^ 4 :=
    ⟨le_trans hIdx0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hIdx0.2⟩
  have hNT := tmExpTayNextTerm_cost ((y, B'), ((acc, t), (k, rem)))
  dsimp only at hNT
  have hL1 := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := (intBitEnc (acc + t)).length)
    (c := (intBitEnc (taylorTermStep y B' t k)).length)
    (by omega) (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hP1 := pair_ts_big (cT := 5 * 10 ^ 12) (cS := 21 * 10 ^ 5) tmExpTayAcc tmExpTayNextTerm _ hAcc hNT
    hL1.2.2.1 hL1.2.2.2 (by norm_num) (by norm_num)
  have hL2 := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := (int2Enc (acc + t, taylorTermStep y B' t k)).length)
    (c := (nat2Enc (k + 1, rem - 1)).length)
    (by omega)
    (by rw [int2Enc_length]; dsimp only; omega)
    (by simp only [nat2Enc, pairBitEnc_length]; omega)
  have hP2 := pair_ts_big (cT := 11 * 10 ^ 12) (cS := 23 * 10 ^ 5) _ tmExpTayIdx _ hP1 hIdx
    hL2.2.2.1 hL2.2.2.2 (by norm_num) (by norm_num)
  have hL3 := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := (pairBitEnc intBitEnc natEnc (y, B')).length)
    (c := (pairBitEnc int2Enc nat2Enc ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1))).length)
    (by omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
  exact pair_ts_big (cT := 3 * 10 ^ 13) (cS := 5 * 10 ^ 6) _ _ _ hF hP2
    hL3.2.2.1 hL3.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayNext

private noncomputable def tmExpTayStep :
    TM2Spec expTayEnc (sumBitEnc expTayEnc intBitEnc) expTayStepFn :=
  let mS := TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)
  let mRem := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd int2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mAcc := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.fst int2Enc nat2Enc)) (TM2Spec.fst intBitEnc intBitEnc)
  let mC := TM2Spec.comp mRem tmIsZero
  let mT := TM2Spec.comp mAcc (tmInr expTayEnc intBitEnc)
  let mF := TM2Spec.comp tmExpTayNext (tmInl expTayEnc intBitEnc)
  let m := TM2Spec.cond mC mT mF
  m.weaken (fun s => by unfold expTayStepFn; by_cases h : s.2.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpTayStep_cost (s : ExpTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExpTayStep.timeOf s ≤ 2 * 10 ^ 14 * W ^ 2 + 2 * 10 ^ 14 ∧
    tmExpTayStep.spaceOf s ≤ 8 * 10 ^ 6 * W + 8 * 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨acc, t⟩, ⟨k, rem⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc acc.natAbs).length +
    (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length ≤ 60 * W + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have haddL : (natEnc (acc + t).natAbs).length ≤ W := by
    have := natEnc_length_intAdd_le acc t; omega
  have htermL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hNextL : (expTayEnc ((y, B'), ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1)))).length ≤ 60 * W + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpTayStep, TM2Spec.weaken]
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).timeOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 300 * W + 300 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc nat2Enc)).spaceOf
      ((y, B'), ((acc, t), (k, rem))) ≤ 200 * W + 200 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hKR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hKR
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hC := comp_ts_big (c₂ := 200) (s₂ := 50) (cT := 3 * 10 ^ 4) (cS := 5000) _ tmIsZero _ hR
    ⟨le_trans (tmIsZero_cost rem).1 (by omega), le_trans (tmIsZero_cost rem).2 (by omega)⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, boolBitEnc, List.length_singleton]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, boolBitEnc, List.length_singleton]; omega)
    (by norm_num) (by norm_num)
  have hAT := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hAcc := comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ _ _ hAT
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 20) (s₂ := 20) (cT := 3 * 10 ^ 4) (cS := 5000) _ _ _ hAcc
    ⟨le_trans (tmInr_timeOf_le expTayEnc intBitEnc acc) (by rw [intBitEnc_length]; omega),
     le_trans (tmInr_spaceOf_le expTayEnc intBitEnc acc) (by rw [intBitEnc_length]; omega)⟩
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, sumBitEnc_inr_len, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, sumBitEnc_inr_len, intBitEnc_length]; omega)
    (by norm_num) (by norm_num)
  have hN := tmExpTayNext_cost ((y, B'), ((acc, t), (k, rem)))
  dsimp only at hN
  have hCsq : (TM2Spec.comp _ tmIsZero).timeOf ((y, B'), ((acc, t), (k, rem))) ≤ 3 * 10 ^ 4 * W ^ 2 + 3 * 10 ^ 4 ∧
      (TM2Spec.comp _ tmIsZero).spaceOf ((y, B'), ((acc, t), (k, rem))) ≤ 5000 * W + 5000 :=
    ⟨le_trans hC.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hC.2⟩
  have hTsq : (TM2Spec.comp _ (tmInr expTayEnc intBitEnc)).timeOf ((y, B'), ((acc, t), (k, rem))) ≤
      3 * 10 ^ 4 * W ^ 2 + 3 * 10 ^ 4 ∧
      (TM2Spec.comp _ (tmInr expTayEnc intBitEnc)).spaceOf ((y, B'), ((acc, t), (k, rem))) ≤
      5000 * W + 5000 :=
    ⟨le_trans hT.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hT.2⟩
  have hLF := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := (expTayEnc ((y, B'), ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1)))).length)
    (c := (sumBitEnc expTayEnc intBitEnc (Sum.inl ((y, B'), ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1))))).length)
    (by omega) (by omega) (by rw [sumBitEnc_inl_len]; omega)
  have hF := comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 7 * 10 ^ 13) (cS := 55 * 10 ^ 5)
    tmExpTayNext _ _ hN
    ⟨le_trans (tmInl_timeOf_le expTayEnc intBitEnc _)
        (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _)),
     le_trans (tmInl_spaceOf_le expTayEnc intBitEnc _) (by dsimp only; omega)⟩
    hLF.1 hLF.2.1 (by norm_num) (by norm_num)
  have hOutL : (sumBitEnc expTayEnc intBitEnc
      (if decide (rem = 0) = true then Sum.inr acc
       else Sum.inl ((y, B'), ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1))))).length ≤ 60 * W + 62 := by
    by_cases h : rem = 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      sumBitEnc_inr_len, sumBitEnc_inl_len, intBitEnc_length] <;> omega
  have hLL := lin_le_2000 hWsq
    (a := (expTayEnc ((y, B'), ((acc, t), (k, rem)))).length)
    (b := 0)
    (c := (sumBitEnc expTayEnc intBitEnc
      (if decide (rem = 0) = true then Sum.inr acc
       else Sum.inl ((y, B'), ((acc + t, taylorTermStep y B' t k), (k + 1, rem - 1))))).length)
    (by omega) (by omega) (by omega)
  exact cond_ts_big (cOut := 2 * 10 ^ 14) (sOut := 8 * 10 ^ 6) _ _ _ ((y, B'), ((acc, t), (k, rem)))
    hCsq hTsq hF
    (by dsimp only; exact le_trans (by dsimp only [expTayEnc]; omega) hLL.2.2.1)
    (by dsimp only; exact le_trans (by dsimp only [expTayEnc]; omega) hLL.2.2.2)
    (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayStep

def expTayMaxW (s0 : ExpTayS) : ℕ :=
  let base := (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
    (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
    (natEnc s0.2.2.1).length + s0.2.2.2 + 8
  if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 8 * base else 8 * ((s0.2.2.2 + 1) * base)

private def expTayInv (s0 s : ExpTayS) : Prop :=
  s.1 = s0.1 ∧
  s.2.2.2 ≤ s0.2.2.2 ∧
  s.2.2.1 = s0.2.2.1 + (s0.2.2.2 - s.2.2.2) ∧
  (s0.1.1.natAbs ≤ 2 ^ s0.1.2 →
    s.2.1.2.natAbs ≤ s0.2.1.2.natAbs + 2 * (s0.2.2.2 - s.2.2.2) ∧
    s.2.1.1.natAbs ≤ s0.2.1.1.natAbs + (s0.2.2.2 - s.2.2.2) * (s0.2.1.2.natAbs + 2 * s0.2.2.2)) ∧
  (natEnc s.2.1.2.natAbs).length ≤
    (natEnc s0.2.1.2.natAbs).length + (s0.2.2.2 - s.2.2.2) * ((natEnc s0.1.1.natAbs).length + 2) ∧
  (natEnc s.2.1.1.natAbs).length ≤
    max (natEnc s0.2.1.1.natAbs).length
      ((natEnc s0.2.1.2.natAbs).length + s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2)) +
      (s0.2.2.2 - s.2.2.2) ∧
  expTaylorLoop s.1.1 s.1.2 s.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 =
    expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1

private lemma expTayInv_width_le (s0 s : ExpTayS) (h : expTayInv s0 s) :
    (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
    (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
    (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1 ≤ expTayMaxW s0 := by
  rcases h with ⟨h1, hrem, hk, hsmall, htL, haL, _⟩
  rw [h1]
  set base := (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
    (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
    (natEnc s0.2.2.1).length + s0.2.2.2 + 8
  have hkL : (natEnc s.2.2.1).length ≤ (natEnc s0.2.2.1).length + s0.2.2.2 + 1 := by
    rw [hk]
    have hadd := natEnc_length_add_le s0.2.2.1 (s0.2.2.2 - s.2.2.2)
    have hle := natEnc_length_le_self (s0.2.2.2 - s.2.2.2)
    clear hsmall htL haL; omega
  have hrL : (natEnc s.2.2.2).length ≤ s0.2.2.2 := le_trans (natEnc_length_le_self _) hrem
  dsimp only [expTayMaxW]
  split_ifs with hy
  · rcases hsmall hy with ⟨ht, ha⟩
    have h2rL : (natEnc (2 * s0.2.2.2)).length ≤ s0.2.2.2 + 1 :=
      le_trans (natEnc_length_two_mul_le _) (by have := natEnc_length_le_self s0.2.2.2; omega)
    have htL' : (natEnc s.2.1.2.natAbs).length ≤ (natEnc s0.2.1.2.natAbs).length + s0.2.2.2 + 2 := by
      have hm := natEnc_length_mono (le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _))
      have hadd := natEnc_length_add_le s0.2.1.2.natAbs (2 * s0.2.2.2)
      clear hsmall hy ht ha htL haL; omega
    have haL' : (natEnc s.2.1.1.natAbs).length ≤ (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length + 2 * s0.2.2.2 + 4 := by
      have hm := natEnc_length_mono (le_trans ha (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
      have hadd := natEnc_length_add_le s0.2.1.1.natAbs (s0.2.2.2 * (s0.2.1.2.natAbs + 2 * s0.2.2.2))
      have hmul := natEnc_length_mul_le s0.2.2.2 (s0.2.1.2.natAbs + 2 * s0.2.2.2)
      have hadd2 := natEnc_length_add_le s0.2.1.2.natAbs (2 * s0.2.2.2)
      have hrl := natEnc_length_le_self s0.2.2.2
      clear hsmall hy ht ha htL haL; omega
    clear hsmall hy ht ha htL haL
    omega
  · have hm1 : (s0.2.2.2 - s.2.2.2) * ((natEnc s0.1.1.natAbs).length + 2) ≤
        s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hm2 : s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2) ≤ (s0.2.2.2 + 1) * base :=
      Nat.mul_le_mul (Nat.le_succ _) (by clear hsmall hy htL haL hm1; dsimp only [base]; omega)
    have hbase : base ≤ (s0.2.2.2 + 1) * base := Nat.le_mul_of_pos_left base (Nat.succ_pos _)
    have ht1 : (natEnc s.2.1.2.natAbs).length ≤ base + (s0.2.2.2 + 1) * base :=
      le_trans htL (Nat.add_le_add (by clear hsmall hy htL haL hm1 hm2 hbase; dsimp only [base]; omega)
        (le_trans hm1 hm2))
    have ha1 : (natEnc s.2.1.1.natAbs).length ≤ 2 * ((s0.2.2.2 + 1) * base) + base := by
      have hmax : max (natEnc s0.2.1.1.natAbs).length
          ((natEnc s0.2.1.2.natAbs).length + s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2)) ≤
          2 * ((s0.2.2.2 + 1) * base) := by
        refine max_le (le_trans (le_trans (by clear hsmall hy htL haL hm1 hm2 hbase ht1; dsimp only [base]; omega) hbase)
          (Nat.le_mul_of_pos_left _ (by decide))) ?_
        have h1 : (natEnc s0.2.1.2.natAbs).length ≤ (s0.2.2.2 + 1) * base :=
          le_trans (by clear hsmall hy htL haL hm1 hm2 hbase ht1; dsimp only [base]; omega) hbase
        rw [two_mul]; exact Nat.add_le_add h1 hm2
      exact le_trans haL (Nat.add_le_add hmax
        (le_trans (Nat.sub_le _ _) (by clear hsmall hy htL haL hm1 hm2 hbase ht1 hmax; dsimp only [base]; omega)))
    have hrest : (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
        (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1 ≤ 3 * base := by
      clear hsmall hy htL haL hm1 hm2 ht1 ha1 hbase; dsimp only [base]; omega
    change (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1 ≤ 8 * ((s0.2.2.2 + 1) * base)
    have hsum1 : (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
        (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
        (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1 =
        ((natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
         (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1) +
        (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length := by ring
    rw [hsum1]
    have h1 : ((natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
        (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1) +
        (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length ≤
        3 * base + (2 * ((s0.2.2.2 + 1) * base) + base) + (base + (s0.2.2.2 + 1) * base) :=
      Nat.add_le_add (Nat.add_le_add hrest ha1) ht1
    refine le_trans h1 ?_
    generalize (s0.2.2.2 + 1) * base = P at hbase ⊢
    clear hsmall hy htL haL hm1 hm2 ht1 ha1 hrest hkL hrL hk hrem h1
    omega

private lemma expTayLoop_step_time (s0 s : ExpTayS) (h : expTayInv s0 s) :
    2 * tmExpTayStep.timeOf s + 4 * (expTayEnc s).length +
      4 * Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s) + 12 ≤
      5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14 := by
  have hw := expTayInv_width_le s0 s h
  have hW1 : 1 ≤ expTayMaxW s0 := by clear h; omega
  have hWsq : expTayMaxW s0 ≤ (expTayMaxW s0) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
  have hsL : (expTayEnc s).length ≤ 60 * expTayMaxW s0 + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s) ≤
      60 * expTayMaxW s0 + 60 := by
    dsimp only [expTayStepFn]; split_ifs
    · simp only [Sum.elim_inr, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := natEnc_length_intAdd_le s.2.1.1 s.2.1.2
      have h2 := natEnc_length_taylorTermStep_le s.1.1 s.1.2 s.2.1.2 s.2.2.1
      have h3 := natEnc_length_succ_le s.2.2.1
      have h4 := natEnc_length_sub_le s.2.2.2 1; omega
  have hst := le_trans (tmExpTayStep_cost s).1
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) _)
  have h2st : 2 * tmExpTayStep.timeOf s ≤ 4 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 4 * 10 ^ 14 := by
    have hmul := Nat.mul_le_mul_left 2 hst
    have heq : 2 * (2 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 2 * 10 ^ 14) =
        4 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 4 * 10 ^ 14 := (fun a w => by ring) (10 ^ 14) ((expTayMaxW s0) ^ 2)
    rwa [heq] at hmul
  have hsm : 4 * (expTayEnc s).length +
      4 * Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s) + 12 ≤
      10 ^ 14 * (expTayMaxW s0) ^ 2 + 10 ^ 14 := by
    have h0 : 4 * (expTayEnc s).length +
        4 * Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s) + 12 ≤
        600 * expTayMaxW s0 + 600 := by clear h hw hWsq hst h2st; omega
    exact le_trans h0 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left 600 hWsq)
      (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num))
  have hre : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
  rw [hre]
  refine le_trans (Nat.add_le_add h2st hsm) ?_
  have hfin : 4 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 4 * 10 ^ 14 + (10 ^ 14 * (expTayMaxW s0) ^ 2 + 10 ^ 14) =
      5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14 := (fun a w => by ring) (10 ^ 14) ((expTayMaxW s0) ^ 2)
  rw [hfin]

private lemma expTayLoop_step_space (s0 s : ExpTayS) (h : expTayInv s0 s) :
    max (tmExpTayStep.spaceOf s) (max (expTayEnc s).length
      (Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s))) ≤
      8 * 10 ^ 6 * expTayMaxW s0 + 8 * 10 ^ 6 := by
  have hw := expTayInv_width_le s0 s h
  have hst := le_trans (tmExpTayStep_cost s).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
  have hsL : (expTayEnc s).length ≤ 60 * expTayMaxW s0 + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (expTayEnc x').length) (fun y => (intBitEnc y).length) (expTayStepFn s) ≤
      60 * expTayMaxW s0 + 60 := by
    dsimp only [expTayStepFn]; split_ifs
    · simp only [Sum.elim_inr, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := natEnc_length_intAdd_le s.2.1.1 s.2.1.2
      have h2 := natEnc_length_taylorTermStep_le s.1.1 s.1.2 s.2.1.2 s.2.2.1
      have h3 := natEnc_length_succ_le s.2.2.1
      have h4 := natEnc_length_sub_le s.2.2.2 1; omega
  exact max_le hst (max_le (by clear h hw hst; omega) (by clear h hw hst; omega))

private lemma expTayLoop_step_inv (s0 s : ExpTayS) (h : expTayInv s0 s) :
    match expTayStepFn s with
    | .inr y => y = expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1
    | .inl s' => expTayInv s0 s' ∧
        (expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 =
          expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1) ∧
        s'.2.2.2 < s.2.2.2 := by
  rcases h with ⟨h1, hrem, hk, hsmall, htL, haL, hinv⟩
  dsimp only [expTayStepFn]
  split_ifs with hr0
  · rw [← hinv, hr0]; rfl
  · obtain ⟨r', hr'⟩ : ∃ r', s.2.2.2 = r' + 1 := ⟨s.2.2.2 - 1, by clear hsmall htL haL hinv; omega⟩
    have hsub : s0.2.2.2 - (s.2.2.2 - 1) = (s0.2.2.2 - s.2.2.2) + 1 := by clear hsmall htL haL hinv; omega
    have hinv' : expTaylorLoop s.1.1 s.1.2 (s.2.2.2 - 1) (s.2.1.1 + s.2.1.2)
        (taylorTermStep s.1.1 s.1.2 s.2.1.2 s.2.2.1) (s.2.2.1 + 1) =
        expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 := by
      rw [← hinv, hr', Nat.add_sub_cancel]; rfl
    refine ⟨⟨h1, by clear hsmall htL haL hinv hinv'; dsimp only; omega,
        by clear hsmall htL haL hinv hinv'; dsimp only; omega, ?_, ?_, ?_, hinv'⟩,
      rfl, by clear hsmall htL haL hinv hinv'; dsimp only; omega⟩
    · intro hy
      rcases hsmall hy with ⟨ht, ha⟩
      have h1' : s.1.1.natAbs ≤ 2 ^ s.1.2 := by rw [h1]; exact hy
      have ht' := taylorTermStep_natAbs_le_of_le s.1.1 s.1.2 s.2.1.2 s.2.2.1 h1'
      have ha' := Int.natAbs_add_le s.2.1.1 s.2.1.2
      dsimp only; rw [hsub]
      constructor
      · exact le_trans ht' (le_trans (Nat.add_le_add_right ht 2) (by rw [mul_add, mul_one, Nat.add_assoc]))
      · rw [add_mul, one_mul, ← Nat.add_assoc]
        have ht2 : s.2.1.2.natAbs ≤ s0.2.1.2.natAbs + 2 * s0.2.2.2 :=
          le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)
        exact le_trans ha' (Nat.add_le_add ha ht2)
    · have hts := natEnc_length_taylorTermStep_le s.1.1 s.1.2 s.2.1.2 s.2.2.1
      dsimp only; rw [h1] at hts ⊢; rw [hsub, add_mul, one_mul, ← Nat.add_assoc]
      exact le_trans hts (by rw [Nat.add_assoc]; exact Nat.add_le_add_right htL _)
    · have hadd := natEnc_length_intAdd_le s.2.1.1 s.2.1.2
      have hm1 : (s0.2.2.2 - s.2.2.2) * ((natEnc s0.1.1.natAbs).length + 2) ≤
          s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      dsimp only; rw [hsub, ← Nat.add_assoc]
      have ht_le : (natEnc s.2.1.2.natAbs).length ≤
          max (natEnc s0.2.1.1.natAbs).length
            ((natEnc s0.2.1.2.natAbs).length + s0.2.2.2 * ((natEnc s0.1.1.natAbs).length + 2)) +
          (s0.2.2.2 - s.2.2.2) :=
        le_trans (le_trans htL (Nat.add_le_add_left hm1 _)) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
      exact le_trans hadd (Nat.add_le_add_right (max_le haL ht_le) 1)

noncomputable def tmExpTaylorLoop :
    TM2Spec expTayEnc intBitEnc
      (fun s : ExpTayS => expTaylorLoop s.1.1 s.1.2 s.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1) :=
  tmLoopBounded (fun s : ExpTayS => expTaylorLoop s.1.1 s.1.2 s.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1)
    tmExpTayStep
    (fun s0 => (s0.2.2.2 + 1) * (5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14))
    (fun s0 => 8 * 10 ^ 6 * expTayMaxW s0 + 8 * 10 ^ 6)
    (fun s0 => loopTrace_of_measure_le (expTayInv s0) (fun s => s.2.2.2)
      (fun _ => expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1)
      (s0.2.2.2 + 1) (5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14)
      (8 * 10 ^ 6 * expTayMaxW s0 + 8 * 10 ^ 6)
      (fun s hs => by
        have ht := expTayLoop_step_time s0 s hs
        have hsp := expTayLoop_step_space s0 s hs
        have hi := expTayLoop_step_inv s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hf : expTayStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at ht; exact ht
          | inr y => simp only [hf, Sum.elim_inr] at ht; exact ht
        · cases hf : expTayStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at hsp; exact hsp
          | inr y => simp only [hf, Sum.elim_inr] at hsp; exact hsp
        · cases hf : expTayStepFn s with
          | inl x' => simp only [hf] at hi ⊢; exact hi
          | inr y => simp only [hf] at hi ⊢; exact hi)
      s0 ⟨rfl, le_rfl, by simp, fun _ => by simp, by simp, by simp, rfl⟩ (Nat.lt_succ_self _))

lemma tmExpTaylorLoop_cost (s0 : ExpTayS) (hy : s0.1.1.natAbs ≤ 2 ^ s0.1.2)
    {W : ℕ} (hW : (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
      (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
      (natEnc s0.2.2.1).length + s0.2.2.2 + 8 ≤ W)
    (hOut : (natEnc (expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1).natAbs).length ≤ 8 * W) :
    tmExpTaylorLoop.timeOf s0 ≤ 10 ^ 17 * ((s0.2.2.2 + 1) * W ^ 2) + 10 ^ 17 * (s0.2.2.2 + 1) + 10 ^ 6 * W + 10 ^ 6 ∧
    tmExpTaylorLoop.spaceOf s0 ≤ 10 ^ 8 * W + 10 ^ 8 := by
  have hmax : expTayMaxW s0 ≤ 8 * W := by
    unfold expTayMaxW; rw [ite_eq_left_iff.mpr (fun h => (h hy).elim)]; clear hy; omega
  have hs0L : (expTayEnc s0).length ≤ 60 * W + 60 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
    have := natEnc_length_le_self s0.2.2.2; clear hy; omega
  have hC : 4 * (expTayEnc s0).length +
      4 * (intBitEnc (expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1)).length + 14 ≤
      10 ^ 6 * W + 10 ^ 6 := by
    rw [intBitEnc_length]; clear hy; omega
  have hS2 : 1 + (expTayEnc s0).length +
      ((natEnc (expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1).natAbs).length + 1) ≤
      10 ^ 6 * W + 10 ^ 6 := by clear hy; omega
  dsimp only [tmExpTaylorLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hsq : (expTayMaxW s0) ^ 2 ≤ 64 * W ^ 2 := by
      have := Nat.pow_le_pow_left hmax 2; rwa [mul_pow] at this
    have hstep : 5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14 ≤ 32 * 10 ^ 15 * W ^ 2 + 5 * 10 ^ 14 := by
      refine Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hsq) ?_) _
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    have hmul := Nat.mul_le_mul_left (s0.2.2.2 + 1) hstep
    have hdist : (s0.2.2.2 + 1) * (32 * 10 ^ 15 * W ^ 2 + 5 * 10 ^ 14) =
        32 * 10 ^ 15 * ((s0.2.2.2 + 1) * W ^ 2) + 5 * 10 ^ 14 * (s0.2.2.2 + 1) :=
      (fun a b c d => by ring) (10 ^ 15) (10 ^ 14) (s0.2.2.2 + 1) (W ^ 2)
    have hT : (s0.2.2.2 + 1) * (5 * 10 ^ 14 * (expTayMaxW s0) ^ 2 + 5 * 10 ^ 14) ≤
        10 ^ 17 * ((s0.2.2.2 + 1) * W ^ 2) + 10 ^ 17 * (s0.2.2.2 + 1) := by
      rw [hdist] at hmul
      exact le_trans hmul (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num))
        (Nat.mul_le_mul_right _ (by norm_num)))
    have hL : ∀ a b c d : ℕ, a + b + c + d = b + (a + c + d) := fun _ _ _ _ => by ring
    have hR : ∀ a b c d : ℕ, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ => by ring
    rw [hL, hR]; exact Nat.add_le_add hT hC
  · rw [intBitEnc_length]
    have h1 : max (8 * 10 ^ 6 * expTayMaxW s0 + 8 * 10 ^ 6)
        (max (expTayEnc s0).length ((natEnc (expTaylorLoop s0.1.1 s0.1.2 s0.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1).natAbs).length + 1)) ≤
        64 * 10 ^ 6 * W + 8 * 10 ^ 6 := by
      refine max_le (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hmax)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num))) _) ?_
      exact max_le (by clear hy hC hS2; omega) (by clear hy hC hS2; omega)
    have hL : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hL]
    have h3 : 64 * 10 ^ 6 * W + 8 * 10 ^ 6 + (10 ^ 6 * W + 10 ^ 6) = 65 * 10 ^ 6 * W + 9 * 10 ^ 6 :=
      (fun a w => by ring) (10 ^ 6) W
    exact le_trans (Nat.add_le_add h1 hS2) (by rw [h3]; exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))

attribute [irreducible] tmExpTaylorLoop

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
