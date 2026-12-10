import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SinCosAcc

/-!
# `FinTM2` Realization of `sinCosTaylorLoop` (`Transcendentals.SinCosTaylorLoop`)

Provides `[irreducible]` `tmSinCosTaylorLoop` (`O((rem + 1) * W^2)` time, `O(W)` space
whenever `y.natAbs ≤ 2 ^ B'`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

private noncomputable def tmScTayNext :
    TM2Spec scTayEnc scTayEnc (fun s : ScTayS =>
      (s.1, (sinCosAccStep s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1,
        (taylorTermStep s.1.1 s.1.2 s.2.2.1 s.2.2.2.1, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))))) :=
  TM2Spec.pair tmScP_yB (TM2Spec.pair tmScTayAcc (TM2Spec.pair tmScTayTerm tmScTayIdx))

private lemma tmScTayNext_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    tmScTayNext.timeOf s ≤ 3 * 10 ^ 13 * W ^ 2 + 3 * 10 ^ 13 ∧
    tmScTayNext.spaceOf s ≤ 3 * 10 ^ 6 * W + 3 * 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length ≤ 24 * W + 40 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have haccL := sinCosAccStep_len_le c si t k
  have htL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hL1 := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := (intBitEnc (taylorTermStep y B' t k)).length)
    (c := (nat2Enc (k + 1, rem - 1)).length)
    (le_trans hsL (by omega)) (by rw [intBitEnc_length]; omega)
    (by simp only [nat2Enc, pairBitEnc_length]; omega)
  have hL2 := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := (int2Enc (sinCosAccStep c si t k)).length)
    (c := (pairBitEnc intBitEnc nat2Enc (taylorTermStep y B' t k, (k + 1, rem - 1))).length)
    (le_trans hsL (by omega))
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
  have hL3 := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := (pairBitEnc intBitEnc natEnc (y, B')).length)
    (c := (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc)
      (sinCosAccStep c si t k, (taylorTermStep y B' t k, (k + 1, rem - 1)))).length)
    (le_trans hsL (by omega))
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
  have hp := tmScP_cost ((y, B'), ((c, si), (t, (k, rem)))); dsimp only at hp
  have h1 : tmScP_yB.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 400 * W ^ 2 + 400 ∧
      tmScP_yB.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 300 * W + 300 :=
    ⟨le_trans hp.1.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hWsq) _), hp.1.2⟩
  have hAcc0 := tmScTayAcc_cost ((y, B'), ((c, si), (t, (k, rem))))
  have hAcc : tmScTayAcc.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 10 ^ 8 * W ^ 2 + 10 ^ 8 ∧
      tmScTayAcc.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 5 * 10 ^ 5 * W + 5 * 10 ^ 5 :=
    ⟨le_trans hAcc0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hAcc0.2⟩
  have hTerm : tmScTayTerm.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 2 * 10 ^ 12 * W ^ 2 + 2 * 10 ^ 12 ∧
      tmScTayTerm.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 10 ^ 6 * W + 10 ^ 6 :=
    tmScTayTerm_cost ((y, B'), ((c, si), (t, (k, rem))))
  have hIdx0 := tmScTayIdx_cost ((y, B'), ((c, si), (t, (k, rem))))
  have hIdx : tmScTayIdx.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4 * 10 ^ 5 * W ^ 2 + 4 * 10 ^ 5 ∧
      tmScTayIdx.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 :=
    ⟨le_trans hIdx0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hIdx0.2⟩
  have hP1 := pair_ts_big (cT := 5 * 10 ^ 12) (cS := 12 * 10 ^ 5) tmScTayTerm tmScTayIdx _ hTerm hIdx
    hL1.2.2.1 hL1.2.2.2 (by norm_num) (by norm_num)
  have hP2 := pair_ts_big (cT := 11 * 10 ^ 12) (cS := 2 * 10 ^ 6) tmScTayAcc _ _ hAcc hP1
    hL2.2.2.1 hL2.2.2.2 (by norm_num) (by norm_num)
  dsimp only [tmScTayNext]
  exact pair_ts_big (cT := 3 * 10 ^ 13) (cS := 3 * 10 ^ 6) tmScP_yB _ _ h1 hP2
    hL3.2.2.1 hL3.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmScTayNext

private noncomputable def tmScTayStep :
    TM2Spec scTayEnc (sumBitEnc scTayEnc int2Enc) scTayStepFn :=
  let mC := TM2Spec.comp tmScP_r tmIsZero
  let mT := TM2Spec.comp tmScP_cs (tmInr scTayEnc int2Enc)
  let mF := TM2Spec.comp tmScTayNext (tmInl scTayEnc int2Enc)
  let m := TM2Spec.cond mC mT mF
  m.weaken (fun s => by unfold scTayStepFn; by_cases h : s.2.2.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScTayStep_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    tmScTayStep.timeOf s ≤ 2 * 10 ^ 14 * W ^ 2 + 2 * 10 ^ 14 ∧
    tmScTayStep.spaceOf s ≤ 4 * 10 ^ 6 * W + 4 * 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length ≤ 24 * W + 40 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have haccL := sinCosAccStep_len_le c si t k
  have htL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hnextL : (scTayEnc ((y, B'), (sinCosAccStep c si t k,
      (taylorTermStep y B' t k, (k + 1, rem - 1))))).length ≤ 40 * W + 60 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hOutL : (sumBitEnc scTayEnc int2Enc
      (if decide (rem = 0) = true then Sum.inr (c, si)
       else Sum.inl ((y, B'), (sinCosAccStep c si t k,
         (taylorTermStep y B' t k, (k + 1, rem - 1)))))).length ≤ 40 * W + 62 := by
    by_cases h : rem = 0
    · simp only [h, decide_true, ↓reduceIte, sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc_inl_len]; omega
  have hLF := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := (scTayEnc ((y, B'), (sinCosAccStep c si t k,
      (taylorTermStep y B' t k, (k + 1, rem - 1))))).length)
    (c := (sumBitEnc scTayEnc int2Enc (Sum.inl ((y, B'), (sinCosAccStep c si t k,
      (taylorTermStep y B' t k, (k + 1, rem - 1)))))).length)
    (le_trans hsL (by omega)) (le_trans hnextL (by omega)) (by rw [sumBitEnc_inl_len]; omega)
  have hLC := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := 0)
    (c := (sumBitEnc scTayEnc int2Enc
      (if decide (rem = 0) = true then Sum.inr (c, si)
       else Sum.inl ((y, B'), (sinCosAccStep c si t k,
         (taylorTermStep y B' t k, (k + 1, rem - 1)))))).length)
    (le_trans hsL (by omega)) (by omega) (le_trans hOutL (by omega))
  have hp := tmScP_cost ((y, B'), ((c, si), (t, (k, rem)))); dsimp only at hp
  have hC0 := comp_ts_big (c₂ := 200) (s₂ := 60) (cT := 10 ^ 5) (cS := 8000) tmScP_r tmIsZero _ hp.2.2.2.2
    ⟨le_trans (tmIsZero_cost rem).1 (by omega), le_trans (tmIsZero_cost rem).2 (by omega)⟩
    (by simp only [boolBitEnc, List.length_singleton]; omega)
    (by simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hC : (TM2Spec.comp tmScP_r tmIsZero).timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 10 ^ 5 * W ^ 2 + 10 ^ 5 ∧
      (TM2Spec.comp tmScP_r tmIsZero).spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 8000 * W + 8000 :=
    ⟨le_trans hC0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hC0.2⟩
  have hT0 := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 2 * 10 ^ 4) (cS := 4000) tmScP_cs (tmInr scTayEnc int2Enc) _ hp.2.1
    ⟨le_trans (tmInr_timeOf_le scTayEnc int2Enc (c, si)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega),
     le_trans (tmInr_spaceOf_le scTayEnc int2Enc (c, si)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)⟩
    (by simp only [sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [sumBitEnc_inr_len, int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT : (TM2Spec.comp tmScP_cs (tmInr scTayEnc int2Enc)).timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 2 * 10 ^ 4 * W ^ 2 + 2 * 10 ^ 4 ∧
      (TM2Spec.comp tmScP_cs (tmInr scTayEnc int2Enc)).spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4000 * W + 4000 :=
    ⟨le_trans hT0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hT0.2⟩
  have hN : tmScTayNext.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 3 * 10 ^ 13 * W ^ 2 + 3 * 10 ^ 13 ∧
      tmScTayNext.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 3 * 10 ^ 6 * W + 3 * 10 ^ 6 :=
    tmScTayNext_cost ((y, B'), ((c, si), (t, (k, rem))))
  have hF := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 7 * 10 ^ 13) (cS := 31 * 10 ^ 5)
    tmScTayNext (tmInl scTayEnc int2Enc) _ hN
    ⟨le_trans (tmInl_timeOf_le scTayEnc int2Enc _) (le_trans (by dsimp only; omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hWsq) _)),
     le_trans (tmInl_spaceOf_le scTayEnc int2Enc _) (by dsimp only; omega)⟩
    hLF.1 hLF.2.1 (by norm_num) (by norm_num)
  dsimp only [tmScTayStep, TM2Spec.weaken]
  exact cond_ts_big (cOut := 2 * 10 ^ 14) (sOut := 4 * 10 ^ 6) _ _ _ _ hC hT hF
    (by dsimp only; exact le_trans (by omega) hLC.2.2.1)
    (by dsimp only; exact le_trans (by omega) hLC.2.2.2) (by norm_num) (by norm_num)

attribute [irreducible] tmScTayStep

def scTayMaxW (s0 : ScTayS) : ℕ :=
  let base := (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
    (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
    (natEnc s0.2.2.1.natAbs).length + (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 8
  if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 12 * base else 12 * ((s0.2.2.2.2 + 1) * base)

private def scTayInv (s0 s : ScTayS) : Prop :=
  let step := if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 2 else (natEnc s0.1.1.natAbs).length + 2
  s.1 = s0.1 ∧
  s.2.2.2.2 ≤ s0.2.2.2.2 ∧
  s.2.2.2.1 = s0.2.2.2.1 + (s0.2.2.2.2 - s.2.2.2.2) ∧
  (natEnc s.2.2.1.natAbs).length ≤ (natEnc s0.2.2.1.natAbs).length + (s0.2.2.2.2 - s.2.2.2.2) * step ∧
  (natEnc s.2.1.1.natAbs).length ≤
    max (natEnc s0.2.1.1.natAbs).length ((natEnc s0.2.2.1.natAbs).length + (s0.2.2.2.2 - s.2.2.2.2) * step) +
    (s0.2.2.2.2 - s.2.2.2.2) ∧
  (natEnc s.2.1.2.natAbs).length ≤
    max (natEnc s0.2.1.2.natAbs).length ((natEnc s0.2.2.1.natAbs).length + (s0.2.2.2.2 - s.2.2.2.2) * step) +
    (s0.2.2.2.2 - s.2.2.2.2) ∧
  sinCosTaylorLoop s.1.1 s.1.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1 =
    sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1

private lemma scTayInv_width_le (s0 s : ScTayS) (h : scTayInv s0 s) :
    (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length +
      (natEnc s.2.2.2.2).length + 1 ≤ scTayMaxW s0 := by
  rcases h with ⟨h1, hrem, hk, ht, hc, hsi, _⟩
  have hkL : (natEnc s.2.2.2.1).length ≤ (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 1 := by
    rw [hk]
    have hadd := natEnc_length_add_le s0.2.2.2.1 (s0.2.2.2.2 - s.2.2.2.2)
    have hle := natEnc_length_le_self (s0.2.2.2.2 - s.2.2.2.2)
    omega
  have hrL : (natEnc s.2.2.2.2).length ≤ s0.2.2.2.2 :=
    le_trans (natEnc_length_le_self _) hrem
  have hyEq : s.1.1 = s0.1.1 := congrArg Prod.fst h1
  have hBEq : s.1.2 = s0.1.2 := congrArg Prod.snd h1
  rw [hyEq, hBEq]; unfold scTayMaxW; dsimp only
  split_ifs with hcap
  · simp only [hcap, ↓reduceIte] at ht hc hsi; omega
  · simp only [hcap, ↓reduceIte] at ht hc hsi
    set base := (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
      (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
      (natEnc s0.2.2.1.natAbs).length + (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 8
    have hprod : (s0.2.2.2.2 - s.2.2.2.2) * ((natEnc s0.1.1.natAbs).length + 2) ≤ (s0.2.2.2.2 + 1) * base :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbase : base ≤ (s0.2.2.2.2 + 1) * base := Nat.le_mul_of_pos_left base (Nat.succ_pos _)
    omega

private lemma scTayLoop_step_time (s0 s : ScTayS) (h : scTayInv s0 s) :
    2 * tmScTayStep.timeOf s + 4 * (scTayEnc s).length +
      4 * Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s) + 12 ≤
      5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14 := by
  have hw := scTayInv_width_le s0 s h
  have hW1 : 1 ≤ scTayMaxW s0 := by omega
  have hWsq : scTayMaxW s0 ≤ (scTayMaxW s0) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
  have hsL : (scTayEnc s).length ≤ 24 * scTayMaxW s0 + 40 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s) ≤
      40 * scTayMaxW s0 + 60 := by
    dsimp only [scTayStepFn]; split_ifs
    · simp only [Sum.elim_inr, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := sinCosAccStep_len_le s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1
      have h2 := natEnc_length_taylorTermStep_le s.1.1 s.1.2 s.2.2.1 s.2.2.2.1
      have h3 := natEnc_length_succ_le s.2.2.2.1
      have h4 := natEnc_length_sub_le s.2.2.2.2 1
      omega
  have hsm : 4 * (scTayEnc s).length +
      4 * Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s) + 12 ≤
      10 ^ 14 * (scTayMaxW s0) ^ 2 + 10 ^ 14 := by
    have h0 : 4 * (scTayEnc s).length +
        4 * Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s) + 12 ≤
        400 * scTayMaxW s0 + 500 := by omega
    exact le_trans h0 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left 400 hWsq)
      (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num))
  have hst := le_trans (tmScTayStep_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) _)
  have h2st : 2 * tmScTayStep.timeOf s ≤ 4 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 4 * 10 ^ 14 := by
    have hm := Nat.mul_le_mul_left 2 hst
    have heq : 2 * (2 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 2 * 10 ^ 14) =
        4 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 4 * 10 ^ 14 := (fun a w => by ring) (10 ^ 14) ((scTayMaxW s0) ^ 2)
    rwa [heq] at hm
  have hre : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
  rw [hre]
  refine le_trans (Nat.add_le_add h2st hsm) ?_
  have hfin : 4 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 4 * 10 ^ 14 + (10 ^ 14 * (scTayMaxW s0) ^ 2 + 10 ^ 14) =
      5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14 := (fun a w => by ring) (10 ^ 14) ((scTayMaxW s0) ^ 2)
  rw [hfin]

private lemma scTayLoop_step_space (s0 s : ScTayS) (h : scTayInv s0 s) :
    max (tmScTayStep.spaceOf s) (max (scTayEnc s).length
      (Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s))) ≤
      4 * 10 ^ 6 * scTayMaxW s0 + 4 * 10 ^ 6 := by
  have hw := scTayInv_width_le s0 s h
  have hst := le_trans (tmScTayStep_cost s).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
  have hsL : (scTayEnc s).length ≤ 24 * scTayMaxW s0 + 40 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (scTayEnc x').length) (fun y => (int2Enc y).length) (scTayStepFn s) ≤
      40 * scTayMaxW s0 + 60 := by
    dsimp only [scTayStepFn]; split_ifs
    · simp only [Sum.elim_inr, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
      have h1 := sinCosAccStep_len_le s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1
      have h2 := natEnc_length_taylorTermStep_le s.1.1 s.1.2 s.2.2.1 s.2.2.2.1
      have h3 := natEnc_length_succ_le s.2.2.2.1
      have h4 := natEnc_length_sub_le s.2.2.2.2 1
      omega
  exact max_le hst (max_le (by omega) (by omega))

noncomputable def tmSinCosTaylorLoop :
    TM2Spec scTayEnc int2Enc (fun s : ScTayS =>
      sinCosTaylorLoop s.1.1 s.1.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1) :=
  tmLoopBounded (fun s : ScTayS => sinCosTaylorLoop s.1.1 s.1.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1)
    tmScTayStep
    (fun s0 => (s0.2.2.2.2 + 1) * (5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14))
    (fun s0 => 4 * 10 ^ 6 * scTayMaxW s0 + 4 * 10 ^ 6)
    (fun s0 => loopTrace_of_measure_le (scTayInv s0) (fun s => s.2.2.2.2)
      (fun _ => sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)
      (s0.2.2.2.2 + 1) (5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14)
      (4 * 10 ^ 6 * scTayMaxW s0 + 4 * 10 ^ 6)
      (fun s hs => by
        have ht := scTayLoop_step_time s0 s hs
        have hsp := scTayLoop_step_space s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hf : scTayStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at ht; exact ht
          | inr y => simp only [hf, Sum.elim_inr] at ht; exact ht
        · cases hf : scTayStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at hsp; exact hsp
          | inr y => simp only [hf, Sum.elim_inr] at hsp; exact hsp
        · rcases hs with ⟨h1, hrem, hk, htL, hcL, hsiL, hinv⟩
          dsimp only [scTayStepFn]
          split_ifs with hr0
          · rw [← hinv, hr0]; rfl
          · obtain ⟨r', hr'⟩ : ∃ r', s.2.2.2.2 = r' + 1 := ⟨s.2.2.2.2 - 1, by omega⟩
            have hsub : s0.2.2.2.2 - (s.2.2.2.2 - 1) = (s0.2.2.2.2 - s.2.2.2.2) + 1 := by omega
            have hyEq : s.1.1 = s0.1.1 := congrArg Prod.fst h1
            have hBEq : s.1.2 = s0.1.2 := congrArg Prod.snd h1
            have htNext : (natEnc (taylorTermStep s.1.1 s.1.2 s.2.2.1 s.2.2.2.1).natAbs).length ≤
                (natEnc s0.2.2.1.natAbs).length +
                (s0.2.2.2.2 - (s.2.2.2.2 - 1)) *
                  (if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 2 else (natEnc s0.1.1.natAbs).length + 2) := by
              rw [hsub, hyEq, hBEq, Nat.add_mul, one_mul]
              split_ifs with hcap
              · simp only [hcap, ↓reduceIte] at htL
                have hle := natEnc_length_mono (taylorTermStep_natAbs_le_of_le s0.1.1 s0.1.2 s.2.2.1 s.2.2.2.1 hcap)
                rw [show s.2.2.1.natAbs + 2 = s.2.2.1.natAbs + 1 + 1 from rfl] at hle
                have h2a := natEnc_length_succ_le (s.2.2.1.natAbs + 1)
                have h1a := natEnc_length_succ_le s.2.2.1.natAbs
                clear ht hsp; omega
              · simp only [hcap, ↓reduceIte] at htL
                have hle := natEnc_length_taylorTermStep_le s0.1.1 s0.1.2 s.2.2.1 s.2.2.2.1
                clear ht hsp; omega
            have haccLen := sinCosAccStep_len_le s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1
            have hmon : (s0.2.2.2.2 - s.2.2.2.2) *
                  (if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 2 else (natEnc s0.1.1.natAbs).length + 2) ≤
                (s0.2.2.2.2 - (s.2.2.2.2 - 1)) *
                  (if s0.1.1.natAbs ≤ 2 ^ s0.1.2 then 2 else (natEnc s0.1.1.natAbs).length + 2) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [hsub] at hmon
            refine ⟨⟨h1, by dsimp only; omega, by dsimp only; omega, htNext, ?_, ?_, ?_⟩, rfl, by dsimp only; omega⟩
            · dsimp only
              clear ht hsp; rw [hsub]; omega
            · dsimp only
              clear ht hsp; rw [hsub]; omega
            · rw [← hinv, hr', Nat.add_sub_cancel]; rfl)
      s0 ⟨rfl, le_rfl, by omega, by simp, by omega, by omega, rfl⟩ (Nat.lt_succ_self _))

lemma tmSinCosTaylorLoop_cost (s0 : ScTayS)
    (hcap : s0.1.1.natAbs ≤ 2 ^ s0.1.2)
    {W : ℕ}
    (hW : (natEnc s0.1.1.natAbs).length + (natEnc s0.1.2).length +
      (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
      (natEnc s0.2.2.1.natAbs).length + (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 8 ≤ W)
    (hOut : (natEnc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1).1.natAbs).length +
      (natEnc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1).2.natAbs).length ≤ 10 * W) :
    tmSinCosTaylorLoop.timeOf s0 ≤
      8 * 10 ^ 16 * ((s0.2.2.2.2 + 1) * W ^ 2) + 8 * 10 ^ 16 * (s0.2.2.2.2 + 1) + 10 ^ 6 * W + 10 ^ 6 ∧
    tmSinCosTaylorLoop.spaceOf s0 ≤ 10 ^ 8 * W + 10 ^ 8 := by
  have hmax : scTayMaxW s0 ≤ 12 * W := by
    unfold scTayMaxW; rw [ite_eq_left_iff.mpr (fun h => (h hcap).elim)]; exact Nat.mul_le_mul_left 12 hW
  have hs0L : (scTayEnc s0).length ≤ 24 * W + 40 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]
    have := natEnc_length_le_self s0.2.2.2.2; omega
  have houtL : (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤
      24 * W + 10 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmSinCosTaylorLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hsq : (scTayMaxW s0) ^ 2 ≤ 144 * W ^ 2 := by
      have := Nat.pow_le_pow_left hmax 2; rwa [mul_pow] at this
    have hstep : 5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14 ≤ 8 * 10 ^ 16 * W ^ 2 + 8 * 10 ^ 16 := by
      refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    have hmul := Nat.mul_le_mul_left (s0.2.2.2.2 + 1) hstep
    have hdist : (s0.2.2.2.2 + 1) * (8 * 10 ^ 16 * W ^ 2 + 8 * 10 ^ 16) =
        8 * 10 ^ 16 * ((s0.2.2.2.2 + 1) * W ^ 2) + 8 * 10 ^ 16 * (s0.2.2.2.2 + 1) :=
      (fun a c d => by ring) (8 * 10 ^ 16) (s0.2.2.2.2 + 1) (W ^ 2)
    rw [hdist] at hmul
    have hC : 4 * (scTayEnc s0).length +
        4 * (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length + 14 ≤
        10 ^ 6 * W + 10 ^ 6 := by omega
    have hL : 4 * (scTayEnc s0).length +
        (s0.2.2.2.2 + 1) * (5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14) +
        4 * (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length + 14 =
        (s0.2.2.2.2 + 1) * (5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14) +
        (4 * (scTayEnc s0).length +
         4 * (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length + 14) :=
      (fun a b c d => by ring) (4 * (scTayEnc s0).length)
        ((s0.2.2.2.2 + 1) * (5 * 10 ^ 14 * (scTayMaxW s0) ^ 2 + 5 * 10 ^ 14))
        (4 * (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length) 14
    have hR : 8 * 10 ^ 16 * ((s0.2.2.2.2 + 1) * W ^ 2) + 8 * 10 ^ 16 * (s0.2.2.2.2 + 1) + 10 ^ 6 * W + 10 ^ 6 =
        (8 * 10 ^ 16 * ((s0.2.2.2.2 + 1) * W ^ 2) + 8 * 10 ^ 16 * (s0.2.2.2.2 + 1)) + (10 ^ 6 * W + 10 ^ 6) :=
      (fun a b c d => by ring) (8 * 10 ^ 16 * ((s0.2.2.2.2 + 1) * W ^ 2))
        (8 * 10 ^ 16 * (s0.2.2.2.2 + 1)) (10 ^ 6 * W) (10 ^ 6)
    rw [hL, hR]; exact Nat.add_le_add hmul hC
  · have h1 : max (4 * 10 ^ 6 * scTayMaxW s0 + 4 * 10 ^ 6)
        (max (scTayEnc s0).length
          (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length) ≤
        5 * 10 ^ 7 * W + 5 * 10 ^ 7 := by
      refine max_le (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmax) _) ?_)
        (max_le (by omega) (by omega))
      rw [← Nat.mul_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num)
    have h2 : 1 + (scTayEnc s0).length +
        (int2Enc (sinCosTaylorLoop s0.1.1 s0.1.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤
        10 ^ 6 * W + 10 ^ 6 := by omega
    have hL : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hL]
    have h3 : 5 * 10 ^ 7 * W + 5 * 10 ^ 7 + (10 ^ 6 * W + 10 ^ 6) = 51 * 10 ^ 6 * W + 51 * 10 ^ 6 :=
      (fun a w => by ring) (10 ^ 6) W
    exact le_trans (Nat.add_le_add h1 h2)
      (by rw [h3]; exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))

attribute [irreducible] tmSinCosTaylorLoop

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
