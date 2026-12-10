import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLogStep

/-!
# Accumulator & Tail Step Sub-Machines for `complexLogCircleFixed` (`Transcendentals.ComplexLogStep2`)

Builds `[irreducible]` `tmClAccNext`, `tmClTailNext`, `tmClNext`, `tmClStep`, and
`tmClogLoop : TM2Spec clogEnc int2Enc (fun s => clogLoop ...)` via `tmLoopBounded`,
with `O((rem + 1) * clogBase^3)` time and `O(clogBase)` space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: `[irreducible]` Step Sub-Machines `tmClAccNext` & `tmClTailNext` -/

private noncomputable def tmClOdd : TM2Spec clogEnc boolBitEnc (fun s : ClogS => decide (s.2.2.2.1 % 2 = 1)) :=
  TM2Spec.comp tmClP_m tmNatMod2

private lemma tmClOdd_cost (s : ClogS) :
    tmClOdd.timeOf s ≤ 10 ^ 5 * clogL s ^ 3 + 10 ^ 5 ∧
    tmClOdd.spaceOf s ≤ 8000 * clogL s + 8000 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  dsimp only [tmClOdd]
  have h0 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 5) (cS := 8000) tmClP_m tmNatMod2 s (tmClP_m_cost s)
    ⟨le_trans (tmNatMod2_timeOf_le s.2.2.2.1) (by omega), le_trans (tmNatMod2_spaceOf_le s.2.2.2.1) (by omega)⟩
    (by simp only [boolBitEnc, List.length_singleton]; omega)
    (by simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  exact ⟨le_trans h0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), h0.2⟩

attribute [irreducible] tmClOdd

private lemma tmClCoordNext_cost (s : ClogS) (acc d : ClogS → ℤ)
    (mAcc : TM2Spec clogEnc intBitEnc acc) (mD : TM2Spec clogEnc intBitEnc d)
    (hAccL : (natEnc (acc s).natAbs).length ≤ clogL s)
    (hDL : (natEnc (d s).natAbs).length ≤ clogL s + 4)
    (hmAcc : mAcc.timeOf s ≤ 2 * 10 ^ 4 * clogL s ^ 3 + 2 * 10 ^ 4 ∧ mAcc.spaceOf s ≤ 4000 * clogL s + 4000)
    (hmD : mD.timeOf s ≤ 3 * 10 ^ 30 * clogL s ^ 3 + 3 * 10 ^ 30 ∧ mD.spaceOf s ≤ 2 * 10 ^ 12 * clogL s + 2 * 10 ^ 12) :
    let mP := TM2Spec.pair mAcc mD
    (TM2Spec.cond tmClOdd (TM2Spec.comp mP tmIntAdd) (TM2Spec.comp mP tmIntSub)).timeOf s ≤
      4 * 10 ^ 31 * clogL s ^ 3 + 4 * 10 ^ 31 ∧
    (TM2Spec.cond tmClOdd (TM2Spec.comp mP tmIntAdd) (TM2Spec.comp mP tmIntSub)).spaceOf s ≤
      6 * 10 ^ 12 * clogL s + 6 * 10 ^ 12 := by
  set L := clogL s
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hsub : (natEnc (acc s - d s).natAbs).length ≤ 2 * L + 5 := by
    rw [sub_eq_add_neg]; have h0 := natEnc_length_intAdd_le (acc s) (-(d s)); rw [Int.natAbs_neg] at h0; omega
  have hadd : (natEnc (acc s + d s).natAbs).length ≤ 2 * L + 5 := le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hCL : (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then acc s + d s else acc s - d s)).length ≤ 2 * L + 6 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hLL_P := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (intBitEnc (acc s)).length) (c := (intBitEnc (d s)).length)
    (by omega) (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hLL_A := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (int2Enc (acc s, d s)).length) (c := (intBitEnc (acc s + d s)).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hLL_S := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (int2Enc (acc s, d s)).length) (c := (intBitEnc (acc s - d s)).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hCT : 6 * (clogEnc s).length + 4 * (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then acc s + d s else acc s - d s)).length + 20 ≤ 2000 * L ^ 3 + 2000 :=
    le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hL_cu) 2000)
  have hCS : 3 * (clogEnc s).length + 2 * (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then acc s + d s else acc s - d s)).length + 1 ≤ 1000 * L + 1000 := by omega
  have hAdd0 := tmIntAdd_cost (acc s, d s); dsimp only at hAdd0
  have hSub0 := tmIntSub_cost (acc s, d s); dsimp only at hSub0
  have hAddC : tmIntAdd.timeOf (acc s, d s) ≤ 10 ^ 6 * L ^ 3 + 10 ^ 6 ∧ tmIntAdd.spaceOf (acc s, d s) ≤ 2 * 10 ^ 4 * L + 2 * 10 ^ 4 :=
    ⟨le_trans hAdd0.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _)),
     le_trans hAdd0.2 (by omega)⟩
  have hSubC : tmIntSub.timeOf (acc s, d s) ≤ 2 * 10 ^ 6 * L ^ 3 + 2 * 10 ^ 6 ∧ tmIntSub.spaceOf (acc s, d s) ≤ 2 * 10 ^ 4 * L + 2 * 10 ^ 4 :=
    ⟨le_trans hSub0.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _)),
     le_trans hSub0.2 (by omega)⟩
  set mP := TM2Spec.pair mAcc mD
  have hP := pair_ts_big (cT := 7 * 10 ^ 30) (cS := 3 * 10 ^ 12) mAcc mD s hmAcc hmD hLL_P.2.2.1 hLL_P.2.2.2 (by norm_num) (by norm_num)
  have hA := comp_ts_big (c₂ := 10 ^ 6) (s₂ := 2 * 10 ^ 4) (cT := 15 * 10 ^ 30) (cS := 4 * 10 ^ 12)
    mP tmIntAdd s hP hAddC hLL_A.1 hLL_A.2.1 (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 2 * 10 ^ 6) (s₂ := 2 * 10 ^ 4) (cT := 15 * 10 ^ 30) (cS := 4 * 10 ^ 12)
    mP tmIntSub s hP hSubC hLL_S.1 hLL_S.2.1 (by norm_num) (by norm_num)
  exact cond_ts_big (cOut := 4 * 10 ^ 31) (sOut := 6 * 10 ^ 12) tmClOdd (TM2Spec.comp mP tmIntAdd) (TM2Spec.comp mP tmIntSub)
    s (tmClOdd_cost s) hA hS hCT hCS (by norm_num) (by norm_num)

private noncomputable def tmClReNext :
    TM2Spec clogEnc intBitEnc (fun s : ClogS =>
      let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
      let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.1 + dRe else s.2.1.1 - dRe) :=
  let mP := TM2Spec.pair (TM2Spec.comp tmClP_acc (TM2Spec.fst intBitEnc intBitEnc)) tmClDeltaRe
  TM2Spec.cond tmClOdd (TM2Spec.comp mP tmIntAdd) (TM2Spec.comp mP tmIntSub)

private lemma tmClReNext_cost (s : ClogS) :
    tmClReNext.timeOf s ≤ 4 * 10 ^ 31 * clogL s ^ 3 + 4 * 10 ^ 31 ∧
    tmClReNext.spaceOf s ≤ 6 * 10 ^ 12 * clogL s + 6 * 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hl := clog_sub_lens s
  have hscCap := (sinCosFixed_natAbs_le ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).1
  have hdL := clog_delta_len_le s.2.2.1 s.1.2.2 s.2.2.2.1 _ hscCap
  have hReAL : (intBitEnc s.2.1.1).length ≤ L + 1 := by rw [intBitEnc_length]; omega
  have hImAL : (intBitEnc s.2.1.2).length ≤ L + 1 := by rw [intBitEnc_length]; omega
  have hReA0 := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 2 * 10 ^ 4) (cS := 4000)
    tmClP_acc (TM2Spec.fst intBitEnc intBitEnc) s (tmClP_acc_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hReA : (TM2Spec.comp tmClP_acc (TM2Spec.fst intBitEnc intBitEnc)).timeOf s ≤ 2 * 10 ^ 4 * L ^ 3 + 2 * 10 ^ 4 ∧
      (TM2Spec.comp tmClP_acc (TM2Spec.fst intBitEnc intBitEnc)).spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans hReA0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hReA0.2⟩
  dsimp only [tmClReNext]
  exact tmClCoordNext_cost s _ _ _ tmClDeltaRe (by omega) (by omega) hReA (tmClDeltaRe_cost s)

attribute [irreducible] tmClReNext

private noncomputable def tmClImNext :
    TM2Spec clogEnc intBitEnc (fun s : ClogS =>
      let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
      let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.2 + dIm else s.2.1.2 - dIm) :=
  let mP := TM2Spec.pair (TM2Spec.comp tmClP_acc (TM2Spec.snd intBitEnc intBitEnc)) tmClDeltaIm
  TM2Spec.cond tmClOdd (TM2Spec.comp mP tmIntAdd) (TM2Spec.comp mP tmIntSub)

private lemma tmClImNext_cost (s : ClogS) :
    tmClImNext.timeOf s ≤ 4 * 10 ^ 31 * clogL s ^ 3 + 4 * 10 ^ 31 ∧
    tmClImNext.spaceOf s ≤ 6 * 10 ^ 12 * clogL s + 6 * 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hl := clog_sub_lens s
  have hscCap := (sinCosFixed_natAbs_le ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).2
  have hdL := clog_delta_len_le s.2.2.1 s.1.2.2 s.2.2.2.1 _ hscCap
  have hReAL : (intBitEnc s.2.1.1).length ≤ L + 1 := by rw [intBitEnc_length]; omega
  have hImAL : (intBitEnc s.2.1.2).length ≤ L + 1 := by rw [intBitEnc_length]; omega
  have hImA0 := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 2 * 10 ^ 4) (cS := 4000)
    tmClP_acc (TM2Spec.snd intBitEnc intBitEnc) s (tmClP_acc_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hImA : (TM2Spec.comp tmClP_acc (TM2Spec.snd intBitEnc intBitEnc)).timeOf s ≤ 2 * 10 ^ 4 * L ^ 3 + 2 * 10 ^ 4 ∧
      (TM2Spec.comp tmClP_acc (TM2Spec.snd intBitEnc intBitEnc)).spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans hImA0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hImA0.2⟩
  dsimp only [tmClImNext]
  exact tmClCoordNext_cost s _ _ _ tmClDeltaIm (by omega) (by omega) hImA (tmClDeltaIm_cost s)

attribute [irreducible] tmClImNext

noncomputable def tmClAccNext :
    TM2Spec clogEnc int2Enc (fun s : ClogS =>
      let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
      let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      (if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
       if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm)) :=
  let m := TM2Spec.pair tmClReNext tmClImNext
  m.weaken (fun s => by dsimp only; by_cases h : s.2.2.2.1 % 2 = 1 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmClAccNext_cost (s : ClogS) :
    tmClAccNext.timeOf s ≤ 2 * 10 ^ 32 * clogL s ^ 3 + 2 * 10 ^ 32 ∧
    tmClAccNext.spaceOf s ≤ 2 * 10 ^ 13 * clogL s + 2 * 10 ^ 13 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  have hscCap : sc.1.natAbs ≤ 2 ^ (s.1.2.2 + 1) ∧ sc.2.natAbs ≤ 2 ^ (s.1.2.2 + 1) := sinCosFixed_natAbs_le _ _
  set dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  set dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  have hd1L : (natEnc dRe.natAbs).length ≤ (natEnc s.2.2.1).length + 4 := clog_delta_len_le _ _ _ _ hscCap.1
  have hd2L : (natEnc dIm.natAbs).length ≤ (natEnc s.2.2.1).length + 4 := clog_delta_len_le _ _ _ _ hscCap.2
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hRCL : (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.1 + dRe else s.2.1.1 - dRe)).length ≤ 2 * L + 6 := by
    have h1 := natEnc_length_intAdd_le s.2.1.1 dRe; have h2 := hsub s.2.1.1 dRe
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hICL : (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.2 + dIm else s.2.1.2 - dIm)).length ≤ 2 * L + 6 := by
    have h1 := natEnc_length_intAdd_le s.2.1.2 dIm; have h2 := hsub s.2.1.2 dIm
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hLL := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.1 + dRe else s.2.1.1 - dRe)).length)
    (c := (intBitEnc (if decide (s.2.2.2.1 % 2 = 1) = true then s.2.1.2 + dIm else s.2.1.2 - dIm)).length)
    (by omega) (by omega) (by omega)
  dsimp only [tmClAccNext, TM2Spec.weaken]
  exact pair_ts_big (cT := 2 * 10 ^ 32) (cS := 2 * 10 ^ 13) tmClReNext tmClImNext s
    (tmClReNext_cost s) (tmClImNext_cost s) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClAccNext

private noncomputable def tmClPmNext : TM2Spec clogEnc natEnc (fun s : ClogS => (2 * s.2.2.1) / 3) :=
  TM2Spec.comp (TM2Spec.comp tmClP_pm tmNatShiftL1) (tmNatDivConst 3)

private lemma tmClPmNext_cost (s : ClogS) :
    tmClPmNext.timeOf s ≤ 9 * 10 ^ 10 * clogL s ^ 3 + 9 * 10 ^ 10 ∧
    tmClPmNext.spaceOf s ≤ 4 * 10 ^ 5 * clogL s + 4 * 10 ^ 5 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have h3L : (natEnc 3).length ≤ 3 := natEnc_length_le_self 3
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have h2pmL : (natEnc (2 * s.2.2.1)).length ≤ L + 1 := le_trans (natEnc_length_two_mul_le _) (by omega)
  have hpm'L : (natEnc ((2 * s.2.2.1) / 3)).length ≤ L := le_trans (natEnc_length_mono (show (2 * s.2.2.1) / 3 ≤ s.2.2.1 by omega)) (by omega)
  have hLL_Pm' := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (natEnc (2 * s.2.2.1)).length) (c := (natEnc ((2 * s.2.2.1) / 3)).length)
    (by omega) (by omega) (by omega)
  have hDW : (natEnc (2 * s.2.2.1)).length + (natEnc 3).length + 1 ≤ 6 * L := by omega
  have h2pm0 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 4 * 10 ^ 4) (cS := 6000) tmClP_pm tmNatShiftL1 s (tmClP_pm_cost s)
    ⟨le_trans (tmNatShiftL1_timeOf_le s.2.2.1) (by omega), le_trans (tmNatShiftL1_spaceOf_le s.2.2.1) (by omega)⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
  have h2pm : (TM2Spec.comp tmClP_pm tmNatShiftL1).timeOf s ≤ 4 * 10 ^ 4 * L ^ 3 + 4 * 10 ^ 4 ∧
      (TM2Spec.comp tmClP_pm tmNatShiftL1).spaceOf s ≤ 6000 * L + 6000 :=
    ⟨le_trans h2pm0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), h2pm0.2⟩
  have hD0 := tmNatDivConst_cost 3 (2 * s.2.2.1)
  have hD : (tmNatDivConst 3).timeOf (2 * s.2.2.1) ≤ 4 * 10 ^ 10 * L ^ 3 + 4 * 10 ^ 10 ∧
      (tmNatDivConst 3).spaceOf (2 * s.2.2.1) ≤ 3 * 10 ^ 5 * L + 3 * 10 ^ 5 :=
    ⟨le_trans hD0.1 (scale_sq_to_cube_le hL1 hDW (by norm_num) (by norm_num)),
     le_trans hD0.2 (scale_lin_le hDW (by norm_num) (by norm_num))⟩
  dsimp only [tmClPmNext]
  exact comp_ts_big (c₂ := 4 * 10 ^ 10) (s₂ := 3 * 10 ^ 5) (cT := 9 * 10 ^ 10) (cS := 4 * 10 ^ 5)
    (TM2Spec.comp tmClP_pm tmNatShiftL1) (tmNatDivConst 3) s h2pm hD hLL_Pm'.1 hLL_Pm'.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmClPmNext

private noncomputable def tmClM1 : TM2Spec clogEnc natEnc (fun s : ClogS => s.2.2.2.1 + 1) :=
  TM2Spec.comp tmClP_m (tmAddConst 1)

private lemma tmClM1_cost (s : ClogS) :
    tmClM1.timeOf s ≤ 9 * 10 ^ 4 * clogL s + 9 * 10 ^ 4 ∧
    tmClM1.spaceOf s ≤ 8000 * clogL s + 8000 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hm1L : (natEnc (s.2.2.2.1 + 1)).length ≤ L := le_trans (natEnc_length_succ_le _) (by omega)
  dsimp only [tmClM1]
  exact comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 9 * 10 ^ 4) (cS := 8000) tmClP_m (tmAddConst 1) s (tmClP_m_cost s)
    ⟨le_trans (tmAddConst_cost 1 s.2.2.2.1).1 (by omega), le_trans (tmAddConst_cost 1 s.2.2.2.1).2 (by omega)⟩
    (by omega) (by omega) (by norm_num) (by norm_num)

attribute [irreducible] tmClM1

private noncomputable def tmClR1 : TM2Spec clogEnc natEnc (fun s : ClogS => s.2.2.2.2 - 1) :=
  TM2Spec.comp tmClP_rem (tmSubConst 1)

private lemma tmClR1_cost (s : ClogS) :
    tmClR1.timeOf s ≤ 9 * 10 ^ 4 * clogL s + 9 * 10 ^ 4 ∧
    tmClR1.spaceOf s ≤ 8000 * clogL s + 8000 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hr1L : (natEnc (s.2.2.2.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ 1) (by omega)
  dsimp only [tmClR1]
  exact comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 9 * 10 ^ 4) (cS := 8000) tmClP_rem (tmSubConst 1) s (tmClP_rem_cost s)
    ⟨le_trans (tmSubConst_cost 1 s.2.2.2.2).1 (by omega), le_trans (tmSubConst_cost 1 s.2.2.2.2).2 (by omega)⟩
    (by omega) (by omega) (by norm_num) (by norm_num)

attribute [irreducible] tmClR1

private noncomputable def tmClMRNext : TM2Spec clogEnc nat2Enc (fun s : ClogS => (s.2.2.2.1 + 1, s.2.2.2.2 - 1)) :=
  TM2Spec.pair tmClM1 tmClR1

private lemma tmClMRNext_cost (s : ClogS) :
    tmClMRNext.timeOf s ≤ 4 * 10 ^ 5 * clogL s ^ 3 + 4 * 10 ^ 5 ∧
    tmClMRNext.spaceOf s ≤ 2 * 10 ^ 4 * clogL s + 2 * 10 ^ 4 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hm1L : (natEnc (s.2.2.2.1 + 1)).length ≤ L := le_trans (natEnc_length_succ_le _) (by omega)
  have hr1L : (natEnc (s.2.2.2.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ 1) (by omega)
  dsimp only [tmClMRNext]
  have h0 := pair_ts_big (cT := 4 * 10 ^ 5) (cS := 2 * 10 ^ 4) tmClM1 tmClR1 s (tmClM1_cost s) (tmClR1_cost s)
    (by omega) (by omega) (by norm_num) (by norm_num)
  exact ⟨le_trans h0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), h0.2⟩

attribute [irreducible] tmClMRNext

noncomputable def tmClTailNext :
    TM2Spec clogEnc (pairBitEnc natEnc nat2Enc)
      (fun s : ClogS => ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))) :=
  TM2Spec.pair tmClPmNext tmClMRNext

lemma tmClTailNext_cost (s : ClogS) :
    tmClTailNext.timeOf s ≤ 2 * 10 ^ 11 * clogL s ^ 3 + 2 * 10 ^ 11 ∧
    tmClTailNext.spaceOf s ≤ 5 * 10 ^ 5 * clogL s + 5 * 10 ^ 5 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hpm'L : (natEnc ((2 * s.2.2.1) / 3)).length ≤ L := le_trans (natEnc_length_mono (show (2 * s.2.2.1) / 3 ≤ s.2.2.1 by omega)) (by omega)
  have hm1L : (natEnc (s.2.2.2.1 + 1)).length ≤ L := le_trans (natEnc_length_succ_le _) (by omega)
  have hr1L : (natEnc (s.2.2.2.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ 1) (by omega)
  have hLL := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (natEnc ((2 * s.2.2.1) / 3)).length)
    (c := (nat2Enc (s.2.2.2.1 + 1, s.2.2.2.2 - 1)).length) (by omega) (by omega) (by simp only [nat2Enc, pairBitEnc_length]; omega)
  dsimp only [tmClTailNext]
  exact pair_ts_big (cT := 2 * 10 ^ 11) (cS := 5 * 10 ^ 5) tmClPmNext tmClMRNext s
    (tmClPmNext_cost s) (tmClMRNext_cost s) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClTailNext

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
