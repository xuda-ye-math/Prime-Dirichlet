import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLogStep2

/-!
# Series-Summation Loop Machine for `complexLogCircleFixed` (`Transcendentals.ComplexLogLoop`)

Builds `[irreducible]` `tmClNext`, `tmClStep`, and `tmClogLoop : TM2Spec clogEnc int2Enc ...`
via `tmLoopBounded`, with `O((rem + 1) * clogBase^3)` time and `O(clogBase)` space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

private lemma clog_next_lens (s : ClogS) :
    let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
    let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    let acc' := (if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
                 if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm)
    let tail' := ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))
    (int2Enc acc').length ≤ 6 * clogL s + 24 ∧
    (pairBitEnc natEnc nat2Enc tail').length ≤ 6 * clogL s + 10 ∧
    (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc) (acc', tail')).length ≤ 20 * clogL s + 60 ∧
    (clogEnc (s.1, (acc', tail'))).length ≤ 40 * clogL s + 100 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hl := clog_sub_lens s
  set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  have hscCap : sc.1.natAbs ≤ 2 ^ (s.1.2.2 + 1) ∧ sc.2.natAbs ≤ 2 ^ (s.1.2.2 + 1) := sinCosFixed_natAbs_le _ _
  set dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  set dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  have hd1L : (natEnc dRe.natAbs).length ≤ (natEnc s.2.2.1).length + 4 := clog_delta_len_le _ _ _ _ hscCap.1
  have hd2L : (natEnc dIm.natAbs).length ≤ (natEnc s.2.2.1).length + 4 := clog_delta_len_le _ _ _ _ hscCap.2
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hReL : (intBitEnc (if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe)).length ≤ 2 * L + 6 := by
    have h1 := natEnc_length_intAdd_le s.2.1.1 dRe; have h2 := hsub s.2.1.1 dRe
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hImL : (intBitEnc (if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm)).length ≤ 2 * L + 6 := by
    have h1 := natEnc_length_intAdd_le s.2.1.2 dIm; have h2 := hsub s.2.1.2 dIm
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hpm'L : (natEnc ((2 * s.2.2.1) / 3)).length ≤ L := le_trans (natEnc_length_mono (show (2 * s.2.2.1) / 3 ≤ s.2.2.1 by omega)) (by omega)
  have hm1L : (natEnc (s.2.2.2.1 + 1)).length ≤ L := le_trans (natEnc_length_succ_le _) (by omega)
  have hr1L : (natEnc (s.2.2.2.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ 1) (by omega)
  set acc' : ℤ × ℤ := (if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
      if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm)
  set tail' : ℕ × (ℕ × ℕ) := ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))
  have hacc : (int2Enc acc').length ≤ 6 * L + 24 := by
    dsimp only [acc']; simp only [int2Enc, pairBitEnc_length]; omega
  have htail : (pairBitEnc natEnc nat2Enc tail').length ≤ 6 * L + 10 := by
    dsimp only [tail']; simp only [nat2Enc, pairBitEnc_length]; omega
  have hright : (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc) (acc', tail')).length ≤ 20 * L + 60 := by
    have h := pairBitEnc_length int2Enc (pairBitEnc natEnc nat2Enc) (acc', tail'); dsimp only at h; omega
  have hfull : (clogEnc (s.1, (acc', tail'))).length ≤ 40 * L + 100 := by
    have h := pairBitEnc_length (pairBitEnc intBitEnc nat2Enc)
      (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc)) (s.1, (acc', tail'))
    dsimp only at h
    change (pairBitEnc (pairBitEnc intBitEnc nat2Enc)
      (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc)) (s.1, (acc', tail'))).length ≤ 40 * L + 100
    omega
  exact ⟨hacc, htail, hright, hfull⟩

private noncomputable def tmClRightNext :
    TM2Spec clogEnc (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc))
      (fun s : ClogS =>
        let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
        let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
        let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
        ((if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
          if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm),
         ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1)))) :=
  TM2Spec.pair tmClAccNext tmClTailNext

private lemma tmClRightNext_cost (s : ClogS) :
    tmClRightNext.timeOf s ≤ 5 * 10 ^ 32 * clogL s ^ 3 + 5 * 10 ^ 32 ∧
    tmClRightNext.spaceOf s ≤ 3 * 10 ^ 13 * clogL s + 3 * 10 ^ 13 := by
  have hL_cu := clogL_le_cube s; have hl := clog_sub_lens s; have hn := clog_next_lens s
  dsimp only at hn
  have ha : (clogEnc s).length ≤ 100 * clogL s + 100 := by omega
  have hb := le_trans hn.1 (show 6 * clogL s + 24 ≤ 100 * clogL s + 100 by omega)
  have hc := le_trans hn.2.1 (show 6 * clogL s + 10 ≤ 100 * clogL s + 100 by omega)
  have hLL := lin_le_2000 hL_cu ha hb hc
  dsimp only [tmClRightNext]
  exact pair_ts_big (cT := 5 * 10 ^ 32) (cS := 3 * 10 ^ 13) tmClAccNext tmClTailNext s
    (tmClAccNext_cost s) (tmClTailNext_cost s) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClRightNext

private noncomputable def tmClNext :
    TM2Spec clogEnc clogEnc (fun s : ClogS =>
      let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
      let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
      (s.1, ((if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
              if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm),
             ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))))) :=
  TM2Spec.pair tmClP_1 tmClRightNext

private lemma tmClNext_cost (s : ClogS) :
    tmClNext.timeOf s ≤ 11 * 10 ^ 32 * clogL s ^ 3 + 11 * 10 ^ 32 ∧
    tmClNext.spaceOf s ≤ 4 * 10 ^ 13 * clogL s + 4 * 10 ^ 13 := by
  have hL_cu := clogL_le_cube s; have hl := clog_sub_lens s; have hn := clog_next_lens s
  dsimp only at hn
  have h1 : tmClP_1.timeOf s ≤ 500 * clogL s ^ 3 + 500 ∧ tmClP_1.spaceOf s ≤ 300 * clogL s + 300 :=
    ⟨le_trans (tmClP_1_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), (tmClP_1_cost s).2⟩
  have ha : (clogEnc s).length ≤ 100 * clogL s + 100 := by omega
  have hb : (pairBitEnc intBitEnc nat2Enc s.1).length ≤ 100 * clogL s + 100 := by omega
  have hc := le_trans hn.2.2.1 (show 20 * clogL s + 60 ≤ 100 * clogL s + 100 by omega)
  have hLL := lin_le_2000 hL_cu ha hb hc
  dsimp only [tmClNext]
  exact pair_ts_big (cT := 11 * 10 ^ 32) (cS := 4 * 10 ^ 13) tmClP_1 tmClRightNext s
    h1 (tmClRightNext_cost s) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClNext

private noncomputable def tmClStep : TM2Spec clogEnc (sumBitEnc clogEnc int2Enc) clogStepFn :=
  let mDone := TM2Spec.comp tmClP_rem tmIsZero
  let mStop := TM2Spec.comp tmClP_acc (tmInr clogEnc int2Enc)
  let mCont := TM2Spec.comp tmClNext (tmInl clogEnc int2Enc)
  let m := TM2Spec.cond mDone mStop mCont
  m.weaken (fun s => by
    unfold clogStepFn; dsimp only; by_cases h : s.2.2.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClStep_cost (s : ClogS) :
    tmClStep.timeOf s ≤ 6 * 10 ^ 33 * clogL s ^ 3 + 6 * 10 ^ 33 ∧
    tmClStep.spaceOf s ≤ 6 * 10 ^ 13 * clogL s + 6 * 10 ^ 13 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hl := clog_sub_lens s
  have hn := clog_next_lens s
  have hDone0 := comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 10 ^ 5) (cS := 8000) tmClP_rem tmIsZero s (tmClP_rem_cost s)
    ⟨le_trans (tmIsZero_cost s.2.2.2.2).1 (by omega), le_trans (tmIsZero_cost s.2.2.2.2).2 (by omega)⟩
    (by simp only [boolBitEnc, List.length_singleton]; omega)
    (by simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hDone : (TM2Spec.comp tmClP_rem tmIsZero).timeOf s ≤ 10 ^ 5 * L ^ 3 + 10 ^ 5 ∧
      (TM2Spec.comp tmClP_rem tmIsZero).spaceOf s ≤ 8000 * L + 8000 :=
    ⟨le_trans hDone0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hDone0.2⟩
  have hStop0 := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 2 * 10 ^ 4) (cS := 4000)
    tmClP_acc (tmInr clogEnc int2Enc) s (tmClP_acc_cost s)
    ⟨le_trans (tmInr_timeOf_le clogEnc int2Enc s.2.1) (by omega),
     le_trans (tmInr_spaceOf_le clogEnc int2Enc s.2.1) (by omega)⟩
    (by simp only [sumBitEnc_inr_len]; omega) (by simp only [sumBitEnc_inr_len]; omega) (by norm_num) (by norm_num)
  have hStop : (TM2Spec.comp tmClP_acc (tmInr clogEnc int2Enc)).timeOf s ≤ 2 * 10 ^ 4 * L ^ 3 + 2 * 10 ^ 4 ∧
      (TM2Spec.comp tmClP_acc (tmInr clogEnc int2Enc)).spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans hStop0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hStop0.2⟩
  set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  set dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  set dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
  set nextS : ClogS := (s.1, ((if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe,
      if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm),
      ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))))
  have hnextL : (clogEnc nextS).length ≤ 40 * L + 100 := hn.2.2.2
  have hInl : (tmInl clogEnc int2Enc).timeOf nextS ≤ 500 * L ^ 3 + 500 ∧
      (tmInl clogEnc int2Enc).spaceOf nextS ≤ 400 * L + 400 :=
    ⟨le_trans (tmInl_timeOf_le clogEnc int2Enc nextS)
       (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hL_cu) 500)),
     le_trans (tmInl_spaceOf_le clogEnc int2Enc nextS) (by omega)⟩
  have hLL_Cont := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (clogEnc nextS).length)
    (c := (sumBitEnc clogEnc int2Enc (Sum.inl nextS)).length)
    (by omega) (by omega) (by rw [sumBitEnc_inl_len]; omega)
  have hOutL : (sumBitEnc clogEnc int2Enc (if decide (s.2.2.2.2 = 0) = true then Sum.inr s.2.1 else Sum.inl nextS)).length ≤ 40 * L + 105 := by
    split_ifs
    · rw [sumBitEnc_inr_len]; omega
    · rw [sumBitEnc_inl_len]; omega
  have hCT : 6 * (clogEnc s).length + 4 * (sumBitEnc clogEnc int2Enc (if decide (s.2.2.2.2 = 0) = true then Sum.inr s.2.1 else Sum.inl nextS)).length + 20 ≤ 2000 * L ^ 3 + 2000 :=
    le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hL_cu) 2000)
  have hCS : 3 * (clogEnc s).length + 2 * (sumBitEnc clogEnc int2Enc (if decide (s.2.2.2.2 = 0) = true then Sum.inr s.2.1 else Sum.inl nextS)).length + 1 ≤ 1000 * L + 1000 := by omega
  have hCont := comp_ts_big (c₂ := 500) (s₂ := 400) (cT := 25 * 10 ^ 32) (cS := 5 * 10 ^ 13)
    tmClNext (tmInl clogEnc int2Enc) s (tmClNext_cost s) hInl hLL_Cont.1 hLL_Cont.2.1 (by norm_num) (by norm_num)
  dsimp only [tmClStep, TM2Spec.weaken]
  exact cond_ts_big (cOut := 6 * 10 ^ 33) (sOut := 6 * 10 ^ 13)
    (TM2Spec.comp tmClP_rem tmIsZero) (TM2Spec.comp tmClP_acc (tmInr clogEnc int2Enc))
    (TM2Spec.comp tmClNext (tmInl clogEnc int2Enc)) s hDone hStop hCont hCT hCS (by norm_num) (by norm_num)

attribute [irreducible] tmClStep

def clogBase (s0 : ClogS) : ℕ :=
  s0.1.2.1 + s0.1.2.2 + (natEnc s0.1.1.natAbs).length +
  (natEnc s0.2.1.1.natAbs).length + (natEnc s0.2.1.2.natAbs).length +
  (natEnc s0.2.2.1).length + (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 8

private def clogInv (s0 s : ClogS) : Prop :=
  s.1 = s0.1 ∧
  s.2.2.2.2 ≤ s0.2.2.2.2 ∧
  s.2.2.2.1 = s0.2.2.2.1 + (s0.2.2.2.2 - s.2.2.2.2) ∧
  s.2.2.1 ≤ s0.2.2.1 ∧
  (natEnc s.2.1.1.natAbs).length ≤ max (natEnc s0.2.1.1.natAbs).length ((natEnc s0.2.2.1).length + 4) + (s0.2.2.2.2 - s.2.2.2.2) ∧
  (natEnc s.2.1.2.natAbs).length ≤ max (natEnc s0.2.1.2.natAbs).length ((natEnc s0.2.2.1).length + 4) + (s0.2.2.2.2 - s.2.2.2.2) ∧
  clogLoop s.1.1 s.1.2.1 s.1.2.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1 =
    clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1

private lemma clogL_le_of_inv {s0 s : ClogS} (h : clogInv s0 s) : clogL s ≤ 4 * clogBase s0 := by
  rcases h with ⟨h1, hrem, hm, hpm, hre, him, _⟩
  have hpmL : (natEnc s.2.2.1).length ≤ (natEnc s0.2.2.1).length := natEnc_length_mono hpm
  have hmL : (natEnc s.2.2.2.1).length ≤ (natEnc s0.2.2.2.1).length + s0.2.2.2.2 + 1 := by
    rw [hm]
    have ha := natEnc_length_add_le s0.2.2.2.1 (s0.2.2.2.2 - s.2.2.2.2)
    have hb := natEnc_length_le_self (s0.2.2.2.2 - s.2.2.2.2)
    omega
  have hremL : (natEnc s.2.2.2.2).length ≤ s0.2.2.2.2 := le_trans (natEnc_length_le_self _) hrem
  have h1a : s.1.2.1 = s0.1.2.1 := by rw [h1]
  have h1b : s.1.2.2 = s0.1.2.2 := by rw [h1]
  have h1c : s.1.1 = s0.1.1 := by rw [h1]
  dsimp only [clogL, clogBase]; rw [h1a, h1b, h1c]; omega

lemma clogLoop_len_le (φ : ℤ) (g B' rem : ℕ) (reA imA : ℤ) (pm m : ℕ) :
    (natEnc (clogLoop φ g B' rem reA imA pm m).1.natAbs).length ≤
      max (natEnc reA.natAbs).length ((natEnc pm).length + 4) + rem ∧
    (natEnc (clogLoop φ g B' rem reA imA pm m).2.natAbs).length ≤
      max (natEnc imA.natAbs).length ((natEnc pm).length + 4) + rem := by
  induction rem generalizing reA imA pm m with
  | zero => simp only [clogLoop, Nat.add_zero]; exact ⟨le_max_left _ _, le_max_left _ _⟩
  | succ r ih =>
    unfold clogLoop; dsimp only
    set sc := sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B'
    have hscCap : sc.1.natAbs ≤ 2 ^ (B' + 1) ∧ sc.2.natAbs ≤ 2 ^ (B' + 1) := sinCosFixed_natAbs_le _ _
    set dRe := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.1) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    set dIm := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.2) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    have hd1 : (natEnc dRe.natAbs).length ≤ (natEnc pm).length + 4 := clog_delta_len_le pm B' m sc.1 hscCap.1
    have hd2 : (natEnc dIm.natAbs).length ≤ (natEnc pm).length + 4 := clog_delta_len_le pm B' m sc.2 hscCap.2
    have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
      intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
    have hRe' : (natEnc (if m % 2 = 1 then reA + dRe else reA - dRe).natAbs).length ≤
        max (natEnc reA.natAbs).length ((natEnc pm).length + 4) + 1 := by
      have h1 := natEnc_length_intAdd_le reA dRe; have h2 := hsub reA dRe; split_ifs <;> omega
    have hIm' : (natEnc (if m % 2 = 1 then imA + dIm else imA - dIm).natAbs).length ≤
        max (natEnc imA.natAbs).length ((natEnc pm).length + 4) + 1 := by
      have h1 := natEnc_length_intAdd_le imA dIm; have h2 := hsub imA dIm; split_ifs <;> omega
    have hpm' : (natEnc ((2 * pm) / 3)).length ≤ (natEnc pm).length := natEnc_length_mono (by omega)
    have hrec := ih (if m % 2 = 1 then reA + dRe else reA - dRe)
      (if m % 2 = 1 then imA + dIm else imA - dIm) ((2 * pm) / 3) (m + 1)
    exact ⟨by omega, by omega⟩

private lemma clogLoop_step_time (s0 s : ClogS) (h : clogInv s0 s) :
    match clogStepFn s with
    | Sum.inr y => (2 * tmClStep.timeOf s + 4 * (clogEnc s).length + 4 * (int2Enc y).length) + 12 ≤
        10 ^ 36 * clogBase s0 ^ 3 + 10 ^ 36
    | Sum.inl x' => (2 * tmClStep.timeOf s + 4 * (clogEnc s).length + 4 * (clogEnc x').length) + 12 ≤
        10 ^ 36 * clogBase s0 ^ 3 + 10 ^ 36 := by
  set B := clogBase s0
  have hB1 : 1 ≤ B := by dsimp only [B, clogBase]; omega
  have hBsq : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left B hB1
  have hB_cu : B ≤ B ^ 3 := le_trans hBsq (by rw [pow_succ]; exact Nat.le_mul_of_pos_right (B ^ 2) hB1)
  have hL : clogL s ≤ 4 * B := clogL_le_of_inv h
  have hLcu : clogL s ^ 3 ≤ 64 * B ^ 3 := by
    have h1 := Nat.pow_le_pow_left hL 3
    have h2 : (4 * B) ^ 3 = 64 * B ^ 3 := (fun n : ℕ => by ring) B
    rwa [h2] at h1
  have h2st : 2 * tmClStep.timeOf s ≤ 8 * 10 ^ 35 * B ^ 3 + 8 * 10 ^ 35 := by
    have hst := le_trans (tmClStep_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLcu) _)
    have hm := Nat.mul_le_mul_left 2 hst
    have heq : 2 * (6 * 10 ^ 33 * (64 * B ^ 3) + 6 * 10 ^ 33) = 768 * 10 ^ 33 * B ^ 3 + 12 * 10 ^ 33 :=
      (fun n : ℕ => by ring) (B ^ 3)
    rw [heq] at hm
    exact le_trans hm (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
  have hsL : (clogEnc s).length ≤ 120 * B + 50 := le_trans (clog_sub_lens s).1 (by omega)
  have hcombine : ∀ u : ℕ, u ≤ 160 * B + 100 →
      (2 * tmClStep.timeOf s + 4 * (clogEnc s).length + 4 * u) + 12 ≤ 10 ^ 36 * B ^ 3 + 10 ^ 36 := by
    intro u hu
    have hsm : 4 * (clogEnc s).length + 4 * u + 12 ≤ 10 ^ 35 * B ^ 3 + 10 ^ 35 :=
      le_trans (show 4 * (clogEnc s).length + 4 * u + 12 ≤ 2000 * B + 2000 by omega)
        (Nat.add_le_add (le_trans (Nat.mul_le_mul_left 2000 hB_cu) (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num))
    have hre : ∀ a b c d : ℕ, (a + b + c) + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hre]
    refine le_trans (Nat.add_le_add h2st hsm) ?_
    have hL' : 8 * 10 ^ 35 * B ^ 3 + 8 * 10 ^ 35 + (10 ^ 35 * B ^ 3 + 10 ^ 35) = 9 * 10 ^ 35 * B ^ 3 + 9 * 10 ^ 35 :=
      (fun n : ℕ => by ring) (B ^ 3)
    rw [hL']; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
  unfold clogStepFn
  by_cases hz : s.2.2.2.2 = 0
  · simp only [hz, ↓reduceIte]; exact hcombine _ (by have := (clog_sub_lens s).2.2.2.2.1; omega)
  · simp only [hz, ↓reduceIte]; exact hcombine _ (by have := (clog_next_lens s).2.2.2; omega)

private lemma clogLoop_step_space (s0 s : ClogS) (h : clogInv s0 s) :
    match clogStepFn s with
    | Sum.inr y => max (tmClStep.spaceOf s) (max (clogEnc s).length (int2Enc y).length) ≤
        3 * 10 ^ 14 * clogBase s0 + 3 * 10 ^ 14
    | Sum.inl x' => max (tmClStep.spaceOf s) (max (clogEnc s).length (clogEnc x').length) ≤
        3 * 10 ^ 14 * clogBase s0 + 3 * 10 ^ 14 := by
  set B := clogBase s0
  have hL : clogL s ≤ 4 * B := clogL_le_of_inv h
  have hst : tmClStep.spaceOf s ≤ 3 * 10 ^ 14 * B + 3 * 10 ^ 14 := by
    have h0 := le_trans (tmClStep_cost s).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL) _)
    have heq : 6 * 10 ^ 13 * (4 * B) + 6 * 10 ^ 13 = 24 * 10 ^ 13 * B + 6 * 10 ^ 13 := (fun n : ℕ => by ring) B
    rw [heq] at h0
    exact le_trans h0 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
  have hsL : (clogEnc s).length ≤ 120 * B + 50 := le_trans (clog_sub_lens s).1 (by omega)
  have hcombine : ∀ u : ℕ, u ≤ 160 * B + 100 →
      max (tmClStep.spaceOf s) (max (clogEnc s).length u) ≤ 3 * 10 ^ 14 * B + 3 * 10 ^ 14 :=
    fun u hu => max_le hst (max_le (by omega) (by omega))
  unfold clogStepFn
  by_cases hz : s.2.2.2.2 = 0
  · simp only [hz, ↓reduceIte]; exact hcombine _ (by have := (clog_sub_lens s).2.2.2.2.1; omega)
  · simp only [hz, ↓reduceIte]; exact hcombine _ (by have := (clog_next_lens s).2.2.2; omega)

private lemma clogLoop_step_inv (s0 s : ClogS) (hs : clogInv s0 s) :
    match clogStepFn s with
    | Sum.inr y => y = clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1
    | Sum.inl s' => clogInv s0 s' ∧
        clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1 =
          clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1 ∧
        s'.2.2.2.2 < s.2.2.2.2 := by
  rcases hs with ⟨h1, hrem, hm, hpm, hre, him, hval⟩
  unfold clogStepFn
  by_cases hz : s.2.2.2.2 = 0
  · simp only [hz, ↓reduceIte]
    rw [← hval, hz]; rfl
  · simp only [hz, ↓reduceIte]
    set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
    have hscCap : sc.1.natAbs ≤ 2 ^ (s.1.2.2 + 1) ∧ sc.2.natAbs ≤ 2 ^ (s.1.2.2 + 1) := sinCosFixed_natAbs_le _ _
    set dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    set dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    have hpmL : (natEnc s.2.2.1).length ≤ (natEnc s0.2.2.1).length := natEnc_length_mono hpm
    have hd1 : (natEnc dRe.natAbs).length ≤ (natEnc s0.2.2.1).length + 4 :=
      le_trans (clog_delta_len_le _ _ _ _ hscCap.1) (by omega)
    have hd2 : (natEnc dIm.natAbs).length ≤ (natEnc s0.2.2.1).length + 4 :=
      le_trans (clog_delta_len_le _ _ _ _ hscCap.2) (by omega)
    have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
      intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
    have hRe' : (natEnc (if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe).natAbs).length ≤
        max (natEnc s0.2.1.1.natAbs).length ((natEnc s0.2.2.1).length + 4) + (s0.2.2.2.2 - (s.2.2.2.2 - 1)) := by
      have h1 := natEnc_length_intAdd_le s.2.1.1 dRe; have h2 := hsub s.2.1.1 dRe; split_ifs <;> omega
    have hIm' : (natEnc (if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm).natAbs).length ≤
        max (natEnc s0.2.1.2.natAbs).length ((natEnc s0.2.2.1).length + 4) + (s0.2.2.2.2 - (s.2.2.2.2 - 1)) := by
      have h1 := natEnc_length_intAdd_le s.2.1.2 dIm; have h2 := hsub s.2.1.2 dIm; split_ifs <;> omega
    have hrem' : s.2.2.2.2 - 1 ≤ s0.2.2.2.2 := by omega
    have hm' : s.2.2.2.1 + 1 = s0.2.2.2.1 + (s0.2.2.2.2 - (s.2.2.2.2 - 1)) := by omega
    have hpm' : (2 * s.2.2.1) / 3 ≤ s0.2.2.1 := by omega
    have hlt : s.2.2.2.2 - 1 < s.2.2.2.2 := by omega
    refine ⟨⟨h1, hrem', hm', hpm', hRe', hIm', ?_⟩, trivial, hlt⟩
    dsimp only
    rw [← hval]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hk, Nat.succ_sub_one]; rfl

noncomputable def tmClogLoop :
    TM2Spec clogEnc int2Enc
      (fun s : ClogS => clogLoop s.1.1 s.1.2.1 s.1.2.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1) :=
  tmLoopBounded
    (fun s : ClogS => clogLoop s.1.1 s.1.2.1 s.1.2.2 s.2.2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1)
    tmClStep
    (fun s0 => (s0.2.2.2.2 + 1) * (10 ^ 36 * clogBase s0 ^ 3 + 10 ^ 36))
    (fun s0 => 3 * 10 ^ 14 * clogBase s0 + 3 * 10 ^ 14)
    (fun s0 => loopTrace_of_measure_le (clogInv s0) (fun s => s.2.2.2.2)
      (fun _ => clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)
      (s0.2.2.2.2 + 1) (10 ^ 36 * clogBase s0 ^ 3 + 10 ^ 36) (3 * 10 ^ 14 * clogBase s0 + 3 * 10 ^ 14)
      (fun s hs => by
        have h1 := clogLoop_step_time s0 s hs
        have h2 := clogLoop_step_space s0 s hs
        have h3 := clogLoop_step_inv s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hf : clogStepFn s with
          | inl x' => simp only [hf] at h1; exact h1
          | inr y => simp only [hf] at h1; exact h1
        · cases hf : clogStepFn s with
          | inl x' => simp only [hf] at h2; exact h2
          | inr y => simp only [hf] at h2; exact h2
        · cases hf : clogStepFn s with
          | inl x' => simp only [hf] at h3; exact ⟨h3.1, rfl, h3.2.2⟩
          | inr y => simp only [hf] at h3; exact h3)
      s0 ⟨rfl, le_rfl, by simp, le_rfl, by simp, by simp, rfl⟩ (Nat.lt_succ_self _))

private lemma clogLoop_enc_len_le (s0 : ClogS) :
    (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤
      10 * clogBase s0 + 20 := by
  have hlen := clogLoop_len_le s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1
  have h1 : (natEnc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1).1.natAbs).length ≤
      2 * clogBase s0 := by
    have hm : max (natEnc s0.2.1.1.natAbs).length ((natEnc s0.2.2.1).length + 4) ≤ clogBase s0 :=
      max_le (by dsimp only [clogBase]; omega) (by dsimp only [clogBase]; omega)
    have hr : s0.2.2.2.2 ≤ clogBase s0 := by dsimp only [clogBase]; omega
    exact le_trans hlen.1 (by omega)
  have h2 : (natEnc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1).2.natAbs).length ≤
      2 * clogBase s0 := by
    have hm : max (natEnc s0.2.1.2.natAbs).length ((natEnc s0.2.2.1).length + 4) ≤ clogBase s0 :=
      max_le (by dsimp only [clogBase]; omega) (by dsimp only [clogBase]; omega)
    have hr : s0.2.2.2.2 ≤ clogBase s0 := by dsimp only [clogBase]; omega
    exact le_trans hlen.2 (by omega)
  simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega

lemma tmClogLoop_cost (s0 : ClogS) :
    tmClogLoop.timeOf s0 ≤ 2 * 10 ^ 36 * ((s0.2.2.2.2 + 1) * clogBase s0 ^ 3) + 2 * 10 ^ 36 * (s0.2.2.2.2 + 1) ∧
    tmClogLoop.spaceOf s0 ≤ 4 * 10 ^ 14 * clogBase s0 + 4 * 10 ^ 14 := by
  set B := clogBase s0
  have hB1 : 1 ≤ B := by dsimp only [B, clogBase]; omega
  have hBsq : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left B hB1
  have hB_cu : B ≤ B ^ 3 := le_trans hBsq (by rw [pow_succ]; exact Nat.le_mul_of_pos_right (B ^ 2) hB1)
  have hs0L : (clogEnc s0).length ≤ 120 * B + 50 := by
    have hL : clogL s0 ≤ 4 * B := clogL_le_of_inv ⟨rfl, le_rfl, by simp, le_rfl, by simp, by simp, rfl⟩
    have := (clog_sub_lens s0).1; omega
  have hOutL : (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤ 10 * B + 20 :=
    clogLoop_enc_len_le s0
  unfold tmClogLoop
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hC : 4 * (clogEnc s0).length +
        4 * (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length + 14 ≤
        10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) + 10 ^ 36 * (s0.2.2.2.2 + 1) := by
      have h1 : 4 * (clogEnc s0).length +
          4 * (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length + 14 ≤
          1000 * B + 1000 := by omega
      have h2 : 1000 * B ≤ 10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) :=
        le_trans (Nat.mul_le_mul_left 1000 (le_trans hB_cu (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
          (Nat.mul_le_mul_right _ (by norm_num))
      have h3 : 1000 ≤ 10 ^ 36 * (s0.2.2.2.2 + 1) := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact le_trans h1 (Nat.add_le_add h2 h3)
    have hdist : (s0.2.2.2.2 + 1) * (10 ^ 36 * B ^ 3 + 10 ^ 36) =
        10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) + 10 ^ 36 * (s0.2.2.2.2 + 1) :=
      (fun a c d => by ring) (10 ^ 36) (s0.2.2.2.2 + 1) (B ^ 3)
    have hL : ∀ a b c d : ℕ, a + b + c + d = b + (a + c + d) := fun _ _ _ _ => by ring
    rw [hL, hdist]
    have hsum : 10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) + 10 ^ 36 * (s0.2.2.2.2 + 1) +
        (10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) + 10 ^ 36 * (s0.2.2.2.2 + 1)) =
        2 * 10 ^ 36 * ((s0.2.2.2.2 + 1) * B ^ 3) + 2 * 10 ^ 36 * (s0.2.2.2.2 + 1) :=
      (fun a b c => by ring) (10 ^ 36) ((s0.2.2.2.2 + 1) * B ^ 3) (s0.2.2.2.2 + 1)
    exact le_trans (Nat.add_le_add_left hC _) (by rw [hsum])
  · have h1 : max (3 * 10 ^ 14 * B + 3 * 10 ^ 14)
        (max (clogEnc s0).length (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length) ≤
        3 * 10 ^ 14 * B + 3 * 10 ^ 14 :=
      max_le le_rfl (max_le
        (le_trans hs0L (Nat.add_le_add (Nat.mul_le_mul_right B (by norm_num)) (by norm_num)))
        (le_trans hOutL (Nat.add_le_add (Nat.mul_le_mul_right B (by norm_num)) (by norm_num))))
    have h2 : 1 + (clogEnc s0).length +
        (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤
        10 ^ 14 * B + 10 ^ 14 :=
      le_trans (show 1 + (clogEnc s0).length +
          (int2Enc (clogLoop s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.2.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2.1)).length ≤
          200 * B + 200 by omega)
        (Nat.add_le_add (Nat.mul_le_mul_right B (by norm_num)) (by norm_num))
    have hL : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hL]
    have h3 : 3 * 10 ^ 14 * B + 3 * 10 ^ 14 + (10 ^ 14 * B + 10 ^ 14) = 4 * 10 ^ 14 * B + 4 * 10 ^ 14 :=
      (fun a w => by ring) (10 ^ 14) B
    exact le_trans (Nat.add_le_add h1 h2) (by rw [h3])

attribute [irreducible] tmClogLoop

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
