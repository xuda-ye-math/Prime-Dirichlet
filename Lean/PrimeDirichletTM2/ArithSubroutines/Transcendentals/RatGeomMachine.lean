import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SeriesCore

/-!
# Rational-Ratio Geometric Series `FinTM2` Realization (`Transcendentals.RatGeomMachine`)

Exports `[irreducible]` `tmRatGeomSum` and `tmRatGeomSum_cost`, realizing `ratGeomSum`
in `O((K + 1) * (|numMul|+|denDiv|+|dStep|+|pow0|+|d0|+|K|+1)^2)` time and linear space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

private abbrev ratGeomStateEnc : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → List Bool :=
  pairBitEnc nat3Enc nat4Enc
private def ratGeomStepFn (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ⊕ ℕ :=
  if s.2.2.2 = 0 then .inr s.2.1.1
  else .inl (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
                   (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)))

private noncomputable def tmRatGeomAcc :
    TM2Spec ratGeomStateEnc natEnc (fun s => s.2.1.1 + s.2.1.2 / s.2.2.1) :=
  let mR := TM2Spec.snd nat3Enc nat4Enc
  let mAcc := TM2Spec.comp mR tmP4_1
  let mPow := TM2Spec.comp mR tmP4_2
  let mD := TM2Spec.comp mR tmP4_3
  TM2Spec.comp (TM2Spec.pair mAcc (TM2Spec.comp (TM2Spec.pair mPow mD) tmNatDiv)) tmNatAdd

private lemma tmRatGeomAcc_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomAcc.timeOf s ≤
      11 * 10 ^ 9 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) ^ 2 + 11 * 10 ^ 9 ∧
    tmRatGeomAcc.spaceOf s ≤
      7 * 10 ^ 4 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 7 * 10 ^ 4 := by
  dsimp only [tmRatGeomAcc]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 4 * W + 8 := by rw [nat4Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc nat4Enc s).length ≤ 8 * W + 18 := by rw [pairBitEnc_length]; omega
  have hqL : (natEnc (s.2.1.2 / s.2.2.1)).length ≤ W := le_trans (natEnc_length_div_le _ _) (by omega)
  have hacc'L : (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.1.1 (s.2.1.2 / s.2.2.1); omega
  have hR : (TM2Spec.snd nat3Enc nat4Enc).timeOf s ≤ 60 * W ^ 2 + 60 ∧
      (TM2Spec.snd nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP4c := tmP4_cost s.2; dsimp only at hP4c
  have hAcc := comp_ts_poly _ tmP4_1 s hR
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hPow := comp_ts_poly _ tmP4_2 s hR
    ⟨le_trans hP4c.2.1.1 (by omega), le_trans hP4c.2.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hD := comp_ts_poly _ tmP4_3 s hR
    ⟨le_trans hP4c.2.2.1.1 (by omega), le_trans hP4c.2.2.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hDivP := pair_ts_poly _ _ s hPow hD (cT := 4000) (cS := 900) (by omega) (by omega) (by norm_num) (by norm_num)
  have hleDiv : (natEnc s.2.1.2).length + (natEnc s.2.2.1).length + 1 ≤ W := by omega
  have hAddAcc : tmNatAdd.timeOf (s.2.1.1, s.2.1.2 / s.2.2.1) ≤ 50 * W ^ 2 + 50 ∧
      tmNatAdd.spaceOf (s.2.1.1, s.2.1.2 / s.2.2.1) ≤ 50 * W + 50 :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hL_div_t : 4 * (pairBitEnc nat3Enc nat4Enc s).length + 4 * (nat2Enc (s.2.1.2, s.2.2.1)).length +
      4 * (natEnc (s.2.1.2 / s.2.2.1)).length + 18 ≤ 200 * W ^ 2 + 200 := by rw [nat2Enc_len]; dsimp only; omega
  have hL_div_s : 2 * (pairBitEnc nat3Enc nat4Enc s).length + (nat2Enc (s.2.1.2, s.2.2.1)).length +
      2 * (natEnc (s.2.1.2 / s.2.2.1)).length + 1 ≤ 100 * W + 100 := by rw [nat2Enc_len]; dsimp only; omega
  have hL_ap_t : 6 * (pairBitEnc nat3Enc nat4Enc s).length + 4 * (natEnc s.2.1.1).length +
      4 * (natEnc (s.2.1.2 / s.2.2.1)).length + 22 ≤ 200 * W ^ 2 + 200 := by omega
  have hL_ap_s : 3 * (pairBitEnc nat3Enc nat4Enc s).length + 3 * (natEnc s.2.1.1).length +
      2 * (natEnc (s.2.1.2 / s.2.2.1)).length + 3 ≤ 150 * W + 150 := by omega
  have hL_a_t : 4 * (pairBitEnc nat3Enc nat4Enc s).length + 4 * (nat2Enc (s.2.1.1, s.2.1.2 / s.2.2.1)).length +
      4 * (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length + 18 ≤ 200 * W ^ 2 + 200 := by rw [nat2Enc_len]; dsimp only; omega
  have hL_a_s : 2 * (pairBitEnc nat3Enc nat4Enc s).length + (nat2Enc (s.2.1.1, s.2.1.2 / s.2.2.1)).length +
      2 * (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length + 1 ≤ 100 * W + 100 := by rw [nat2Enc_len]; dsimp only; omega
  have hDivC : tmNatDiv.timeOf (s.2.1.2, s.2.2.1) ≤ 5 * 10 ^ 8 * W ^ 2 + 5 * 10 ^ 8 ∧
      tmNatDiv.spaceOf (s.2.1.2, s.2.2.1) ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 := by
    have h1 := tmNatDiv_timeOf_le (s.2.1.2, s.2.2.1); have h2 := tmNatDiv_spaceOf_le (s.2.1.2, s.2.2.1)
    dsimp only at h1 h2
    exact ⟨le_trans h1 (Nat.add_le_add (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hleDiv 2)) (by norm_num)),
           le_trans h2 (Nat.add_le_add (Nat.mul_le_mul (by norm_num) hleDiv) (by norm_num))⟩
  have hDiv := comp_ts_poly _ tmNatDiv s hDivP hDivC (cT := 2 * 10 ^ 9) (cS := 5 * 10 ^ 4)
    hL_div_t hL_div_s (by norm_num) (by norm_num)
  have hAcc'P := pair_ts_poly _ _ s hAcc hDiv (cT := 5 * 10 ^ 9) (cS := 6 * 10 ^ 4)
    hL_ap_t hL_ap_s (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmNatAdd s hAcc'P hAddAcc (cT := 11 * 10 ^ 9) (cS := 7 * 10 ^ 4)
    hL_a_t hL_a_s (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomAcc

private noncomputable def tmRatGeomPow :
    TM2Spec ratGeomStateEnc natEnc (fun s => ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2) :=
  let mL := TM2Spec.fst nat3Enc nat4Enc
  let mR := TM2Spec.snd nat3Enc nat4Enc
  let mNum := TM2Spec.comp mL tmP3_1
  let mDen := TM2Spec.comp mL tmP3_2
  let mPow := TM2Spec.comp mR tmP4_2
  TM2Spec.comp (TM2Spec.pair mNum (TM2Spec.pair mDen mPow)) tmRatGeomNextPow

private lemma tmRatGeomPow_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomPow.timeOf s ≤
      55 * 10 ^ 9 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) ^ 2 + 55 * 10 ^ 9 ∧
    tmRatGeomPow.spaceOf s ≤
      25 * 10 ^ 4 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 25 * 10 ^ 4 := by
  dsimp only [tmRatGeomPow]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 4 * W + 8 := by rw [nat4Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc nat4Enc s).length ≤ 8 * W + 18 := by rw [pairBitEnc_length]; omega
  have hpow'L : (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length ≤ W :=
    le_trans (natEnc_length_mono (ratGeomNextPow_le _ _ _)) (by omega)
  have hL : (TM2Spec.fst nat3Enc nat4Enc).timeOf s ≤ 60 * W ^ 2 + 60 ∧
      (TM2Spec.fst nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hR : (TM2Spec.snd nat3Enc nat4Enc).timeOf s ≤ 60 * W ^ 2 + 60 ∧
      (TM2Spec.snd nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3c := tmP3_cost s.1; dsimp only at hP3c
  have hP4c := tmP4_cost s.2; dsimp only at hP4c
  have hNum := comp_ts_poly _ tmP3_1 s hL
    ⟨le_trans hP3c.1.1 (by omega), le_trans hP3c.1.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hDen := comp_ts_poly _ tmP3_2 s hL
    ⟨le_trans hP3c.2.1.1 (by omega), le_trans hP3c.2.1.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hPow := comp_ts_poly _ tmP4_2 s hR
    ⟨le_trans hP4c.2.1.1 (by omega), le_trans hP4c.2.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hDP := pair_ts_poly _ _ s hDen hPow (cT := 4000) (cS := 900) (by omega) (by omega) (by norm_num) (by norm_num)
  have hNDP := pair_ts_poly _ _ s hNum hDP (cT := 10 ^ 4) (cS := 1500)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hleNp : (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.2.1.2).length + 1 ≤ W := by omega
  have hL_np_t : 4 * (pairBitEnc nat3Enc nat4Enc s).length + 4 * (nat3Enc (s.1.1, (s.1.2.1, s.2.1.2))).length +
      4 * (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length + 18 ≤ 200 * W ^ 2 + 200 := by
    rw [nat3Enc_len]; dsimp only; omega
  have hL_np_s : 2 * (pairBitEnc nat3Enc nat4Enc s).length + (nat3Enc (s.1.1, (s.1.2.1, s.2.1.2))).length +
      2 * (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length + 1 ≤ 100 * W + 100 := by
    rw [nat3Enc_len]; dsimp only; omega
  have hNpRaw := tmRatGeomNextPow_cost (s.1.1, (s.1.2.1, s.2.1.2))
  have hNpC : tmRatGeomNextPow.timeOf (s.1.1, (s.1.2.1, s.2.1.2)) ≤ 25 * 10 ^ 9 * W ^ 2 + 25 * 10 ^ 9 ∧
      tmRatGeomNextPow.spaceOf (s.1.1, (s.1.2.1, s.2.1.2)) ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 :=
    ⟨le_trans hNpRaw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleNp 2)) le_rfl),
     le_trans hNpRaw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hleNp) le_rfl)⟩
  exact comp_ts_poly _ tmRatGeomNextPow s hNDP hNpC (cT := 55 * 10 ^ 9) (cS := 25 * 10 ^ 4)
    hL_np_t hL_np_s (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomPow

private noncomputable def tmRatGeomAccPow :
    TM2Spec ratGeomStateEnc nat2Enc
      (fun s => (s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)) :=
  TM2Spec.pair tmRatGeomAcc tmRatGeomPow

private lemma tmRatGeomAccPow_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomAccPow.timeOf s ≤
      15 * 10 ^ 10 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) ^ 2 + 15 * 10 ^ 10 ∧
    tmRatGeomAccPow.spaceOf s ≤
      4 * 10 ^ 5 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 4 * 10 ^ 5 := by
  dsimp only [tmRatGeomAccPow]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 4 * W + 8 := by rw [nat4Enc_len]; omega
  have hsL : (ratGeomStateEnc s).length ≤ 8 * W + 18 := by
    simp only [ratGeomStateEnc, pairBitEnc_length]; omega
  have hqL : (natEnc (s.2.1.2 / s.2.2.1)).length ≤ W := le_trans (natEnc_length_div_le _ _) (by omega)
  have hacc'L : (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.1.1 (s.2.1.2 / s.2.2.1); omega
  have hpow'L : (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length ≤ W :=
    le_trans (natEnc_length_mono (ratGeomNextPow_le _ _ _)) (by omega)
  have hL_fin_t : 6 * (ratGeomStateEnc s).length + 4 * (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length +
      4 * (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length + 22 ≤ 200 * W ^ 2 + 200 := by omega
  have hL_fin_s : 3 * (ratGeomStateEnc s).length + 3 * (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length +
      2 * (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length + 3 ≤ 150 * W + 150 := by omega
  exact pair_ts_poly tmRatGeomAcc tmRatGeomPow s (tmRatGeomAcc_cost s) (tmRatGeomPow_cost s)
    (cT := 15 * 10 ^ 10) (cS := 4 * 10 ^ 5) hL_fin_t hL_fin_s (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomAccPow

private noncomputable def tmRatGeomDRem :
    TM2Spec ratGeomStateEnc nat2Enc (fun s => (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)) :=
  let mDStep := TM2Spec.comp (TM2Spec.fst nat3Enc nat4Enc) tmP3_3
  let mR := TM2Spec.snd nat3Enc nat4Enc
  let mD' := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mR tmP4_3) mDStep) tmNatAdd
  let mRem' := TM2Spec.comp (TM2Spec.comp mR tmP4_4) (tmSubConst 1)
  TM2Spec.pair mD' mRem'

private lemma tmRatGeomDRem_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomDRem.timeOf s ≤
      3 * 10 ^ 4 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 3 * 10 ^ 4 ∧
    tmRatGeomDRem.spaceOf s ≤
      2500 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 2500 := by
  dsimp only [tmRatGeomDRem]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have h1L : (nat3Enc s.1).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 7 * W + 10 := by rw [nat4Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc nat4Enc s).length ≤ 15 * W + 20 := by rw [pairBitEnc_length]; omega
  have hd'L : (natEnc (s.2.2.1 + s.1.2.2)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.2.1 s.1.2.2; omega
  have hrem'L : (natEnc (s.2.2.2 - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ _) (by omega)
  have hL : (TM2Spec.fst nat3Enc nat4Enc).timeOf s ≤ 60 * W + 60 ∧
      (TM2Spec.fst nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hR : (TM2Spec.snd nat3Enc nat4Enc).timeOf s ≤ 60 * W + 60 ∧
      (TM2Spec.snd nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3c := tmP3_cost s.1; dsimp only at hP3c
  have hP4c := tmP4_cost s.2; dsimp only at hP4c
  have hDStep := comp_ts_poly _ tmP3_3 s hL
    ⟨le_trans hP3c.2.2.1 (by omega), le_trans hP3c.2.2.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hD := comp_ts_poly _ tmP4_3 s hR
    ⟨le_trans hP4c.2.2.1.1 (by omega), le_trans hP4c.2.2.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRem := comp_ts_poly _ tmP4_4 s hR
    ⟨le_trans hP4c.2.2.2.1 (by omega), le_trans hP4c.2.2.2.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hD'P := pair_ts_poly _ _ s hD hDStep (cT := 4000) (cS := 900) (by omega) (by omega) (by norm_num) (by norm_num)
  have hD' := comp_ts_poly _ tmNatAdd s hD'P
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 10 ^ 4) (cS := 1200)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hRem' := comp_ts_poly _ (tmSubConst 1) s hRem
    ⟨le_trans (tmSubConst_cost 1 _).1 (by rw [natEnc_length_one]; omega),
     le_trans (tmSubConst_cost 1 _).2 (by rw [natEnc_length_one]; omega)⟩
    (c₂ := 400) (s₂ := 150) (cT := 3000) (cS := 700) (by omega) (by omega) (by norm_num) (by norm_num)
  exact pair_ts_poly _ _ s hD' hRem' (cT := 3 * 10 ^ 4) (cS := 2500)
    (by dsimp only [ratGeomStateEnc]; omega) (by dsimp only [ratGeomStateEnc]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomDRem

private noncomputable def tmRatGeomNextState :
    TM2Spec ratGeomStateEnc nat4Enc
      (fun s => ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
                 (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))) :=
  TM2Spec.pair tmRatGeomAccPow tmRatGeomDRem

private lemma tmRatGeomNextState_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomNextState.timeOf s ≤
      4 * 10 ^ 11 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) ^ 2 + 4 * 10 ^ 11 ∧
    tmRatGeomNextState.spaceOf s ≤
      5 * 10 ^ 5 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 5 * 10 ^ 5 := by
  dsimp only [tmRatGeomNextState]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (nat3Enc s.1).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 7 * W + 10 := by rw [nat4Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc nat4Enc s).length ≤ 15 * W + 20 := by rw [pairBitEnc_length]; omega
  have hqL : (natEnc (s.2.1.2 / s.2.2.1)).length ≤ W := le_trans (natEnc_length_div_le _ _) (by omega)
  have hacc'L : (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.1.1 (s.2.1.2 / s.2.2.1); omega
  have hpow'L : (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length ≤ W :=
    le_trans (natEnc_length_mono (ratGeomNextPow_le _ _ _)) (by omega)
  have hd'L : (natEnc (s.2.2.1 + s.1.2.2)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.2.1 s.1.2.2; omega
  have hrem'L : (natEnc (s.2.2.2 - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ _) (by omega)
  have hL_t : 6 * (pairBitEnc nat3Enc nat4Enc s).length +
      4 * (nat2Enc (s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length +
      4 * (nat2Enc (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)).length + 22 ≤ 200 * W ^ 2 + 200 := by
    simp only [nat2Enc_len]; omega
  have hL_s : 3 * (pairBitEnc nat3Enc nat4Enc s).length +
      3 * (nat2Enc (s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length +
      2 * (nat2Enc (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)).length + 3 ≤ 150 * W + 150 := by
    simp only [nat2Enc_len]; omega
  have hDR : tmRatGeomDRem.timeOf s ≤ 3 * 10 ^ 4 * W ^ 2 + 3 * 10 ^ 4 ∧
      tmRatGeomDRem.spaceOf s ≤ 2500 * W + 2500 :=
    ⟨le_trans (tmRatGeomDRem_cost s).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hWsq) le_rfl),
     (tmRatGeomDRem_cost s).2⟩
  exact pair_ts_poly tmRatGeomAccPow tmRatGeomDRem s (tmRatGeomAccPow_cost s) hDR
    (cT := 4 * 10 ^ 11) (cS := 5 * 10 ^ 5) hL_t hL_s (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomNextState

private noncomputable def tmRatGeomStep :
    TM2Spec ratGeomStateEnc (sumBitEnc ratGeomStateEnc natEnc) ratGeomStepFn :=
  let mR := TM2Spec.snd nat3Enc nat4Enc
  let mRem0 := TM2Spec.comp (TM2Spec.comp mR tmP4_4) tmIsZero
  let mDone := TM2Spec.comp (TM2Spec.comp mR tmP4_1) (tmInr ratGeomStateEnc natEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst nat3Enc nat4Enc) tmRatGeomNextState)
    (tmInl ratGeomStateEnc natEnc)
  let m := TM2Spec.cond mRem0 mDone mNext
  m.weaken (fun s => by unfold ratGeomStepFn; by_cases h : s.2.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmRatGeomStep_cost (s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    tmRatGeomStep.timeOf s ≤
      5 * 10 ^ 12 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) ^ 2 + 5 * 10 ^ 12 ∧
    tmRatGeomStep.spaceOf s ≤
      10 ^ 6 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
        (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
        (natEnc s.2.2.2).length + 1) + 10 ^ 6 := by
  dsimp only [tmRatGeomStep, TM2Spec.weaken]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
    (natEnc s.2.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 2 := by rw [nat3Enc_len]; omega
  have h2L : (nat4Enc s.2).length ≤ 4 * W + 4 := by rw [nat4Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc nat4Enc s).length ≤ 8 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hqL : (natEnc (s.2.1.2 / s.2.2.1)).length ≤ W := le_trans (natEnc_length_div_le _ _) (by omega)
  have hacc'L : (natEnc (s.2.1.1 + s.2.1.2 / s.2.2.1)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.1.1 (s.2.1.2 / s.2.2.1); omega
  have hpow'L : (natEnc (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)).length ≤ W :=
    le_trans (natEnc_length_mono (ratGeomNextPow_le _ _ _)) (by omega)
  have hd'L : (natEnc (s.2.2.1 + s.1.2.2)).length ≤ W + 1 := by
    have := natEnc_length_add_le s.2.2.1 s.1.2.2; omega
  have hrem'L : (natEnc (s.2.2.2 - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ _) (by omega)
  have hNx4L : (nat4Enc ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
      (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))).length ≤ 9 * W + 14 := by rw [nat4Enc_len]; dsimp only; omega
  have hNxL : (ratGeomStateEnc (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
      (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)))).length ≤ 13 * W + 20 := by
    simp only [ratGeomStateEnc, pairBitEnc_length]; omega
  have hPairLt : 6 * (pairBitEnc nat3Enc nat4Enc s).length + 4 * (nat3Enc s.1).length +
      4 * (nat4Enc ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))).length + 22 ≤ 200 * W ^ 2 + 200 := by omega
  have hPairLs : 3 * (pairBitEnc nat3Enc nat4Enc s).length + 3 * (nat3Enc s.1).length +
      2 * (nat4Enc ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))).length + 3 ≤ 150 * W + 150 := by omega
  have hInlT : (tmInl ratGeomStateEnc natEnc).timeOf
      (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))) ≤ 100 * W ^ 2 + 100 :=
    le_trans (tmInl_timeOf_le _ _ _) (by omega)
  have hInlS : (tmInl ratGeomStateEnc natEnc).spaceOf
      (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))) ≤ 100 * W + 100 :=
    le_trans (tmInl_spaceOf_le _ _ _) (by omega)
  have hNextLt : 4 * (pairBitEnc nat3Enc nat4Enc s).length +
      4 * (ratGeomStateEnc (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)))).length +
      4 * (sumBitEnc ratGeomStateEnc natEnc (Sum.inl (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1,
        ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2), (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))))).length + 18 ≤
      200 * W ^ 2 + 200 := by rw [sumBitEnc_inl_len]; omega
  have hNextLs : 2 * (pairBitEnc nat3Enc nat4Enc s).length +
      (ratGeomStateEnc (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
        (s.2.2.1 + s.1.2.2, s.2.2.2 - 1)))).length +
      2 * (sumBitEnc ratGeomStateEnc natEnc (Sum.inl (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1,
        ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2), (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))))).length + 1 ≤
      100 * W + 100 := by rw [sumBitEnc_inl_len]; omega
  have hCondLt : 6 * (pairBitEnc nat3Enc nat4Enc s).length +
      4 * (sumBitEnc ratGeomStateEnc natEnc (if decide (s.2.2.2 = 0) = true then Sum.inr s.2.1.1
        else Sum.inl (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
          (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))))).length + 20 ≤ 200 * W ^ 2 + 200 := by
    split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> omega
  have hCondLs : 3 * (pairBitEnc nat3Enc nat4Enc s).length +
      2 * (sumBitEnc ratGeomStateEnc natEnc (if decide (s.2.2.2 = 0) = true then Sum.inr s.2.1.1
        else Sum.inl (s.1, ((s.2.1.1 + s.2.1.2 / s.2.2.1, ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2),
          (s.2.2.1 + s.1.2.2, s.2.2.2 - 1))))).length + 1 ≤ 150 * W + 150 := by
    split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> omega
  have hL : (TM2Spec.fst nat3Enc nat4Enc).timeOf s ≤ 60 * W ^ 2 + 60 ∧
      (TM2Spec.fst nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hR : (TM2Spec.snd nat3Enc nat4Enc).timeOf s ≤ 60 * W ^ 2 + 60 ∧
      (TM2Spec.snd nat3Enc nat4Enc).spaceOf s ≤ 40 * W + 40 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP4c := tmP4_cost s.2; dsimp only at hP4c
  have hRem := comp_ts_poly _ tmP4_4 s hR
    ⟨le_trans hP4c.2.2.2.1 (by omega), le_trans hP4c.2.2.2.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRem0 := comp_ts_poly _ tmIsZero s hRem
    ⟨le_trans (tmIsZero_cost _).1 (by omega), le_trans (tmIsZero_cost _).2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 2500) (cS := 500)
    (by rw [boolBitEnc_len]; omega) (by rw [boolBitEnc_len]; omega) (by norm_num) (by norm_num)
  have hAcc := comp_ts_poly _ tmP4_1 s hR
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
    (c₂ := 150) (s₂ := 80) (cT := 800) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hDone := comp_ts_poly _ (tmInr ratGeomStateEnc natEnc) s hAcc
    ⟨le_trans (tmInr_timeOf_le _ _ _) (by omega), le_trans (tmInr_spaceOf_le _ _ _) (by omega)⟩
    (c₂ := 20) (s₂ := 20) (cT := 2500) (cS := 500)
    (by rw [sumBitEnc_inr_len]; omega) (by rw [sumBitEnc_inr_len]; omega) (by norm_num) (by norm_num)
  have hPair := pair_ts_poly _ tmRatGeomNextState s hL (tmRatGeomNextState_cost s)
    (cT := 9 * 10 ^ 11) (cS := 6 * 10 ^ 5) hPairLt hPairLs (by norm_num) (by norm_num)
  have hNext := comp_ts_poly _ (tmInl ratGeomStateEnc natEnc) s hPair
    ⟨hInlT, hInlS⟩
    (c₂ := 100) (s₂ := 100) (cT := 2 * 10 ^ 12) (cS := 7 * 10 ^ 5)
    hNextLt hNextLs (by norm_num) (by norm_num)
  exact cond_ts_poly _ _ _ s hRem0
    ⟨by split_ifs
        · exact le_trans hDone.1 (Nat.add_le_add (Nat.mul_le_mul_right (W ^ 2) (by norm_num)) (by norm_num))
        · exact hNext.1,
     by split_ifs
        · exact le_trans hDone.2 (Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))
        · exact hNext.2⟩
    (c₂ := 2 * 10 ^ 12) (s₂ := 7 * 10 ^ 5) (cT := 5 * 10 ^ 12) (cS := 10 ^ 6)
    hCondLt hCondLs (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomStep

private def ratGeomMaxW (s0 : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  4 * ((natEnc s0.1.1).length + (natEnc s0.1.2.1).length + (natEnc s0.1.2.2).length +
    (natEnc s0.2.1.1).length + (natEnc s0.2.1.2).length + (natEnc s0.2.2.1).length +
    (natEnc s0.2.2.2).length + 4)

private lemma ratGeomLoop_hW (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (h1 : s.1 = s0.1) (hpow : s.2.1.2 ≤ s0.2.1.2) (hrem : s.2.2.2 ≤ s0.2.2.2)
    (hd : s.2.2.1 ≤ s0.2.2.1 + s0.1.2.2 * (s0.2.2.2 - s.2.2.2))
    (hacc : s.2.1.1 ≤ s0.2.1.1 + s0.2.2.2 * s0.2.1.2) :
    (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
      (natEnc s.2.2.2).length + 1 ≤ ratGeomMaxW s0 := by
  have hl1 : (natEnc s.1.1).length = (natEnc s0.1.1).length := by rw [h1]
  have hl2 : (natEnc s.1.2.1).length = (natEnc s0.1.2.1).length := by rw [h1]
  have hl3 : (natEnc s.1.2.2).length = (natEnc s0.1.2.2).length := by rw [h1]
  have hlPow := natEnc_length_mono hpow
  have hlRem := natEnc_length_mono hrem
  have hlD : (natEnc s.2.2.1).length ≤ (natEnc s0.2.2.1).length + (natEnc s0.1.2.2).length +
      (natEnc s0.2.2.2).length + 1 := by
    have ha := natEnc_length_mono (le_trans hd (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
    have hb := natEnc_length_add_le s0.2.2.1 (s0.1.2.2 * s0.2.2.2)
    have hc := natEnc_length_mul_le s0.1.2.2 s0.2.2.2; omega
  have hlAcc : (natEnc s.2.1.1).length ≤ (natEnc s0.2.1.1).length + (natEnc s0.2.2.2).length +
      (natEnc s0.2.1.2).length + 1 := by
    have ha := natEnc_length_mono hacc
    have hb := natEnc_length_add_le s0.2.1.1 (s0.2.2.2 * s0.2.1.2)
    have hc := natEnc_length_mul_le s0.2.2.2 s0.2.1.2; omega
  dsimp only [ratGeomMaxW]; omega

private lemma ratGeomLoop_lens (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (hW : (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (natEnc s.2.2.1).length +
      (natEnc s.2.2.2).length + 1 ≤ ratGeomMaxW s0) :
    (ratGeomStateEnc s).length ≤ 15 * ratGeomMaxW s0 + 20 ∧
    Sum.elim (fun x' => (ratGeomStateEnc x').length) (fun y => (natEnc y).length)
      (ratGeomStepFn s) ≤ 18 * ratGeomMaxW s0 + 26 := by
  refine ⟨by simp only [ratGeomStateEnc, pairBitEnc_length]; omega, ?_⟩
  dsimp only [ratGeomStepFn]; split_ifs
  · simp only [Sum.elim_inr]; omega
  · simp only [Sum.elim_inl, ratGeomStateEnc, pairBitEnc_length]
    have := natEnc_length_div_le s.2.1.2 s.2.2.1
    have := natEnc_length_add_le s.2.1.1 (s.2.1.2 / s.2.2.1)
    have := natEnc_length_mono (ratGeomNextPow_le s.1.1 s.1.2.1 s.2.1.2)
    have := natEnc_length_add_le s.2.2.1 s.1.2.2
    have := natEnc_length_sub_le s.2.2.2 1; omega

private def ratGeomInv (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  s.1 = s0.1 ∧
  s.2.1.2 ≤ s0.2.1.2 ∧
  s.2.2.2 ≤ s0.2.2.2 ∧
  s.2.2.1 ≤ s0.2.2.1 + s0.1.2.2 * (s0.2.2.2 - s.2.2.2) ∧
  s.2.1.1 ≤ s0.2.1.1 + s0.2.2.2 * s0.2.1.2 ∧
  s.2.1.1 + ratGeomSum s.1.1 s.1.2.1 s.1.2.2 s.2.1.2 s.2.2.1 s.2.2.2 =
    s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2

private lemma ratGeomLoop_step_time (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (h : ratGeomInv s0 s) :
    2 * tmRatGeomStep.timeOf s + 4 * (ratGeomStateEnc s).length +
      4 * Sum.elim (fun x' => (ratGeomStateEnc x').length) (fun y => (natEnc y).length)
        (ratGeomStepFn s) + 12 ≤
      12 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 12 * 10 ^ 12 := by
  rcases h with ⟨h1, hpow, hrem, hd, hacc, _⟩
  have hW := ratGeomLoop_hW s0 s h1 hpow hrem hd hacc
  have ⟨hL1, hL2⟩ := ratGeomLoop_lens s0 s hW
  have hW1 : 1 ≤ ratGeomMaxW s0 := by dsimp only [ratGeomMaxW]; omega
  have hWsq : ratGeomMaxW s0 ≤ (ratGeomMaxW s0) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
  have hsmall0 : 4 * (ratGeomStateEnc s).length +
      4 * Sum.elim (fun x' => (ratGeomStateEnc x').length) (fun y => (natEnc y).length)
        (ratGeomStepFn s) + 12 ≤ 200 * ratGeomMaxW s0 + 200 := by omega
  have hsmall : 4 * (ratGeomStateEnc s).length +
      4 * Sum.elim (fun x' => (ratGeomStateEnc x').length) (fun y => (natEnc y).length)
        (ratGeomStepFn s) + 12 ≤ 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 10 ^ 12 :=
    le_trans hsmall0 (Nat.add_le_add (Nat.mul_le_mul (by norm_num) hWsq) (by norm_num))
  have hC := le_trans (tmRatGeomStep_cost s).1
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)) le_rfl)
  have h2C : 2 * tmRatGeomStep.timeOf s ≤
      10 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 10 * 10 ^ 12 := by
    have := Nat.mul_le_mul_left 2 hC
    have heq : 2 * (5 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 5 * 10 ^ 12) =
        10 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 10 * 10 ^ 12 := by ring
    rwa [heq] at this
  have hre : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
  rw [hre]
  refine le_trans (Nat.add_le_add h2C hsmall) ?_
  have hfin : (10 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 10 * 10 ^ 12) +
      (10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 10 ^ 12) =
      11 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 11 * 10 ^ 12 := by ring
  rw [hfin]
  exact Nat.add_le_add (Nat.mul_le_mul_right ((ratGeomMaxW s0) ^ 2) (by norm_num)) (by norm_num)

private lemma ratGeomLoop_step_space (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (h : ratGeomInv s0 s) :
    max (tmRatGeomStep.spaceOf s) (max (ratGeomStateEnc s).length
      (Sum.elim (fun x' => (ratGeomStateEnc x').length) (fun y => (natEnc y).length)
        (ratGeomStepFn s))) ≤ 2 * 10 ^ 6 * ratGeomMaxW s0 + 2 * 10 ^ 6 := by
  rcases h with ⟨h1, hpow, hrem, hd, hacc, _⟩
  have hW := ratGeomLoop_hW s0 s h1 hpow hrem hd hacc
  have ⟨hL1, hL2⟩ := ratGeomLoop_lens s0 s hW
  have hCS := le_trans (tmRatGeomStep_cost s).2 (Nat.add_le_add (Nat.mul_le_mul_left _ hW) le_rfl)
  exact max_le (by omega) (max_le (by omega) (by omega))

private lemma ratGeomLoop_step_inv (s0 s : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (h : ratGeomInv s0 s) :
    match ratGeomStepFn s with
    | .inr y => y = s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2
    | .inl x' => ratGeomInv s0 x' ∧
        (s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2 =
          s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2) ∧
        x'.2.2.2 < s.2.2.2 := by
  rcases h with ⟨h1, hpow, hrem, hd, hacc, hinv⟩
  dsimp only [ratGeomStepFn]
  split_ifs with hr0
  · rw [← hinv, hr0, ratGeomSum, add_zero]
  · obtain ⟨r', hr'⟩ : ∃ r', s.2.2.2 = r' + 1 := ⟨s.2.2.2 - 1, by omega⟩
    have hstep_inv :
        (s.2.1.1 + s.2.1.2 / s.2.2.1) +
          ratGeomSum s.1.1 s.1.2.1 s.1.2.2 (ratGeomNextPow s.1.1 s.1.2.1 s.2.1.2)
            (s.2.2.1 + s.1.2.2) (s.2.2.2 - 1) =
        s.2.1.1 + ratGeomSum s.1.1 s.1.2.1 s.1.2.2 s.2.1.2 s.2.2.1 s.2.2.2 := by
      rw [hr', Nat.add_sub_cancel, ratGeomSum]; omega
    have hacc' : s.2.1.1 + s.2.1.2 / s.2.2.1 ≤ s0.2.1.1 + s0.2.2.2 * s0.2.1.2 := by
      have ht0 : s.2.1.1 + s.2.1.2 / s.2.2.1 ≤
          s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2 := by
        rw [← hinv, ← hstep_inv]; exact Nat.le_add_right _ _
      exact le_trans ht0 (Nat.add_le_add_left (ratGeomSum_le_mul _ _ _ _ _ _) _)
    have hd' : s.2.2.1 + s.1.2.2 ≤ s0.2.2.1 + s0.1.2.2 * (s0.2.2.2 - (s.2.2.2 - 1)) := by
      have hsub : s0.2.2.2 - (s.2.2.2 - 1) = (s0.2.2.2 - s.2.2.2) + 1 := by omega
      have h1c : s.1.2.2 = s0.1.2.2 := by rw [h1]
      rw [h1c, hsub, mul_add, mul_one]; omega
    dsimp only [ratGeomInv]
    exact ⟨⟨h1, le_trans (ratGeomNextPow_le _ _ _) hpow, by omega, hd', hacc', hstep_inv.trans hinv⟩,
      rfl, by omega⟩

private noncomputable def tmRatGeomLoop :
    TM2Spec ratGeomStateEnc natEnc
      (fun s => s.2.1.1 + ratGeomSum s.1.1 s.1.2.1 s.1.2.2 s.2.1.2 s.2.2.1 s.2.2.2) :=
  tmLoopBounded (fun s => s.2.1.1 + ratGeomSum s.1.1 s.1.2.1 s.1.2.2 s.2.1.2 s.2.2.1 s.2.2.2)
    tmRatGeomStep
    (fun s0 => (s0.2.2.2 + 1) * (12 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 12 * 10 ^ 12))
    (fun s0 => 2 * 10 ^ 6 * ratGeomMaxW s0 + 2 * 10 ^ 6)
    (fun s0 => loopTrace_of_measure_le (ratGeomInv s0) (fun s => s.2.2.2)
      (fun _ => s0.2.1.1 + ratGeomSum s0.1.1 s0.1.2.1 s0.1.2.2 s0.2.1.2 s0.2.2.1 s0.2.2.2)
      (s0.2.2.2 + 1) (12 * 10 ^ 12 * (ratGeomMaxW s0) ^ 2 + 12 * 10 ^ 12)
      (2 * 10 ^ 6 * ratGeomMaxW s0 + 2 * 10 ^ 6)
      (fun s hs => by
        have ht := ratGeomLoop_step_time s0 s hs
        have hS := ratGeomLoop_step_space s0 s hs
        have hi := ratGeomLoop_step_inv s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hst : ratGeomStepFn s with
          | inl x' => simp only [hst, Sum.elim_inl] at ht; exact ht
          | inr y => simp only [hst, Sum.elim_inr] at ht; exact ht
        · cases hst : ratGeomStepFn s with
          | inl x' => simp only [hst, Sum.elim_inl] at hS; exact hS
          | inr y => simp only [hst, Sum.elim_inr] at hS; exact hS
        · cases hst : ratGeomStepFn s with
          | inl x' => simp only [hst] at hi ⊢; exact hi
          | inr y => simp only [hst] at hi ⊢; exact hi)
      s0 ⟨rfl, le_rfl, le_rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl⟩ (Nat.lt_succ_self _))

private lemma tmRatGeomLoop_init_cost (a b c d e f : ℕ) :
    tmRatGeomLoop.timeOf ((a, (b, c)), ((0, d), (e, f))) ≤
      4 * 10 ^ 15 * ((f + 1) * ((natEnc a).length + (natEnc b).length + (natEnc c).length +
        (natEnc d).length + (natEnc e).length + (natEnc f).length + 1) ^ 2) +
      2 * 10 ^ 13 * (f + 1) + 10 ^ 5 ∧
    tmRatGeomLoop.spaceOf ((a, (b, c)), ((0, d), (e, f))) ≤
      4 * 10 ^ 7 * ((natEnc a).length + (natEnc b).length + (natEnc c).length +
        (natEnc d).length + (natEnc e).length + (natEnc f).length + 1) + 4 * 10 ^ 7 := by
  set W := (natEnc a).length + (natEnc b).length + (natEnc c).length +
    (natEnc d).length + (natEnc e).length + (natEnc f).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hWle : W ≤ (f + 1) * W ^ 2 := le_trans hWsq (Nat.le_mul_of_pos_left _ (by omega))
  have hOutL : (natEnc (0 + ratGeomSum a b c d e f)).length ≤ 2 * W := by
    rw [zero_add]
    have h1 := natEnc_length_mono (ratGeomSum_le_mul a b c d e f)
    have h2 := natEnc_length_mul_le f d; omega
  have hMaxW : ratGeomMaxW ((a, (b, c)), ((0, d), (e, f))) ≤ 16 * W := by
    dsimp only [ratGeomMaxW]; rw [natEnc_length_zero]; omega
  dsimp only [tmRatGeomLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  simp only [ratGeomStateEnc, pairBitEnc_length, natEnc_length_zero]
  constructor
  · have hsq : (ratGeomMaxW ((a, (b, c)), ((0, d), (e, f)))) ^ 2 ≤ 256 * W ^ 2 := by
      have h0 := Nat.pow_le_pow_left hMaxW 2; have heq : (16 * W) ^ 2 = 256 * W ^ 2 := by ring
      rwa [heq] at h0
    have hStepT : 12 * 10 ^ 12 * (ratGeomMaxW ((a, (b, c)), ((0, d), (e, f)))) ^ 2 + 12 * 10 ^ 12 ≤
        35 * 10 ^ 14 * W ^ 2 + 12 * 10 ^ 12 := by
      refine Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hsq) ?_) _
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    have hLoop := Nat.mul_le_mul_left (f + 1) hStepT
    have hDist : (f + 1) * (35 * 10 ^ 14 * W ^ 2 + 12 * 10 ^ 12) =
        35 * 10 ^ 14 * ((f + 1) * W ^ 2) + 12 * 10 ^ 12 * (f + 1) := by ring
    rw [hDist] at hLoop
    have hSmall : 4 * (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
        (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        4 * (natEnc (0 + ratGeomSum a b c d e f)).length + 14 ≤ 300 * ((f + 1) * W ^ 2) + 10 ^ 4 := by
      clear hStepT hLoop hDist; omega
    have hRe : ∀ p q r s : ℕ, p + q + r + s = q + (p + r + s) := fun _ _ _ _ => by ring
    rw [hRe]
    refine le_trans (Nat.add_le_add hLoop hSmall) ?_
    have hA : ∀ x y : ℕ, (35 * 10 ^ 14 * x + 12 * 10 ^ 12 * y) + (300 * x + 10 ^ 4) ≤
        4 * 10 ^ 15 * x + 2 * 10 ^ 13 * y + 10 ^ 5 := by
      intro x y
      have h1 : 35 * 10 ^ 14 * x + 300 * x ≤ 4 * 10 ^ 15 * x := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right x (by norm_num)
      have h2 : 12 * 10 ^ 12 * y ≤ 2 * 10 ^ 13 * y := Nat.mul_le_mul_right y (by norm_num)
      have h3 : (10 ^ 4 : ℕ) ≤ 10 ^ 5 := by norm_num
      have hre : (35 * 10 ^ 14 * x + 12 * 10 ^ 12 * y) + (300 * x + 10 ^ 4) =
          (35 * 10 ^ 14 * x + 300 * x) + 12 * 10 ^ 12 * y + 10 ^ 4 := by ring
      rw [hre]; exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
    exact hA ((f + 1) * W ^ 2) (f + 1)
  · clear hWsq hWle
    have hS1 : 2 * 10 ^ 6 * ratGeomMaxW ((a, (b, c)), ((0, d), (e, f))) + 2 * 10 ^ 6 ≤
        32 * 10 ^ 6 * W + 2 * 10 ^ 6 := by
      have := Nat.mul_le_mul_left (2 * 10 ^ 6) hMaxW
      have heq : 2 * 10 ^ 6 * (16 * W) = 32 * 10 ^ 6 * W := by ring
      rw [heq] at this; exact Nat.add_le_add_right this _
    have hInL : 2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
        (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length)) ≤
        8 * W + 16 := by omega
    have hMax : max (2 * 10 ^ 6 * ratGeomMaxW ((a, (b, c)), ((0, d), (e, f))) + 2 * 10 ^ 6)
        (max (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
          (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length)))
          (natEnc (0 + ratGeomSum a b c d e f)).length) ≤ 32 * 10 ^ 6 * W + 2 * 10 ^ 6 :=
      max_le hS1 (max_le (le_trans hInL (Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num)))
        (le_trans hOutL (le_trans (Nat.mul_le_mul_right W (by norm_num)) (Nat.le_add_right _ _))))
    have hRest : 1 + (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
        (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        (natEnc (0 + ratGeomSum a b c d e f)).length ≤ 10 ^ 6 * W + 10 ^ 6 := by
      clear hS1 hMax; omega
    have hre : ∀ p q r s : ℕ, p + q + r + s = p + (q + r + s) := fun _ _ _ _ => by ring
    rw [hre]
    refine le_trans (Nat.add_le_add hMax hRest) ?_
    have hfin : (32 * 10 ^ 6 * W + 2 * 10 ^ 6) + (10 ^ 6 * W + 10 ^ 6) =
        33 * 10 ^ 6 * W + 3 * 10 ^ 6 := by ring
    rw [hfin]
    exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num)

attribute [irreducible] tmRatGeomLoop

private noncomputable def tmRatGeomInit :
    TM2Spec ratGeomInEnc ratGeomStateEnc
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => (p.1, ((0, p.2.1), (p.2.2.1, p.2.2.2)))) :=
  let mL := TM2Spec.fst nat3Enc nat3Enc
  let mR := TM2Spec.snd nat3Enc nat3Enc
  let mInit4 :=
    TM2Spec.pair (TM2Spec.pair (TM2Spec.const ratGeomInEnc natEnc 0) (TM2Spec.comp mR tmP3_1))
      (TM2Spec.pair (TM2Spec.comp mR tmP3_2) (TM2Spec.comp mR tmP3_3))
  TM2Spec.pair mL mInit4

private lemma tmRatGeomInit_cost (a b c d e f : ℕ) :
    tmRatGeomInit.timeOf ((a, (b, c)), (d, (e, f))) ≤
      2 * 10 ^ 4 * ((natEnc a).length + (natEnc b).length + (natEnc c).length +
        (natEnc d).length + (natEnc e).length + (natEnc f).length + 1) + 2 * 10 ^ 4 ∧
    tmRatGeomInit.spaceOf ((a, (b, c)), (d, (e, f))) ≤
      2000 * ((natEnc a).length + (natEnc b).length + (natEnc c).length +
        (natEnc d).length + (natEnc e).length + (natEnc f).length + 1) + 2000 := by
  dsimp only [tmRatGeomInit]
  set W := (natEnc a).length + (natEnc b).length + (natEnc c).length +
    (natEnc d).length + (natEnc e).length + (natEnc f).length + 1
  have h1L : (nat3Enc (a, (b, c))).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; dsimp only; omega
  have h2L : (nat3Enc (d, (e, f))).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; dsimp only; omega
  have hpL : (pairBitEnc nat3Enc nat3Enc ((a, (b, c)), (d, (e, f)))).length ≤ 12 * W + 14 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL : (TM2Spec.fst nat3Enc nat3Enc).timeOf ((a, (b, c)), (d, (e, f))) ≤ 40 * W + 40 ∧
      (TM2Spec.fst nat3Enc nat3Enc).spaceOf ((a, (b, c)), (d, (e, f))) ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have hR : (TM2Spec.snd nat3Enc nat3Enc).timeOf ((a, (b, c)), (d, (e, f))) ≤ 40 * W + 40 ∧
      (TM2Spec.snd nat3Enc nat3Enc).spaceOf ((a, (b, c)), (d, (e, f))) ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
  have hP3c := tmP3_cost (d, (e, f)); dsimp only at hP3c
  have hD := comp_ts_poly _ tmP3_1 _ hR
    ⟨le_trans hP3c.1.1 (by omega), le_trans hP3c.1.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 500) (cS := 200) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hE := comp_ts_poly _ tmP3_2 _ hR
    ⟨le_trans hP3c.2.1.1 (by omega), le_trans hP3c.2.1.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 500) (cS := 200) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hF := comp_ts_poly _ tmP3_3 _ hR
    ⟨le_trans hP3c.2.2.1 (by omega), le_trans hP3c.2.2.2 (by omega)⟩
    (c₂ := 100) (s₂ := 50) (cT := 500) (cS := 200) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have h0D := pair_ts_poly (TM2Spec.const ratGeomInEnc natEnc 0) _ _
    ⟨by rw [tm2Spec_const_timeOf]; dsimp only [ratGeomInEnc]; omega,
     by rw [tm2Spec_const_spaceOf, natEnc_length_zero]; dsimp only [ratGeomInEnc]; omega⟩ hD
    (c₁ := 40) (s₁ := 30) (cT := 1500) (cS := 500)
    (by rw [natEnc_length_zero]; dsimp only [ratGeomInEnc]; omega)
    (by rw [natEnc_length_zero]; dsimp only [ratGeomInEnc]; omega) (by norm_num) (by norm_num)
  have hEF := pair_ts_poly _ _ _ hE hF (cT := 2500) (cS := 600)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hInit4 := pair_ts_poly _ _ _ h0D hEF (cT := 9000) (cS := 1500)
    (by simp only [pairBitEnc_length, natEnc_length_zero]; omega)
    (by simp only [pairBitEnc_length, natEnc_length_zero]; omega)
    (by norm_num) (by norm_num)
  exact pair_ts_poly _ _ _ hL hInit4 (cT := 2 * 10 ^ 4) (cS := 2000)
    (by simp only [pairBitEnc_length, natEnc_length_zero]; omega)
    (by simp only [pairBitEnc_length, natEnc_length_zero]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmRatGeomInit

/-- `FinTM2` realization of `ratGeomSum` in `O((K + 1) * (|numMul|+|denDiv|+|dStep|+|pow0|+|d0|+|K|+1)^2)`
time and `O(|numMul|+|denDiv|+|dStep|+|pow0|+|d0|+|K|+1)` space. -/
noncomputable def tmRatGeomSum :
    TM2Spec ratGeomInEnc natEnc
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => ratGeomSum p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) :=
  let m := TM2Spec.comp tmRatGeomInit tmRatGeomLoop
  m.weaken (fun _ => zero_add _) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma add6_le {p q r s t u A B : ℕ} (hq : q ≤ A) (hrest : p + r + s + t + u ≤ B) :
    p + q + r + s + t + u ≤ A + B := by omega

lemma mul2_poly_le {a b c A B C x y : ℕ}
    (h1 : 2 * a ≤ A) (h2 : 2 * b ≤ B) (h3 : 2 * c ≤ C) :
    2 * (a * x + b * y + c) ≤ A * x + B * y + C := by
  have hre : 2 * (a * x + b * y + c) = (2 * a) * x + (2 * b) * y + 2 * c := by ring
  rw [hre]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right x h1) (Nat.mul_le_mul_right y h2)) h3

lemma combine_poly_le {a b c d e A B C x y : ℕ}
    (h1 : a + d ≤ A) (h2 : b ≤ B) (h3 : c + e ≤ C) :
    (a * x + b * y + c) + (d * x + e) ≤ A * x + B * y + C := by
  have hre : (a * x + b * y + c) + (d * x + e) = (a + d) * x + b * y + (c + e) := by ring
  rw [hre]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right x h1) (Nat.mul_le_mul_right y h2)) h3

lemma combine_lin_le {a c d e A C x : ℕ} (h1 : a + d ≤ A) (h2 : c + e ≤ C) :
    (a * x + c) + (d * x + e) ≤ A * x + C := by
  have hre : (a * x + c) + (d * x + e) = (a + d) * x + (c + e) := by ring
  rw [hre]
  exact Nat.add_le_add (Nat.mul_le_mul_right x h1) h2

theorem tmRatGeomSum_cost (p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    tmRatGeomSum.timeOf p ≤
      10 ^ 16 * ((p.2.2.2 + 1) * ((natEnc p.1.1).length + (natEnc p.1.2.1).length +
        (natEnc p.1.2.2).length + (natEnc p.2.1).length + (natEnc p.2.2.1).length +
        (natEnc p.2.2.2).length + 1) ^ 2) + 10 ^ 16 * (p.2.2.2 + 1) + 10 ^ 16 ∧
    tmRatGeomSum.spaceOf p ≤
      5 * 10 ^ 7 * ((natEnc p.1.1).length + (natEnc p.1.2.1).length +
        (natEnc p.1.2.2).length + (natEnc p.2.1).length + (natEnc p.2.2.1).length +
        (natEnc p.2.2.2).length + 1) + 5 * 10 ^ 7 := by
  rcases p with ⟨⟨a, ⟨b, c⟩⟩, ⟨d, ⟨e, f⟩⟩⟩
  dsimp only [tmRatGeomSum, TM2Spec.weaken]
  set W := (natEnc a).length + (natEnc b).length + (natEnc c).length +
    (natEnc d).length + (natEnc e).length + (natEnc f).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  set X := (f + 1) * W ^ 2
  have hWX : W ≤ X := le_trans hWsq (Nat.le_mul_of_pos_left _ (by omega))
  have hOutL : (natEnc (0 + ratGeomSum a b c d e f)).length ≤ 2 * W := by
    rw [zero_add]
    have h1 := natEnc_length_mono (ratGeomSum_le_mul a b c d e f)
    have h2 := natEnc_length_mul_le f d; omega
  have hInitRaw := tmRatGeomInit_cost a b c d e f
  have hInit : tmRatGeomInit.timeOf ((a, (b, c)), (d, (e, f))) ≤ 2 * 10 ^ 4 * X + 2 * 10 ^ 4 ∧
      tmRatGeomInit.spaceOf ((a, (b, c)), (d, (e, f))) ≤ 2000 * W + 2000 :=
    ⟨le_trans hInitRaw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ hWX) le_rfl), hInitRaw.2⟩
  have hLoop := tmRatGeomLoop_init_cost a b c d e f
  have hComp := comp_ts tmRatGeomInit tmRatGeomLoop ((a, (b, c)), (d, (e, f))) hInit hLoop
  simp only [ratGeomInEnc, ratGeomStateEnc, pairBitEnc_length, natEnc_length_zero] at hComp
  constructor
  · have hSmall : 2 * (2 * 10 ^ 4 * X + 2 * 10 ^ 4) +
        4 * (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
          (2 * (natEnc d).length + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        4 * (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
          (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        4 * (natEnc (0 + ratGeomSum a b c d e f)).length + 18 ≤ 10 ^ 5 * X + 10 ^ 5 := by
      clear hInitRaw hInit hLoop hComp; omega
    have hMain : 2 * (4 * 10 ^ 15 * X + 2 * 10 ^ 13 * (f + 1) + 10 ^ 5) ≤
        9 * 10 ^ 15 * X + 5 * 10 ^ 13 * (f + 1) + 10 ^ 6 :=
      mul2_poly_le (by norm_num) (by norm_num) (by norm_num)
    exact le_trans hComp.1 (le_trans (add6_le hMain hSmall)
      (combine_poly_le (by norm_num) (by norm_num) (by norm_num)))
  · have hC2 := hComp.2
    have hSmallS : 2000 * W + 2000 +
        2 * (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
          (2 * (natEnc d).length + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        (2 * (2 * (natEnc a).length + 2 + (2 * (natEnc b).length + 2 + (natEnc c).length)) + 2 +
          (2 * (2 * 0 + 2 + (natEnc d).length) + 2 + (2 * (natEnc e).length + 2 + (natEnc f).length))) +
        2 * (natEnc (0 + ratGeomSum a b c d e f)).length + 1 ≤ 10 ^ 6 * W + 10 ^ 6 := by
      clear hInitRaw hInit hLoop hComp hC2; omega
    exact le_trans hC2 (le_trans (add6_le le_rfl hSmallS)
      (combine_lin_le (by norm_num) (by norm_num)))

attribute [irreducible] tmRatGeomSum

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
