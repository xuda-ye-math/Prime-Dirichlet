import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpMachine

/-!
# `FinTM2` Realization of `sinCosAccStep` and `sinCosTaylorLoop` (`Transcendentals.SinCosTaylorLoop`)

Provides `[irreducible]` `tmSinCosAccStep` (linear time/space) and `[irreducible]`
`tmSinCosTaylorLoop` (`O((rem + 1) * W^2)` time, `O(W)` space whenever `y.natAbs ≤ 2 ^ B'`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: `tmSinCosAccStep` (Linear Time & Space) -/

abbrev ScAccIn := (ℤ × ℤ) × (ℤ × ℕ)

abbrev scAccInEnc : ScAccIn → List Bool :=
  pairBitEnc int2Enc (pairBitEnc intBitEnc natEnc)

lemma sinCosAccStep_len_le (cAcc sAcc term : ℤ) (k : ℕ) :
    (natEnc (sinCosAccStep cAcc sAcc term k).1.natAbs).length ≤
      max (natEnc cAcc.natAbs).length (natEnc term.natAbs).length + 1 ∧
    (natEnc (sinCosAccStep cAcc sAcc term k).2.natAbs).length ≤
      max (natEnc sAcc.natAbs).length (natEnc term.natAbs).length + 1 := by
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hadd := natEnc_length_intAdd_le
  unfold sinCosAccStep; dsimp only
  constructor
  · split_ifs
    · exact hadd _ _
    · exact hsub _ _
    · omega
  · split_ifs
    · exact hadd _ _
    · exact hsub _ _
    · omega

private lemma sinCosAccStep_eq_mod2 (cAcc sAcc term : ℤ) (k : ℕ) :
    ((if decide (k % 2 = 1) = true then cAcc
      else if decide ((k / 2) % 2 = 1) = true then cAcc - term else cAcc + term),
     (if decide (k % 2 = 1) = true then
        if decide ((k / 2) % 2 = 1) = true then sAcc - term else sAcc + term
      else sAcc)) = sinCosAccStep cAcc sAcc term k := by
  unfold sinCosAccStep
  have hmod : k % 4 = k % 2 + 2 * ((k / 2) % 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with h1 | h1 <;>
    simp [hmod, h0, h1]

private noncomputable def tmScAccCos :
    TM2Spec scAccInEnc intBitEnc (fun p : ScAccIn =>
      if decide (p.2.2 % 2 = 1) = true then p.1.1
      else if decide ((p.2.2 / 2) % 2 = 1) = true then p.1.1 - p.2.1 else p.1.1 + p.2.1) :=
  let mF := TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)
  let mS := TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)
  let mC := TM2Spec.comp mF (TM2Spec.fst intBitEnc intBitEnc)
  let mT := TM2Spec.comp mS (TM2Spec.fst intBitEnc natEnc)
  let mK := TM2Spec.comp mS (TM2Spec.snd intBitEnc natEnc)
  let mB0 := TM2Spec.comp mK tmNatMod2
  let mB1 := TM2Spec.comp (TM2Spec.comp mK tmNatShiftR1) tmNatMod2
  let mCT := TM2Spec.pair mC mT
  TM2Spec.cond mB0 mC (TM2Spec.cond mB1 (TM2Spec.comp mCT tmIntSub) (TM2Spec.comp mCT tmIntAdd))

private lemma tmScAccCos_cost (p : ScAccIn) :
    let W := (natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmScAccCos.timeOf p ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 ∧
    tmScAccCos.spaceOf p ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 := by
  rcases p with ⟨⟨cAcc, sAcc⟩, ⟨term, k⟩⟩
  set W := (natEnc cAcc.natAbs).length + (natEnc sAcc.natAbs).length +
    (natEnc term.natAbs).length + (natEnc k).length + 1
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hCA : (natEnc (cAcc + term).natAbs).length ≤ W := le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hCS : (natEnc (cAcc - term).natAbs).length ≤ W := le_trans (hsub _ _) (by omega)
  have hk2 : (natEnc (k / 2)).length ≤ W := le_trans (natEnc_length_div_le k 2) (by omega)
  have hpL : (pairBitEnc int2Enc (pairBitEnc intBitEnc natEnc) ((cAcc, sAcc), (term, k))).length ≤ 10 * W + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hpL' : (scAccInEnc ((cAcc, sAcc), (term, k))).length ≤ 10 * W + 20 := hpL
  have hCiL : (intBitEnc (if decide ((k / 2) % 2 = 1) = true then cAcc - term else cAcc + term)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hCNL : (intBitEnc (if decide (k % 2 = 1) = true then cAcc
      else if decide ((k / 2) % 2 = 1) = true then cAcc - term else cAcc + term)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  dsimp only [tmScAccCos]
  have hF : (TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)).timeOf ((cAcc, sAcc), (term, k)) ≤ 200 * W + 200 ∧
      (TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)).spaceOf ((cAcc, sAcc), (term, k)) ≤ 100 * W + 100 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)).timeOf ((cAcc, sAcc), (term, k)) ≤ 200 * W + 200 ∧
      (TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)).spaceOf ((cAcc, sAcc), (term, k)) ≤ 100 * W + 100 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hC := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hF
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hB0 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ tmNatMod2 _ hK
    ⟨le_trans (tmNatMod2_timeOf_le k) (by omega), le_trans (tmNatMod2_spaceOf_le k) (by omega)⟩
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega)
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hK2 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ tmNatShiftR1 _ hK
    ⟨le_trans (tmNatShiftR1_timeOf_le k) (by omega), le_trans (tmNatShiftR1_spaceOf_le k) (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB1 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 3 * 10 ^ 4) (cS := 5000) _ tmNatMod2 _ hK2
    ⟨le_trans (tmNatMod2_timeOf_le (k / 2)) (by omega), le_trans (tmNatMod2_spaceOf_le (k / 2)) (by omega)⟩
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega)
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hCT := pair_ts_big (cT := 2 * 10 ^ 4) (cS := 4000) _ _ _ hC hT
    (by dsimp only; simp only [intBitEnc_length]; omega)
    (by dsimp only; simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hCAdd := comp_ts_big (c₂ := 2 * 10 ^ 5) (s₂ := 3000) (cT := 5 * 10 ^ 5) (cS := 10 ^ 4) _ tmIntAdd _ hCT
    ⟨le_trans (tmIntAdd_cost (cAcc, term)).1 (by dsimp only; omega),
     le_trans (tmIntAdd_cost (cAcc, term)).2 (by dsimp only; omega)⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hCSub := comp_ts_big (c₂ := 4 * 10 ^ 5) (s₂ := 4000) (cT := 9 * 10 ^ 5) (cS := 10 ^ 4) _ tmIntSub _ hCT
    ⟨le_trans (tmIntSub_cost (cAcc, term)).1 (by dsimp only; omega),
     le_trans (tmIntSub_cost (cAcc, term)).2 (by dsimp only; omega)⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hCIn := cond_ts_big (cOut := 2 * 10 ^ 6) (sOut := 2 * 10 ^ 4) _ _ _ _ hB1 hCSub hCAdd
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  exact cond_ts_big (cOut := 5 * 10 ^ 6) (sOut := 3 * 10 ^ 4) _ _ _ _ hB0 hC hCIn
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmScAccCos

private noncomputable def tmScAccSin :
    TM2Spec scAccInEnc intBitEnc (fun p : ScAccIn =>
      if decide (p.2.2 % 2 = 1) = true then
        if decide ((p.2.2 / 2) % 2 = 1) = true then p.1.2 - p.2.1 else p.1.2 + p.2.1
      else p.1.2) :=
  let mF := TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)
  let mS := TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)
  let mSi := TM2Spec.comp mF (TM2Spec.snd intBitEnc intBitEnc)
  let mT := TM2Spec.comp mS (TM2Spec.fst intBitEnc natEnc)
  let mK := TM2Spec.comp mS (TM2Spec.snd intBitEnc natEnc)
  let mB0 := TM2Spec.comp mK tmNatMod2
  let mB1 := TM2Spec.comp (TM2Spec.comp mK tmNatShiftR1) tmNatMod2
  let mST := TM2Spec.pair mSi mT
  TM2Spec.cond mB0 (TM2Spec.cond mB1 (TM2Spec.comp mST tmIntSub) (TM2Spec.comp mST tmIntAdd)) mSi

private lemma tmScAccSin_cost (p : ScAccIn) :
    let W := (natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmScAccSin.timeOf p ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 ∧
    tmScAccSin.spaceOf p ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 := by
  rcases p with ⟨⟨cAcc, sAcc⟩, ⟨term, k⟩⟩
  set W := (natEnc cAcc.natAbs).length + (natEnc sAcc.natAbs).length +
    (natEnc term.natAbs).length + (natEnc k).length + 1
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hSA : (natEnc (sAcc + term).natAbs).length ≤ W := le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hSS : (natEnc (sAcc - term).natAbs).length ≤ W := le_trans (hsub _ _) (by omega)
  have hk2 : (natEnc (k / 2)).length ≤ W := le_trans (natEnc_length_div_le k 2) (by omega)
  have hpL : (pairBitEnc int2Enc (pairBitEnc intBitEnc natEnc) ((cAcc, sAcc), (term, k))).length ≤ 10 * W + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hpL' : (scAccInEnc ((cAcc, sAcc), (term, k))).length ≤ 10 * W + 20 := hpL
  have hSiL : (intBitEnc (if decide ((k / 2) % 2 = 1) = true then sAcc - term else sAcc + term)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hSNL : (intBitEnc (if decide (k % 2 = 1) = true then
      if decide ((k / 2) % 2 = 1) = true then sAcc - term else sAcc + term else sAcc)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  dsimp only [tmScAccSin]
  have hF : (TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)).timeOf ((cAcc, sAcc), (term, k)) ≤ 200 * W + 200 ∧
      (TM2Spec.fst int2Enc (pairBitEnc intBitEnc natEnc)).spaceOf ((cAcc, sAcc), (term, k)) ≤ 100 * W + 100 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)).timeOf ((cAcc, sAcc), (term, k)) ≤ 200 * W + 200 ∧
      (TM2Spec.snd int2Enc (pairBitEnc intBitEnc natEnc)).spaceOf ((cAcc, sAcc), (term, k)) ≤ 100 * W + 100 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hSi := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hF
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hB0 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ tmNatMod2 _ hK
    ⟨le_trans (tmNatMod2_timeOf_le k) (by omega), le_trans (tmNatMod2_spaceOf_le k) (by omega)⟩
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega)
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hK2 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ tmNatShiftR1 _ hK
    ⟨le_trans (tmNatShiftR1_timeOf_le k) (by omega), le_trans (tmNatShiftR1_spaceOf_le k) (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB1 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 3 * 10 ^ 4) (cS := 5000) _ tmNatMod2 _ hK2
    ⟨le_trans (tmNatMod2_timeOf_le (k / 2)) (by omega), le_trans (tmNatMod2_spaceOf_le (k / 2)) (by omega)⟩
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega)
    (by dsimp only; simp only [boolBitEnc, List.length_singleton]; omega) (by norm_num) (by norm_num)
  have hST := pair_ts_big (cT := 2 * 10 ^ 4) (cS := 4000) _ _ _ hSi hT
    (by dsimp only; simp only [intBitEnc_length]; omega)
    (by dsimp only; simp only [intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hSAdd := comp_ts_big (c₂ := 2 * 10 ^ 5) (s₂ := 3000) (cT := 5 * 10 ^ 5) (cS := 10 ^ 4) _ tmIntAdd _ hST
    ⟨le_trans (tmIntAdd_cost (sAcc, term)).1 (by dsimp only; omega),
     le_trans (tmIntAdd_cost (sAcc, term)).2 (by dsimp only; omega)⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hSSub := comp_ts_big (c₂ := 4 * 10 ^ 5) (s₂ := 4000) (cT := 9 * 10 ^ 5) (cS := 10 ^ 4) _ tmIntSub _ hST
    ⟨le_trans (tmIntSub_cost (sAcc, term)).1 (by dsimp only; omega),
     le_trans (tmIntSub_cost (sAcc, term)).2 (by dsimp only; omega)⟩
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hSIn := cond_ts_big (cOut := 2 * 10 ^ 6) (sOut := 2 * 10 ^ 4) _ _ _ _ hB1 hSSub hSAdd
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  exact cond_ts_big (cOut := 5 * 10 ^ 6) (sOut := 3 * 10 ^ 4) _ _ _ _ hB0 hSIn hSi
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmScAccSin

noncomputable def tmSinCosAccStep :
    TM2Spec scAccInEnc int2Enc (fun p : ScAccIn => sinCosAccStep p.1.1 p.1.2 p.2.1 p.2.2) :=
  let m := TM2Spec.pair tmScAccCos tmScAccSin
  m.weaken (fun p => sinCosAccStep_eq_mod2 p.1.1 p.1.2 p.2.1 p.2.2)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmSinCosAccStep_cost (p : ScAccIn) :
    let W := (natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmSinCosAccStep.timeOf p ≤ 3 * 10 ^ 7 * W + 3 * 10 ^ 7 ∧
    tmSinCosAccStep.spaceOf p ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 := by
  rcases p with ⟨⟨cAcc, sAcc⟩, ⟨term, k⟩⟩
  set W := (natEnc cAcc.natAbs).length + (natEnc sAcc.natAbs).length +
    (natEnc term.natAbs).length + (natEnc k).length + 1
  have hsub : ∀ a b : ℤ, (natEnc (a - b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 := by
    intro a b; rw [sub_eq_add_neg]; simpa only [Int.natAbs_neg] using natEnc_length_intAdd_le a (-b)
  have hCA : (natEnc (cAcc + term).natAbs).length ≤ W := le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hCS : (natEnc (cAcc - term).natAbs).length ≤ W := le_trans (hsub _ _) (by omega)
  have hSA : (natEnc (sAcc + term).natAbs).length ≤ W := le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hSS : (natEnc (sAcc - term).natAbs).length ≤ W := le_trans (hsub _ _) (by omega)
  have hpL : (scAccInEnc ((cAcc, sAcc), (term, k))).length ≤ 10 * W + 20 := by
    simp only [scAccInEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hCNL : (intBitEnc (if decide (k % 2 = 1) = true then cAcc
      else if decide ((k / 2) % 2 = 1) = true then cAcc - term else cAcc + term)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  have hSNL : (intBitEnc (if decide (k % 2 = 1) = true then
      if decide ((k / 2) % 2 = 1) = true then sAcc - term else sAcc + term else sAcc)).length ≤ W + 1 := by
    split_ifs <;> (rw [intBitEnc_length]; omega)
  dsimp only [tmSinCosAccStep, TM2Spec.weaken]
  have hC : tmScAccCos.timeOf ((cAcc, sAcc), (term, k)) ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 ∧
      tmScAccCos.spaceOf ((cAcc, sAcc), (term, k)) ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 :=
    tmScAccCos_cost ((cAcc, sAcc), (term, k))
  have hS : tmScAccSin.timeOf ((cAcc, sAcc), (term, k)) ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 ∧
      tmScAccSin.spaceOf ((cAcc, sAcc), (term, k)) ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 :=
    tmScAccSin_cost ((cAcc, sAcc), (term, k))
  exact pair_ts_big (cT := 3 * 10 ^ 7) (cS := 2 * 10 ^ 5) tmScAccCos tmScAccSin _ hC hS
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmSinCosAccStep

/-! ## Section 2: `tmScTayStep` & `tmSinCosTaylorLoop` -/

abbrev ScTayS := (ℤ × ℕ) × ((ℤ × ℤ) × (ℤ × (ℕ × ℕ)))

abbrev scTayEnc : ScTayS → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc))

def scTayStepFn (s : ScTayS) : ScTayS ⊕ (ℤ × ℤ) :=
  if s.2.2.2.2 = 0 then Sum.inr s.2.1
  else Sum.inl (s.1, (sinCosAccStep s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1,
    (taylorTermStep s.1.1 s.1.2 s.2.2.1 s.2.2.2.1, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))))

noncomputable def tmScP_yB : TM2Spec scTayEnc (pairBitEnc intBitEnc natEnc) (fun s : ScTayS => s.1) :=
  TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc))

private noncomputable def tmScP_snd : TM2Spec scTayEnc (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc)) (fun s : ScTayS => s.2) :=
  TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc))

noncomputable def tmScP_cs : TM2Spec scTayEnc int2Enc (fun s : ScTayS => s.2.1) :=
  TM2Spec.comp tmScP_snd (TM2Spec.fst int2Enc (pairBitEnc intBitEnc nat2Enc))

private noncomputable def tmScP_tkr : TM2Spec scTayEnc (pairBitEnc intBitEnc nat2Enc) (fun s : ScTayS => s.2.2) :=
  TM2Spec.comp tmScP_snd (TM2Spec.snd int2Enc (pairBitEnc intBitEnc nat2Enc))

noncomputable def tmScP_t : TM2Spec scTayEnc intBitEnc (fun s : ScTayS => s.2.2.1) :=
  TM2Spec.comp tmScP_tkr (TM2Spec.fst intBitEnc nat2Enc)

private noncomputable def tmScP_kr : TM2Spec scTayEnc nat2Enc (fun s : ScTayS => s.2.2.2) :=
  TM2Spec.comp tmScP_tkr (TM2Spec.snd intBitEnc nat2Enc)

noncomputable def tmScP_k : TM2Spec scTayEnc natEnc (fun s : ScTayS => s.2.2.2.1) :=
  TM2Spec.comp tmScP_kr (TM2Spec.fst natEnc natEnc)

noncomputable def tmScP_r : TM2Spec scTayEnc natEnc (fun s : ScTayS => s.2.2.2.2) :=
  TM2Spec.comp tmScP_kr (TM2Spec.snd natEnc natEnc)

lemma tmScP_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    (tmScP_yB.timeOf s ≤ 400 * W + 400 ∧ tmScP_yB.spaceOf s ≤ 300 * W + 300) ∧
    (tmScP_cs.timeOf s ≤ 4000 * W + 4000 ∧ tmScP_cs.spaceOf s ≤ 2000 * W + 2000) ∧
    (tmScP_t.timeOf s ≤ 15000 * W + 15000 ∧ tmScP_t.spaceOf s ≤ 4000 * W + 4000) ∧
    (tmScP_k.timeOf s ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 ∧ tmScP_k.spaceOf s ≤ 6000 * W + 6000) ∧
    (tmScP_r.timeOf s ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 ∧ tmScP_r.spaceOf s ≤ 6000 * W + 6000) := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hyB : tmScP_yB.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 400 * W + 400 ∧
      tmScP_yB.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 300 * W + 300 := by
    dsimp only [tmScP_yB]; rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hS : tmScP_snd.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 400 * W + 400 ∧
      tmScP_snd.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 300 * W + 300 := by
    dsimp only [tmScP_snd]; rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hCS : tmScP_cs.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4000 * W + 4000 ∧
      tmScP_cs.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 2000 * W + 2000 :=
    comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 4000) (cS := 2000) tmScP_snd _ _ hS
      ⟨by rw [tm2Spec_fst_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
       by rw [tm2Spec_fst_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hTKR : tmScP_tkr.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4000 * W + 4000 ∧
      tmScP_tkr.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 2000 * W + 2000 :=
    comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 4000) (cS := 2000) tmScP_snd _ _ hS
      ⟨by rw [tm2Spec_snd_timeOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
       by rw [tm2Spec_snd_spaceOf]; simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT : tmScP_t.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 15000 * W + 15000 ∧
      tmScP_t.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4000 * W + 4000 :=
    comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 15000) (cS := 4000) tmScP_tkr _ _ hTKR
      ⟨by rw [tm2Spec_fst_timeOf]; simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
       by rw [tm2Spec_fst_spaceOf]; simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hKR : tmScP_kr.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 15000 * W + 15000 ∧
      tmScP_kr.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4000 * W + 4000 :=
    comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 15000) (cS := 4000) tmScP_tkr _ _ hTKR
      ⟨by rw [tm2Spec_snd_timeOf]; simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega,
       by rw [tm2Spec_snd_spaceOf]; simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK : tmScP_k.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 ∧
      tmScP_k.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 6000 * W + 6000 :=
    comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 4 * 10 ^ 4) (cS := 6000) tmScP_kr _ _ hKR
      ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR : tmScP_r.timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 ∧
      tmScP_r.spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤ 6000 * W + 6000 :=
    comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 4 * 10 ^ 4) (cS := 6000) tmScP_kr _ _ hKR
      ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact ⟨hyB, hCS, hT, hK, hR⟩

attribute [irreducible] tmScP_yB tmScP_snd tmScP_cs tmScP_tkr tmScP_t tmScP_kr tmScP_k tmScP_r

noncomputable def tmScTayAcc :
    TM2Spec scTayEnc int2Enc (fun s : ScTayS => sinCosAccStep s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1) :=
  TM2Spec.comp (TM2Spec.pair tmScP_cs (TM2Spec.pair tmScP_t tmScP_k)) tmSinCosAccStep

lemma tmScTayAcc_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    tmScTayAcc.timeOf s ≤ 10 ^ 8 * W + 10 ^ 8 ∧
    tmScTayAcc.spaceOf s ≤ 5 * 10 ^ 5 * W + 5 * 10 ^ 5 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have haccL := sinCosAccStep_len_le c si t k
  have hp := tmScP_cost ((y, B'), ((c, si), (t, (k, rem)))); dsimp only at hp
  have hTK := pair_ts_big (cT := 15 * 10 ^ 4) (cS := 15 * 10 ^ 3) tmScP_t tmScP_k _ hp.2.2.1 hp.2.2.2.1
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg := pair_ts_big (cT := 4 * 10 ^ 5) (cS := 2 * 10 ^ 4) tmScP_cs _ _ hp.2.1 hTK
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  dsimp only [tmScTayAcc]
  exact comp_ts_big (c₂ := 3 * 10 ^ 7) (s₂ := 2 * 10 ^ 5) (cT := 10 ^ 8) (cS := 5 * 10 ^ 5) _ tmSinCosAccStep _ hArg
    ⟨le_trans (tmSinCosAccStep_cost ((c, si), (t, k))).1 (by dsimp only; omega),
     le_trans (tmSinCosAccStep_cost ((c, si), (t, k))).2 (by dsimp only; omega)⟩
    (by simp only [scTayEnc, scAccInEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, scAccInEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmScTayAcc

noncomputable def tmScTayTerm :
    TM2Spec scTayEnc intBitEnc (fun s : ScTayS => taylorTermStep s.1.1 s.1.2 s.2.2.1 s.2.2.2.1) :=
  TM2Spec.comp (TM2Spec.pair tmScP_yB (TM2Spec.pair tmScP_t tmScP_k)) tmTaylorTermStep

lemma tmScTayTerm_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    tmScTayTerm.timeOf s ≤ 2 * 10 ^ 12 * W ^ 2 + 2 * 10 ^ 12 ∧
    tmScTayTerm.spaceOf s ≤ 10 ^ 6 * W + 10 ^ 6 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hnextL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ 2 * W := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  have hLL := lin_le_2000 hWsq
    (a := (scTayEnc ((y, B'), ((c, si), (t, (k, rem))))).length)
    (b := (taylorStepInEnc ((y, B'), (t, k))).length)
    (c := (intBitEnc (taylorTermStep y B' t k)).length)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega)
  have hp := tmScP_cost ((y, B'), ((c, si), (t, (k, rem)))); dsimp only at hp
  have hTK := pair_ts_big (cT := 15 * 10 ^ 4) (cS := 15 * 10 ^ 3) tmScP_t tmScP_k _ hp.2.2.1 hp.2.2.2.1
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg0 := pair_ts_big (cT := 4 * 10 ^ 5) (cS := 2 * 10 ^ 4) tmScP_yB _ _ hp.1 hTK
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg : (TM2Spec.pair tmScP_yB (TM2Spec.pair tmScP_t tmScP_k)).timeOf ((y, B'), ((c, si), (t, (k, rem)))) ≤
        4 * 10 ^ 5 * W ^ 2 + 4 * 10 ^ 5 ∧
      (TM2Spec.pair tmScP_yB (TM2Spec.pair tmScP_t tmScP_k)).spaceOf ((y, B'), ((c, si), (t, (k, rem)))) ≤
        2 * 10 ^ 4 * W + 2 * 10 ^ 4 :=
    ⟨le_trans hArg0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArg0.2⟩
  have hTS := tmTaylorTermStep_cost ((y, B'), (t, k)); dsimp only at hTS
  have hLle : (natEnc y.natAbs).length + (natEnc B').length + (natEnc t.natAbs).length + (natEnc k).length + 1 ≤ W := by omega
  have hTS2 : tmTaylorTermStep.timeOf ((y, B'), (t, k)) ≤ 5 * 10 ^ 11 * W ^ 2 + 5 * 10 ^ 11 ∧
      tmTaylorTermStep.spaceOf ((y, B'), (t, k)) ≤ 5 * 10 ^ 5 * W + 5 * 10 ^ 5 :=
    ⟨le_trans hTS.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLle 2)) _),
     le_trans hTS.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLle) _)⟩
  dsimp only [tmScTayTerm]
  exact comp_ts_big (c₂ := 5 * 10 ^ 11) (s₂ := 5 * 10 ^ 5) (cT := 2 * 10 ^ 12) (cS := 10 ^ 6)
    _ tmTaylorTermStep _ hArg hTS2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScTayTerm

noncomputable def tmScTayIdx :
    TM2Spec scTayEnc nat2Enc (fun s : ScTayS => (s.2.2.2.1 + 1, s.2.2.2.2 - 1)) :=
  TM2Spec.pair (TM2Spec.comp tmScP_k (tmAddConst 1)) (TM2Spec.comp tmScP_r (tmSubConst 1))

lemma tmScTayIdx_cost (s : ScTayS) :
    let W := (natEnc s.1.1.natAbs).length + (natEnc s.1.2).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1.natAbs).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1
    tmScTayIdx.timeOf s ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 ∧
    tmScTayIdx.spaceOf s ≤ 3 * 10 ^ 4 * W + 3 * 10 ^ 4 := by
  rcases s with ⟨⟨y, B'⟩, ⟨⟨c, si⟩, ⟨t, ⟨k, rem⟩⟩⟩⟩
  set W := (natEnc y.natAbs).length + (natEnc B').length + (natEnc c.natAbs).length +
    (natEnc si.natAbs).length + (natEnc t.natAbs).length + (natEnc k).length + (natEnc rem).length + 1
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hk1L : (natEnc (k + 1)).length ≤ W := le_trans (natEnc_length_succ_le k) (by omega)
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hp := tmScP_cost ((y, B'), ((c, si), (t, (k, rem)))); dsimp only at hp
  have hK1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 9 * 10 ^ 4) (cS := 8000) tmScP_k (tmAddConst 1) _ hp.2.2.2.1
    ⟨le_trans (tmAddConst_cost 1 k).1 (by omega), le_trans (tmAddConst_cost 1 k).2 (by omega)⟩
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 9 * 10 ^ 4) (cS := 8000) tmScP_r (tmSubConst 1) _ hp.2.2.2.2
    ⟨le_trans (tmSubConst_cost 1 rem).1 (by omega), le_trans (tmSubConst_cost 1 rem).2 (by omega)⟩
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  dsimp only [tmScTayIdx]
  exact pair_ts_big (cT := 4 * 10 ^ 5) (cS := 3 * 10 ^ 4)
    (TM2Spec.comp tmScP_k (tmAddConst 1)) (TM2Spec.comp tmScP_r (tmSubConst 1)) ((y, B'), ((c, si), (t, (k, rem))))
    hK1 hR1
    (by dsimp only; simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by dsimp only; simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmScTayIdx

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
