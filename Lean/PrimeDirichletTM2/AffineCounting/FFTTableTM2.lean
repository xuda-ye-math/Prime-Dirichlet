import PrimeDirichletTM2.AffineCounting.ExactPowGood
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftTM2
import PrimeDirichletTM2.SubexpLeastPrime.SubexpHelpers
import PrimeDirichletTM2.BTNEngine.FFTPrimeMachine
import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts

/-!
# Precomputed FFT Prime Table & Universal `mulGadget` Builder (`FFTTableTM2`)

1. `fftTable N` and `tmBuildFFTTable : TM2Spec natEnc fftTableEnc fftTable` (`[irreducible]`):
   precomputes `(p, (ρ, D_inv))` from `findFFTPrimeTuple W` for all `16 ≤ W ≤ N` in `poly(N)`
   time and space under `Model.UnconditionalLinnik5`.
2. `rawMulAny` / `ptmMulAny` (`[irreducible]`): exact mirror of `BTNMath.mulGadget` for ALL
   widths `1 ≤ W ≤ N` (`rawSchoolbookMul` for `W < 16`, `fftMulFn` via `fftTable` for `W ≥ 16`).
3. `rawMulAny_append` & `rawMulAny_fst_le`: append-invariance and polynomial wire-count growth
   lemmas for iterative `PTM2.loop` powering (`ExactPowBuilderTM2`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Precomputed FFT Prime Table (`fftTable` & `tmBuildFFTTable`) -/

abbrev FFTTable := List (ℕ × (ℕ × ℕ))
abbrev fftTripleEnc : ℕ × (ℕ × ℕ) → List Bool := nat3Enc
abbrev fftTableEnc : FFTTable → List Bool := listBitEnc fftTripleEnc

/-- Precomputed FFT prime-triple entry for width `W`: `(0, (0, 0))` for `W < 16`,
and `(p, (ρ, D_inv))` from `findFFTPrimeTuple W` for `16 ≤ W`. -/
noncomputable def fftTableEntry (W : ℕ) : ℕ × (ℕ × ℕ) :=
  if 16 ≤ W then
    let t := findFFTPrimeTuple W
    (t.1.1, (t.1.2, t.2.1))
  else (0, (0, 0))

/-- Table `[fftTableEntry 0, ..., fftTableEntry N]` of length `N + 1`. -/
noncomputable def fftTable (N : ℕ) : FFTTable :=
  (List.range (N + 1)).map fftTableEntry

lemma fftTable_getD {N W : ℕ} (h16 : 16 ≤ W) (hWN : W ≤ N) :
    (fftTable N).getD W (0, (0, 0)) =
      let F := leastFFTPrimeData h16
      (F.p, (F.ρ.val, F.D_inv.val)) := by
  have hlt : W < (fftTable N).length := by simp [fftTable]; omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [fftTable, List.getElem_map, List.getElem_range, fftTableEntry, ite_eq_left h16]
  have hsp := findFFTPrimeTuple_spec h16
  rw [hsp.1, hsp.2.1, hsp.2.2.1]

private abbrev fftTabSt := (ℕ × ℕ) × FFTTable
private abbrev fftTabStEnc : fftTabSt → List Bool := pairBitEnc nat2Enc fftTableEnc

private noncomputable def fftTabFinal (s : fftTabSt) : FFTTable :=
  s.2.reverse ++ ((List.range (s.1.2 + 1 - s.1.1)).map (fun i => fftTableEntry (s.1.1 + i)))

private noncomputable def fftTabStepFn (s : fftTabSt) : fftTabSt ⊕ FFTTable :=
  if s.1.2 < s.1.1 then Sum.inr s.2.reverse
  else Sum.inl ((s.1.1 + 1, s.1.2), fftTableEntry s.1.1 :: s.2)

private noncomputable def ptmDropOmega4 :
    PTM2 BTNEngine.nat4Enc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmDropOmega4

private noncomputable def tmFftTableEntry : TM2Spec natEnc fftTripleEnc fftTableEntry :=
  let mGe16 : PTM2 natEnc boolBitEnc (fun w => decide (16 ≤ w)) :=
    ((PTM2.const natEnc natEnc 16).pair (PTM2.id natEnc)).comp PTM2.natLe
  let mYes := TM2Spec.comp tmFindFFTPrime ptmDropOmega4.spec
  let mNo := TM2Spec.const natEnc fftTripleEnc (0, (0, 0))
  tmReencOut (TM2Spec.cond mGe16.spec mYes mNo) fftTableEntry (fun w => by
    congr 1; unfold fftTableEntry; by_cases h : 16 ≤ w <;> simp [h])
attribute [irreducible] tmFftTableEntry

private lemma tmFftTableEntry_poly (hL : Model.UnconditionalLinnik5) :
    ∃ C d, ∀ W : ℕ,
      tmFftTableEntry.timeOf W ≤ C * (W + 1) ^ d ∧
      tmFftTableEntry.spaceOf W ≤ C * (W + 1) ^ d := by
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cd, dd, hDrp⟩ := ptmDropOmega4.poly
  let mGe16 : PTM2 natEnc boolBitEnc (fun w => decide (16 ≤ w)) :=
    ((PTM2.const natEnc natEnc 16).pair (PTM2.id natEnc)).comp PTM2.natLe
  obtain ⟨Cg, dg, hGe⟩ := mGe16.poly
  let D := max (max dg 1) (max df (df * dd + dd + 1))
  let B0 := 10 * (Cf + 10)
  let K := 200 * (Cg + Cf + Cd + 20) * B0 ^ (dd + 1)
  refine ⟨K, D, fun W => ?_⟩
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos _
  have hWL : (natEnc W).length + 1 ≤ W + 1 := by have := natEnc_length_le_self W; omega
  have hB01 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hB0pow : 1 ≤ B0 ^ (dd + 1) := Nat.one_le_pow _ _ hB01
  have hWpow : ∀ e, e ≤ D → (W + 1) ^ e ≤ (W + 1) ^ D := fun e he => Nat.pow_le_pow_right hW1 he
  have h1D : 1 ≤ (W + 1) ^ D := Nat.one_le_pow _ _ hW1
  have hGe_b : mGe16.spec.timeOf W ≤ Cg * (W + 1) ^ D ∧ mGe16.spec.spaceOf W ≤ Cg * (W + 1) ^ D := by
    have hc := hGe W
    have hp : ((natEnc W).length + 1) ^ dg ≤ (W + 1) ^ D :=
      le_trans (Nat.pow_le_pow_left hWL dg) (hWpow dg (by dsimp only [D]; omega))
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left _ hp), le_trans hc.2 (Nat.mul_le_mul_left _ hp)⟩
  unfold tmFftTableEntry
  change (TM2Spec.cond mGe16.spec (TM2Spec.comp tmFindFFTPrime ptmDropOmega4.spec)
    (TM2Spec.const natEnc fftTripleEnc (0, (0, 0)))).timeOf W ≤ _ ∧
    (TM2Spec.cond mGe16.spec (TM2Spec.comp tmFindFFTPrime ptmDropOmega4.spec)
    (TM2Spec.const natEnc fftTripleEnc (0, (0, 0)))).spaceOf W ≤ _
  have ht := tm2Spec_cond_timeOf mGe16.spec (TM2Spec.comp tmFindFFTPrime ptmDropOmega4.spec)
    (TM2Spec.const natEnc fftTripleEnc (0, (0, 0))) W
  have hs := tm2Spec_cond_spaceOf_le mGe16.spec (TM2Spec.comp tmFindFFTPrime ptmDropOmega4.spec)
    (TM2Spec.const natEnc fftTripleEnc (0, (0, 0))) W
  have hZ0 : (fftTripleEnc (0, (0, 0))).length = 4 := rfl
  have hKeq : K * (W + 1) ^ D = 200 * (Cg * (B0 ^ (dd + 1) * (W + 1) ^ D)) +
      200 * (Cf * (B0 ^ (dd + 1) * (W + 1) ^ D)) +
      200 * (Cd * (B0 ^ (dd + 1) * (W + 1) ^ D)) +
      4000 * (B0 ^ (dd + 1) * (W + 1) ^ D) := by dsimp only [K]; ring
  have hScaleW : (W + 1) ^ D ≤ B0 ^ (dd + 1) * (W + 1) ^ D := Nat.le_mul_of_pos_left _ hB0pow
  have hWL_D : (natEnc W).length ≤ (W + 1) ^ D :=
    le_trans (by omega : (natEnc W).length ≤ W + 1) (by simpa [pow_one] using hWpow 1 (by dsimp only [D]; omega))
  have hCgS : Cg * (W + 1) ^ D ≤ Cg * (B0 ^ (dd + 1) * (W + 1) ^ D) := Nat.mul_le_mul_left _ hScaleW
  by_cases h16 : 16 ≤ W
  · simp only [h16, decide_true, ↓reduceIte] at ht hs
    have hf := hFft W h16
    have hWdf : W ^ df ≤ (W + 1) ^ df := Nat.pow_le_pow_left (Nat.le_succ W) df
    have hFft_t : tmFindFFTPrime.timeOf W ≤ Cf * (W + 1) ^ D :=
      le_trans hf.1 (Nat.mul_le_mul_left _ (le_trans hWdf (hWpow df (by dsimp only [D]; omega))))
    have hFft_s : tmFindFFTPrime.spaceOf W ≤ Cf * (W + 1) ^ df :=
      le_trans hf.2 (Nat.mul_le_mul_left _ hWdf)
    have hMidL : (BTNEngine.nat4Enc (findFFTPrimeTuple W)).length ≤ Cf * (W + 1) ^ df :=
      le_trans (tm2Spec_output_length_le_spaceOf tmFindFFTPrime W) hFft_s
    have hMid1 : (BTNEngine.nat4Enc (findFFTPrimeTuple W)).length + 1 ≤ B0 * (W + 1) ^ df := by
      have : 1 ≤ (W + 1) ^ df := Nat.one_le_pow _ _ hW1
      dsimp only [B0]; nlinarith only [hMidL, this]
    have hMidPow : ((BTNEngine.nat4Enc (findFFTPrimeTuple W)).length + 1) ^ dd ≤
        B0 ^ (dd + 1) * (W + 1) ^ D := by
      calc _ ≤ (B0 * (W + 1) ^ df) ^ dd := Nat.pow_le_pow_left hMid1 dd
        _ = B0 ^ dd * (W + 1) ^ (df * dd) := by rw [mul_pow, ← pow_mul]
        _ ≤ B0 ^ (dd + 1) * (W + 1) ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right hB01 (Nat.le_succ dd))
            (hWpow _ (by dsimp only [D]; omega))
    have hDrp_b : ptmDropOmega4.spec.timeOf (findFFTPrimeTuple W) ≤ Cd * (B0 ^ (dd + 1) * (W + 1) ^ D) ∧
        ptmDropOmega4.spec.spaceOf (findFFTPrimeTuple W) ≤ Cd * (B0 ^ (dd + 1) * (W + 1) ^ D) := by
      have hc := hDrp (findFFTPrimeTuple W)
      exact ⟨le_trans hc.1 (Nat.mul_le_mul_left _ hMidPow), le_trans hc.2 (Nat.mul_le_mul_left _ hMidPow)⟩
    have hOutL : (fftTripleEnc ((findFFTPrimeTuple W).1.1, ((findFFTPrimeTuple W).1.2, (findFFTPrimeTuple W).2.1))).length ≤
        Cd * (B0 ^ (dd + 1) * (W + 1) ^ D) :=
      le_trans (tm2Spec_output_length_le_spaceOf ptmDropOmega4.spec _) hDrp_b.2
    have hComp := ArithSubroutines.comp_ts tmFindFFTPrime ptmDropOmega4.spec W
      ⟨hFft_t, le_trans hFft_s (Nat.mul_le_mul_left _ (hWpow df (by dsimp only [D]; omega)))⟩ hDrp_b
    have hMidD : (BTNEngine.nat4Enc (findFFTPrimeTuple W)).length ≤ Cf * (W + 1) ^ D :=
      le_trans hMidL (Nat.mul_le_mul_left _ (hWpow df (by dsimp only [D]; omega)))
    have hCfS : Cf * (W + 1) ^ D ≤ Cf * (B0 ^ (dd + 1) * (W + 1) ^ D) := Nat.mul_le_mul_left _ hScaleW
    rw [hKeq]; omega
  · simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte,
      tm2Spec_const_timeOf, tm2Spec_const_spaceOf, hZ0] at ht hs
    rw [hKeq]; omega

private noncomputable def ptmFftW : PTM2 fftTabStEnc natEnc (fun s => s.1.1) :=
  (PTM2.fst nat2Enc fftTableEnc).comp (PTM2.fst natEnc natEnc)
attribute [irreducible] ptmFftW

private noncomputable def ptmFftDone : PTM2 fftTabStEnc boolBitEnc (fun s => decide (s.1.2 < s.1.1)) :=
  (((PTM2.fst nat2Enc fftTableEnc).comp (PTM2.snd natEnc natEnc)).pair ptmFftW).comp PTM2.natLt
attribute [irreducible] ptmFftDone

private noncomputable def ptmFftInr :
    PTM2 fftTabStEnc (sumBitEnc fftTabStEnc fftTableEnc) (fun s => Sum.inr s.2.reverse) :=
  ((PTM2.snd nat2Enc fftTableEnc).comp (PTM2.listRev fftTripleEnc (0, (0, 0)))).comp
    (PTM2.inr fftTabStEnc fftTableEnc)
attribute [irreducible] ptmFftInr

private noncomputable def ptmFftPack :
    PTM2 (pairBitEnc fftTabStEnc fftTripleEnc) (sumBitEnc fftTabStEnc fftTableEnc)
      (fun p => Sum.inl ((p.1.1.1 + 1, p.1.1.2), p.2 :: p.1.2)) := by
  let mS := PTM2.fst fftTabStEnc fftTripleEnc
  let mE := PTM2.snd fftTabStEnc fftTripleEnc
  let mW' := ((mS.comp (PTM2.fst nat2Enc fftTableEnc)).comp (PTM2.fst natEnc natEnc)).comp (PTM2.addConst 1)
  let mN' := (mS.comp (PTM2.fst nat2Enc fftTableEnc)).comp (PTM2.snd natEnc natEnc)
  let mAcc' := (mE.pair (mS.comp (PTM2.snd nat2Enc fftTableEnc))).comp (PTM2.listCons fftTripleEnc)
  exact ((mW'.pair mN').pair mAcc').comp (PTM2.inl fftTabStEnc fftTableEnc)
attribute [irreducible] ptmFftPack

private noncomputable def tmFftInl :
    TM2Spec fftTabStEnc (sumBitEnc fftTabStEnc fftTableEnc)
      (fun s => Sum.inl ((s.1.1 + 1, s.1.2), fftTableEntry s.1.1 :: s.2)) :=
  tmReencOut
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id fftTabStEnc) (TM2Spec.comp ptmFftW.spec tmFftTableEntry)) ptmFftPack.spec)
    (fun s => Sum.inl ((s.1.1 + 1, s.1.2), fftTableEntry s.1.1 :: s.2))
    (fun _ => rfl)
attribute [irreducible] tmFftInl

private noncomputable def tmFftTabStep :
    TM2Spec fftTabStEnc (sumBitEnc fftTabStEnc fftTableEnc) fftTabStepFn :=
  tmReencOut (TM2Spec.cond ptmFftDone.spec ptmFftInr.spec tmFftInl) fftTabStepFn (fun s => by
    congr 1; unfold fftTabStepFn; by_cases h : s.1.2 < s.1.1 <;> simp [h])
attribute [irreducible] tmFftTabStep

private lemma tmFftTabStep_cost_raw :
    ∃ Cs ds, ∀ s : fftTabSt,
      let eTerm := if s.1.2 < s.1.1 then 0 else tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1
      tmFftTabStep.timeOf s ≤ Cs * (eTerm + (fftTabStEnc s).length + 1) ^ ds ∧
      tmFftTabStep.spaceOf s ≤ Cs * (eTerm + (fftTabStEnc s).length + 1) ^ ds := by
  obtain ⟨Cw, dw, hW⟩ := ptmFftW.poly
  obtain ⟨Cd, dd, hD⟩ := ptmFftDone.poly
  obtain ⟨Cr, dr, hR⟩ := ptmFftInr.poly
  obtain ⟨Cp, dp, hP⟩ := ptmFftPack.poly
  let D := max (max dw dd) (max dr (max dp 1))
  let K := 1000 * (Cw + Cd + Cr + Cp + 10) * 10 ^ D
  refine ⟨K, D, fun s => ?_⟩
  set eTerm := if s.1.2 < s.1.1 then 0 else tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1
  set U := eTerm + (fftTabStEnc s).length + 1
  have hU1 : 1 ≤ U := Nat.succ_pos _
  have hU_le : ∀ k, k ≤ D → U ^ k ≤ U ^ D := fun k hk => Nat.pow_le_pow_right hU1 hk
  have hU1D : U ≤ U ^ D := by simpa [pow_one] using hU_le 1 (by dsimp only [D]; omega)
  have h1D : 1 ≤ U ^ D := Nat.one_le_pow _ _ hU1
  have hInU : (fftTabStEnc s).length + 1 ≤ U := by dsimp only [U]; omega
  have hInPow : ∀ e, e ≤ D → ((fftTabStEnc s).length + 1) ^ e ≤ U ^ D := fun e he =>
    le_trans (Nat.pow_le_pow_left hInU e) (hU_le e he)
  have hW_b : ptmFftW.spec.timeOf s ≤ Cw * U ^ D ∧ ptmFftW.spec.spaceOf s ≤ Cw * U ^ D :=
    ⟨le_trans (hW s).1 (Nat.mul_le_mul_left _ (hInPow dw (by dsimp only [D]; omega))),
     le_trans (hW s).2 (Nat.mul_le_mul_left _ (hInPow dw (by dsimp only [D]; omega)))⟩
  have hD_b : ptmFftDone.spec.timeOf s ≤ Cd * U ^ D ∧ ptmFftDone.spec.spaceOf s ≤ Cd * U ^ D :=
    ⟨le_trans (hD s).1 (Nat.mul_le_mul_left _ (hInPow dd (by dsimp only [D]; omega))),
     le_trans (hD s).2 (Nat.mul_le_mul_left _ (hInPow dd (by dsimp only [D]; omega)))⟩
  have hR_b : ptmFftInr.spec.timeOf s ≤ Cr * U ^ D ∧ ptmFftInr.spec.spaceOf s ≤ Cr * U ^ D :=
    ⟨le_trans (hR s).1 (Nat.mul_le_mul_left _ (hInPow dr (by dsimp only [D]; omega))),
     le_trans (hR s).2 (Nat.mul_le_mul_left _ (hInPow dr (by dsimp only [D]; omega)))⟩
  have hInrOut : (sumBitEnc fftTabStEnc fftTableEnc (Sum.inr s.2.reverse)).length ≤ Cr * U ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmFftInr.spec s) hR_b.2
  have h10 : 1 ≤ 10 ^ D := Nat.one_le_pow _ _ (by decide)
  have hUD10 : U ^ D ≤ 10 ^ D * U ^ D := Nat.le_mul_of_pos_left _ h10
  have hKeq : K * U ^ D = 1000 * (Cw * (10 ^ D * U ^ D)) + 1000 * (Cd * (10 ^ D * U ^ D)) +
      1000 * (Cr * (10 ^ D * U ^ D)) + 1000 * (Cp * (10 ^ D * U ^ D)) + 10000 * (10 ^ D * U ^ D) := by
    dsimp only [K]; ring
  have hCw10 : Cw * U ^ D ≤ Cw * (10 ^ D * U ^ D) := Nat.mul_le_mul_left _ hUD10
  have hCd10 : Cd * U ^ D ≤ Cd * (10 ^ D * U ^ D) := Nat.mul_le_mul_left _ hUD10
  have hCr10 : Cr * U ^ D ≤ Cr * (10 ^ D * U ^ D) := Nat.mul_le_mul_left _ hUD10
  unfold tmFftTabStep
  change (TM2Spec.cond ptmFftDone.spec ptmFftInr.spec tmFftInl).timeOf s ≤ _ ∧
    (TM2Spec.cond ptmFftDone.spec ptmFftInr.spec tmFftInl).spaceOf s ≤ _
  have ht := tm2Spec_cond_timeOf ptmFftDone.spec ptmFftInr.spec tmFftInl s
  have hs := tm2Spec_cond_spaceOf_le ptmFftDone.spec ptmFftInr.spec tmFftInl s
  by_cases hlt : s.1.2 < s.1.1
  · simp only [hlt, decide_true, ↓reduceIte] at ht hs
    rw [hKeq]; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at ht hs
    have heTerm : eTerm = tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1 := by
      simp [eTerm, hlt]
    have hEntryOut : (fftTripleEnc (fftTableEntry s.1.1)).length ≤ tmFftTableEntry.spaceOf s.1.1 :=
      tm2Spec_output_length_le_spaceOf tmFftTableEntry s.1.1
    have hPackIn : (pairBitEnc fftTabStEnc fftTripleEnc (s, fftTableEntry s.1.1)).length + 1 ≤ 4 * U := by
      rw [pairBitEnc_length]; dsimp only [U]; rw [heTerm]; omega
    have hPackPow : ((pairBitEnc fftTabStEnc fftTripleEnc (s, fftTableEntry s.1.1)).length + 1) ^ dp ≤ 10 ^ D * U ^ D := by
      calc _ ≤ (4 * U) ^ dp := Nat.pow_le_pow_left hPackIn dp
        _ ≤ (10 * U) ^ dp := Nat.pow_le_pow_left (by omega) dp
        _ ≤ (10 * U) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
        _ = 10 ^ D * U ^ D := mul_pow 10 U D
    have hP_b : ptmFftPack.spec.timeOf (s, fftTableEntry s.1.1) ≤ Cp * (10 ^ D * U ^ D) ∧
        ptmFftPack.spec.spaceOf (s, fftTableEntry s.1.1) ≤ Cp * (10 ^ D * U ^ D) :=
      ⟨le_trans (hP _).1 (Nat.mul_le_mul_left _ hPackPow), le_trans (hP _).2 (Nat.mul_le_mul_left _ hPackPow)⟩
    have hWlen : (natEnc s.1.1).length ≤ U := by
      have : (natEnc s.1.1).length ≤ (fftTabStEnc s).length := by
        simp only [fftTabStEnc, nat2Enc, pairBitEnc_length]; omega
      omega
    have hET : tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1 ≤ U := by
      dsimp only [U]; rw [heTerm]; omega
    have hStU : (fftTabStEnc s).length ≤ U ^ D := by omega
    have hEntry_c := ArithSubroutines.comp_ts ptmFftW.spec tmFftTableEntry s
      (t₁ := Cw * U ^ D) (s₁ := Cw * U ^ D) (t₂ := U ^ D) (s₂ := U ^ D) hW_b
      ⟨le_trans (by omega) hU1D, le_trans (by omega) hU1D⟩
    have hPair_c := ArithSubroutines.pair_ts (TM2Spec.id fftTabStEnc) (TM2Spec.comp ptmFftW.spec tmFftTableEntry) s
      (t₁ := 4 * U ^ D + 10) (s₁ := 4 * U ^ D + 10)
      (t₂ := 4 * (Cw * U ^ D) + 4 * U ^ D + 20 * U ^ D + 20)
      (s₂ := Cw * U ^ D + U ^ D + 10 * U ^ D + 10)
      ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega⟩
      ⟨hEntry_c.1.trans (by omega), hEntry_c.2.trans (by omega)⟩
    have hInl_c := ArithSubroutines.comp_ts (TM2Spec.pair (TM2Spec.id fftTabStEnc) (TM2Spec.comp ptmFftW.spec tmFftTableEntry))
      ptmFftPack.spec s
      (t₁ := 20 * (Cw * U ^ D) + 140 * U ^ D + 140) (s₁ := 4 * (Cw * U ^ D) + 40 * U ^ D + 40)
      (t₂ := Cp * (10 ^ D * U ^ D)) (s₂ := Cp * (10 ^ D * U ^ D))
      ⟨hPair_c.1.trans (by omega), hPair_c.2.trans (by omega)⟩ hP_b
    have hInlOut : (sumBitEnc fftTabStEnc fftTableEnc (Sum.inl ((s.1.1 + 1, s.1.2), fftTableEntry s.1.1 :: s.2))).length ≤
        Cp * (10 ^ D * U ^ D) :=
      le_trans (tm2Spec_output_length_le_spaceOf ptmFftPack.spec (s, fftTableEntry s.1.1)) hP_b.2
    dsimp only at hInl_c
    have hInl_t : tmFftInl.timeOf s ≤ 40 * (Cw * (10 ^ D * U ^ D)) + 10 * (Cp * (10 ^ D * U ^ D)) + 700 * (10 ^ D * U ^ D) := by
      unfold tmFftInl; rw [tmReencOut_timeOf]; exact hInl_c.1.trans (by omega)
    have hInl_s : tmFftInl.spaceOf s ≤ 10 * (Cw * (10 ^ D * U ^ D)) + 10 * (Cp * (10 ^ D * U ^ D)) + 200 * (10 ^ D * U ^ D) := by
      unfold tmFftInl; rw [tmReencOut_spaceOf]; exact hInl_c.2.trans (by omega)
    rw [hKeq]
    exact ⟨le_trans (le_of_eq ht) (by omega), le_trans hs (by omega)⟩

private noncomputable def fftTabCs : ℕ := Classical.choose tmFftTabStep_cost_raw
private noncomputable def fftTabDs : ℕ := Classical.choose (Classical.choose_spec tmFftTabStep_cost_raw)
private lemma tmFftTabStep_cost (s : fftTabSt) :
    let eTerm := if s.1.2 < s.1.1 then 0 else tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1
    tmFftTabStep.timeOf s ≤ fftTabCs * (eTerm + (fftTabStEnc s).length + 1) ^ fftTabDs ∧
    tmFftTabStep.spaceOf s ≤ fftTabCs * (eTerm + (fftTabStEnc s).length + 1) ^ fftTabDs :=
  Classical.choose_spec (Classical.choose_spec tmFftTabStep_cost_raw) s

private noncomputable def fftTabBoundU (s0 : fftTabSt) : ℕ :=
  let N := s0.1.2
  let maxE := (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w)
  let maxS := 4 * (fftTabStEnc s0).length + (N + 2) * (2 * maxE + 10) + 10 * (N + 2) + 20
  maxE + maxS + 1

private noncomputable def tmFftTabLoop : TM2Spec fftTabStEnc fftTableEnc fftTabFinal :=
  tmLoopBounded fftTabFinal tmFftTabStep
    (fun s0 => (s0.1.2 + 1 - s0.1.1 + 1) * (4 * (fftTabCs * (fftTabBoundU s0) ^ fftTabDs) + 20 * fftTabBoundU s0 + 40))
    (fun s0 => fftTabCs * (fftTabBoundU s0) ^ fftTabDs + 8 * fftTabBoundU s0 + 40)
    (fun s0 => by
      set N := s0.1.2
      set maxE := (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w)
      set U0 := fftTabBoundU s0
      refine loopTrace_of_measure_le
        (fun s : fftTabSt =>
          s.1.2 = N ∧ fftTabFinal s = fftTabFinal s0 ∧ s0.1.1 ≤ s.1.1 ∧
          s.1.1 ≤ max s0.1.1 (N + 1) ∧
          (fftTableEnc s.2).length ≤ (fftTableEnc s0.2).length + (s.1.1 - s0.1.1) * (2 * maxE + 2))
        (fun s => N + 1 - s.1.1) fftTabFinal (N + 1 - s0.1.1 + 1)
        (4 * (fftTabCs * U0 ^ fftTabDs) + 20 * U0 + 40)
        (fftTabCs * U0 ^ fftTabDs + 8 * U0 + 40)
        (fun s ⟨hN, hfin, hw_ge, hw_le, hacc⟩ => by
          have hStLen' : (fftTabStEnc s).length ≤ 4 * (fftTabStEnc s0).length + (N + 2) * (2 * maxE + 10) + 10 * (N + 2) + 20 := by
            have h0 : 4 * (natEnc s0.1.1).length + 2 * (natEnc N).length + (fftTableEnc s0.2).length ≤ (fftTabStEnc s0).length := by
              have hN0 : s0.1.2 = N := rfl
              simp only [fftTabStEnc, nat2Enc, pairBitEnc_length, hN0]; omega
            have hwL : (natEnc s.1.1).length ≤ (natEnc s0.1.1).length + (N + 2) := by
              have h1 : s.1.1 ≤ s0.1.1 + (N + 1) := by omega
              have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le s0.1.1 (N + 1))
              have h3 := natEnc_length_le_self (N + 1); omega
            have hdiff : s.1.1 - s0.1.1 ≤ N + 1 := by omega
            have hmul : (s.1.1 - s0.1.1) * (2 * maxE + 2) ≤ (N + 2) * (2 * maxE + 10) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hlenS : (fftTabStEnc s).length =
                4 * (natEnc s.1.1).length + 2 * (natEnc N).length + (fftTableEnc s.2).length + 6 := by
              simp only [fftTabStEnc, nat2Enc, pairBitEnc_length, hN]; omega
            omega
          have hStLen : (fftTabStEnc s).length ≤ U0 := by
            dsimp only [U0, fftTabBoundU, N, maxE] at hStLen' ⊢; omega
          have hStepCost : tmFftTabStep.timeOf s ≤ fftTabCs * U0 ^ fftTabDs ∧
              tmFftTabStep.spaceOf s ≤ fftTabCs * U0 ^ fftTabDs := by
            have hc := tmFftTabStep_cost s
            dsimp only at hc
            have heLe : (if s.1.2 < s.1.1 then 0 else tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1) ≤ maxE := by
              by_cases hlt : s.1.2 < s.1.1
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]
                exact Finset.le_sup (f := fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w)
                  (Finset.mem_range.mpr (by omega))
            have hUle : (if s.1.2 < s.1.1 then 0 else tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1) +
                (fftTabStEnc s).length + 1 ≤ U0 := by
              dsimp only [U0, fftTabBoundU, maxE, N] at hStLen' heLe ⊢; omega
            have hpow := Nat.pow_le_pow_left hUle fftTabDs
            exact ⟨le_trans hc.1 (Nat.mul_le_mul_left _ hpow), le_trans hc.2 (Nat.mul_le_mul_left _ hpow)⟩
          have hOutLen : (match fftTabStepFn s with
              | .inl x' => (fftTabStEnc x').length
              | .inr b => (fftTableEnc b).length) ≤ 2 * U0 := by
            dsimp only [fftTabStepFn]
            by_cases hlt : s.1.2 < s.1.1
            · simp only [hlt, ↓reduceIte, fftTableEnc, listBitEnc_reverse_len]
              have hle : (listBitEnc fftTripleEnc s.2).length ≤ (fftTabStEnc s).length := by
                simp only [fftTabStEnc, fftTableEnc, pairBitEnc_length]; omega
              omega
            · simp only [hlt, ↓reduceIte]
              have hmem : s.1.1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
              have hsup : tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1 ≤ maxE :=
                Finset.le_sup (f := fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) hmem
              have heL : (fftTripleEnc (fftTableEntry s.1.1)).length ≤ maxE :=
                le_trans (tm2Spec_output_length_le_spaceOf tmFftTableEntry s.1.1) (by omega)
              have hw1 : (natEnc (s.1.1 + 1)).length ≤ (natEnc s.1.1).length + 1 :=
                BTNEngine.natEnc_length_succ_le s.1.1
              have hcons : (listBitEnc fftTripleEnc (fftTableEntry s.1.1 :: s.2)).length =
                  2 * (fftTripleEnc (fftTableEntry s.1.1)).length + 2 + (listBitEnc fftTripleEnc s.2).length :=
                listBitEnc_cons_len fftTripleEnc _ _
              have hmaxU : 2 * maxE + 10 ≤ U0 := by
                have hmul : 2 * maxE + 10 ≤ (N + 2) * (2 * maxE + 10) := Nat.le_mul_of_pos_left _ (by omega)
                dsimp only [U0, fftTabBoundU, maxE, N] at hmul ⊢; omega
              have hStLenU : 4 * (natEnc s.1.1).length + 2 * (natEnc s.1.2).length + (listBitEnc fftTripleEnc s.2).length + 6 ≤ U0 := by
                have hlen : (fftTabStEnc s).length = 4 * (natEnc s.1.1).length + 2 * (natEnc s.1.2).length + (listBitEnc fftTripleEnc s.2).length + 6 := by
                  simp only [fftTabStEnc, nat2Enc, fftTableEnc, pairBitEnc_length]; omega
                omega
              rw [fftTabStEnc, pairBitEnc_length, nat2Enc, pairBitEnc_length, fftTableEnc, hcons]; dsimp only
              omega
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hStepCost.1
            rcases hfn : fftTabStepFn s with x' | b <;> rw [hfn] at hOutLen <;> dsimp only at hOutLen ⊢ <;> omega
          · have h2 := hStepCost.2
            rcases hfn : fftTabStepFn s with x' | b <;> rw [hfn] at hOutLen <;> dsimp only at hOutLen ⊢ <;> omega
          dsimp only [fftTabStepFn]
          by_cases hlt : s.1.2 < s.1.1
          · simp only [hlt, ↓reduceIte]
            have hsub : s.1.2 + 1 - s.1.1 = 0 := by omega
            have hf : fftTabFinal s = s.2.reverse := by simp [fftTabFinal, hsub]
            exact hf.symm
          · simp only [hlt, ↓reduceIte]
            have hmem : s.1.1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
            have hsup : tmFftTableEntry.timeOf s.1.1 + tmFftTableEntry.spaceOf s.1.1 ≤ maxE :=
              Finset.le_sup (f := fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) hmem
            have heL : (fftTripleEnc (fftTableEntry s.1.1)).length ≤ maxE :=
              le_trans (tm2Spec_output_length_le_spaceOf tmFftTableEntry s.1.1) (by omega)
            have hfin' : fftTabFinal ((s.1.1 + 1, s.1.2), fftTableEntry s.1.1 :: s.2) = fftTabFinal s := by
              unfold fftTabFinal; dsimp only
              have hsub : s.1.2 + 1 - s.1.1 = (s.1.2 + 1 - (s.1.1 + 1)) + 1 := by omega
              rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero,
                List.reverse_cons, List.append_assoc, List.singleton_append]
              congr 2; apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; congr 1; omega
            refine ⟨⟨hN, hfin'.trans hfin, by omega, by omega, ?_⟩, hfin', by omega⟩
            have hcons : (fftTableEnc (fftTableEntry s.1.1 :: s.2)).length =
                2 * (fftTripleEnc (fftTableEntry s.1.1)).length + 2 + (fftTableEnc s.2).length :=
              listBitEnc_cons_len fftTripleEnc _ _
            rw [hcons]
            have hsub : s.1.1 + 1 - s0.1.1 = (s.1.1 - s0.1.1) + 1 := by omega
            rw [hsub, Nat.add_mul, one_mul]
            omega)
        s0 ⟨rfl, rfl, le_rfl, le_max_left _ _, by simp⟩ le_rfl)
attribute [irreducible] tmFftTabLoop

/-- Constructive `FinTM2` precomputing `fftTable N = [fftTableEntry 0, ..., fftTableEntry N]`. -/
noncomputable def tmBuildFFTTable : TM2Spec natEnc fftTableEnc fftTable :=
  let mInit : PTM2 natEnc fftTabStEnc (fun N => ((0, N), [])) :=
    ((PTM2.const natEnc natEnc 0).pair (PTM2.id natEnc)).pair (PTM2.listNil natEnc fftTripleEnc)
  tmReencOut (TM2Spec.comp mInit.spec tmFftTabLoop) fftTable (fun N => by
    congr 1; unfold fftTabFinal fftTable; simp)
attribute [irreducible] tmBuildFFTTable

theorem tmBuildFFTTable_poly (hL : Model.UnconditionalLinnik5) :
    ∃ C d, ∀ N : ℕ,
      tmBuildFFTTable.timeOf N ≤ C * (N + 1) ^ d ∧
      tmBuildFFTTable.spaceOf N ≤ C * (N + 1) ^ d := by
  obtain ⟨Ce, de, hEnt⟩ := tmFftTableEntry_poly hL
  let mInit : PTM2 natEnc fftTabStEnc (fun N => ((0, N), [])) :=
    ((PTM2.const natEnc natEnc 0).pair (PTM2.id natEnc)).pair (PTM2.listNil natEnc fftTripleEnc)
  obtain ⟨Ci, di, hInit⟩ := mInit.poly
  let B0 := 40 * (Ce + 10)
  let D0 := de + 2
  let D := max (max di 2) (max (D0 * fftTabDs + 2) (D0 + 2))
  let K := 400 * (Ci + fftTabCs + 10) * B0 ^ (fftTabDs + 2)
  refine ⟨K, D, fun N => ?_⟩
  set s0 : fftTabSt := ((0, N), [])
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos _
  have hB01 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hB0p : 1 ≤ B0 ^ (fftTabDs + 2) := Nat.one_le_pow _ _ hB01
  have hNpow : ∀ k, k ≤ D → (N + 1) ^ k ≤ (N + 1) ^ D := fun k hk => Nat.pow_le_pow_right hN1 hk
  have h1D : 1 ≤ (N + 1) ^ D := Nat.one_le_pow _ _ hN1
  have hNL : (natEnc N).length + 1 ≤ N + 1 := by have := natEnc_length_le_self N; omega
  have hSt0 : (fftTabStEnc s0).length ≤ 2 * N + 10 := by
    simp only [s0, fftTabStEnc, nat2Enc, fftTableEnc, pairBitEnc_length, listBitEnc_nil_len]
    have h0 : (natEnc 0).length = 0 := rfl
    omega
  have hMaxE : (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) ≤
      2 * Ce * (N + 1) ^ de := by
    apply Finset.sup_le; intro w hw
    rw [Finset.mem_range] at hw
    have hc := hEnt w
    have hwp : (w + 1) ^ de ≤ (N + 1) ^ de := Nat.pow_le_pow_left (by omega) de
    have h1 := le_trans hc.1 (Nat.mul_le_mul_left Ce hwp)
    have h2 := le_trans hc.2 (Nat.mul_le_mul_left Ce hwp)
    have h2eq : Ce * (N + 1) ^ de + Ce * (N + 1) ^ de = 2 * Ce * (N + 1) ^ de := by ring
    omega
  have hU0 : fftTabBoundU s0 ≤ B0 * (N + 1) ^ D0 := by
    unfold fftTabBoundU; dsimp only [s0]
    have hde1 : (N + 1) ^ de ≤ (N + 1) ^ D0 := Nat.pow_le_pow_right hN1 (by dsimp only [D0]; omega)
    have hde_mul : (N + 2) * (2 * (2 * Ce * (N + 1) ^ de) + 10) ≤ 8 * Ce * (N + 1) ^ D0 + 20 * (N + 1) ^ D0 := by
      have hN2 : N + 2 ≤ 2 * (N + 1) := by omega
      have hpow1 : (N + 1) * (N + 1) ^ de ≤ (N + 1) ^ D0 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hN1 (by dsimp only [D0]; omega)
      have h1d0 : N + 1 ≤ (N + 1) ^ D0 := by
        have h0 := Nat.pow_le_pow_right hN1 (show 1 ≤ D0 by dsimp only [D0]; omega)
        simpa [pow_one] using h0
      have h4eq : 2 * (2 * Ce * (N + 1) ^ de) + 10 = 4 * Ce * (N + 1) ^ de + 10 := by ring
      have h1 := Nat.mul_le_mul hN2 (le_of_eq h4eq)
      have hr : 2 * (N + 1) * (4 * Ce * (N + 1) ^ de + 10) = 8 * Ce * ((N + 1) * (N + 1) ^ de) + 20 * (N + 1) := by ring
      rw [hr] at h1
      have h2 := Nat.mul_le_mul_left (8 * Ce) hpow1
      nlinarith only [h1, h2, h1d0]
    have hmax_mul : (N + 2) * (2 * (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) + 10) ≤
        8 * Ce * (N + 1) ^ D0 + 20 * (N + 1) ^ D0 :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hde_mul
    have h1d0 : N + 1 ≤ (N + 1) ^ D0 := by
      have h0 := Nat.pow_le_pow_right hN1 (show 1 ≤ D0 by dsimp only [D0]; omega)
      simpa [pow_one] using h0
    have h1_0 : 1 ≤ (N + 1) ^ D0 := Nat.one_le_pow _ _ hN1
    have hB0eq : B0 * (N + 1) ^ D0 = 40 * (Ce * (N + 1) ^ D0) + 400 * (N + 1) ^ D0 := by dsimp only [B0]; ring
    have h8eq : 8 * Ce * (N + 1) ^ D0 = 8 * (Ce * (N + 1) ^ D0) := by ring
    have hCe_le : 2 * Ce * (N + 1) ^ de ≤ 2 * (Ce * (N + 1) ^ D0) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Ce hde1)
    have hSt0' : (fftTabStEnc ((0, N), [])).length ≤ 2 * N + 10 := hSt0
    omega
  set M := B0 ^ (fftTabDs + 2) * (N + 1) ^ D
  have hN2_B0 : N + 2 ≤ B0 * (N + 1) := by
    have hB0ge : 2 ≤ B0 := by dsimp only [B0]; omega
    nlinarith only [hB0ge]
  have hU0_pow : (fftTabBoundU s0) ^ fftTabDs * (N + 2) ≤ M := by
    have h1 : (fftTabBoundU s0) ^ fftTabDs ≤ B0 ^ fftTabDs * (N + 1) ^ (D0 * fftTabDs) := by
      calc _ ≤ (B0 * (N + 1) ^ D0) ^ fftTabDs := Nat.pow_le_pow_left hU0 _
        _ = B0 ^ fftTabDs * (N + 1) ^ (D0 * fftTabDs) := by rw [mul_pow, ← pow_mul]
    calc _ ≤ (B0 ^ fftTabDs * (N + 1) ^ (D0 * fftTabDs)) * (B0 * (N + 1)) := Nat.mul_le_mul h1 hN2_B0
      _ = B0 ^ (fftTabDs + 1) * (N + 1) ^ (D0 * fftTabDs + 1) := by rw [pow_succ, pow_succ]; ring
      _ ≤ M := Nat.mul_le_mul (Nat.pow_le_pow_right hB01 (Nat.le_succ _)) (hNpow _ (by dsimp only [D]; omega))
  have hU0_N2 : fftTabBoundU s0 * (N + 2) ≤ M := by
    calc fftTabBoundU s0 * (N + 2) ≤ (B0 * (N + 1) ^ D0) * (B0 * (N + 1)) := Nat.mul_le_mul hU0 hN2_B0
      _ = B0 ^ 2 * (N + 1) ^ (D0 + 1) := by rw [pow_succ, sq]; ring
      _ ≤ M := Nat.mul_le_mul (Nat.pow_le_pow_right hB01 (by omega)) (hNpow _ (by dsimp only [D]; omega))
  have hU0_only : (fftTabBoundU s0) ^ fftTabDs ≤ M := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < N + 2)) hU0_pow
  have hU0_lin : fftTabBoundU s0 ≤ M := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < N + 2)) hU0_N2
  have hN2_M : N + 2 ≤ M := by
    have h2 : B0 ≤ B0 ^ (fftTabDs + 2) := by
      have h0 := Nat.pow_le_pow_right hB01 (show 1 ≤ fftTabDs + 2 by omega)
      simpa [pow_one] using h0
    have h3 : N + 1 ≤ (N + 1) ^ D := by
      have h0 := hNpow 1 (by dsimp only [D]; omega)
      simpa [pow_one] using h0
    exact le_trans hN2_B0 (Nat.mul_le_mul h2 h3)
  have h1M : 1 ≤ M := le_trans (by omega : 1 ≤ N + 2) hN2_M
  have hSt0_M : (fftTabStEnc s0).length ≤ 10 * M := by omega
  have hFinLen : (fftTableEnc (fftTabFinal s0)).length ≤ fftTabBoundU s0 := by
    have hfinEq : fftTabFinal s0 = (List.range (N + 1)).map fftTableEntry := by
      unfold fftTabFinal; simp [s0]
    rw [hfinEq]
    have hmap : ∀ (L : List ℕ), (∀ w ∈ L, w < N + 1) →
        (fftTableEnc (L.map fftTableEntry)).length ≤
          L.length * (2 * (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) + 2) + 1 := by
      intro L hL
      induction L with
      | nil => simp [fftTableEnc, listBitEnc_nil_len]
      | cons w ws ih =>
        rw [List.map_cons, fftTableEnc, listBitEnc_cons_len]
        have hw := hL w (by simp)
        have hsup := Finset.le_sup (f := fun k => tmFftTableEntry.timeOf k + tmFftTableEntry.spaceOf k)
          (Finset.mem_range.mpr hw)
        have heL : (fftTripleEnc (fftTableEntry w)).length ≤
            (Finset.range (N + 1)).sup (fun k => tmFftTableEntry.timeOf k + tmFftTableEntry.spaceOf k) :=
          le_trans (tm2Spec_output_length_le_spaceOf tmFftTableEntry w) (by omega)
        have hih := ih (fun u hu => hL u (by simp [hu]))
        change 2 * (fftTripleEnc (fftTableEntry w)).length + 2 + (fftTableEnc (ws.map fftTableEntry)).length ≤ _
        simp only [List.length_cons, Nat.add_mul, one_mul] at hih ⊢
        omega
    have h1 := hmap (List.range (N + 1)) (fun w hw => List.mem_range.mp hw)
    rw [List.length_range] at h1
    have hmul : (N + 1) * (2 * (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) + 2) ≤
        (N + 2) * (2 * (Finset.range (N + 1)).sup (fun w => tmFftTableEntry.timeOf w + tmFftTableEntry.spaceOf w) + 10) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold fftTabBoundU; dsimp only [s0]; omega
  have hInit_b : mInit.spec.timeOf N ≤ Ci * M ∧ mInit.spec.spaceOf N ≤ Ci * M := by
    have hc := hInit N
    have hp : ((natEnc N).length + 1) ^ di ≤ M :=
      le_trans (Nat.pow_le_pow_left hNL di) (le_trans (hNpow di (by dsimp only [D]; omega)) (Nat.le_mul_of_pos_left _ hB0p))
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left _ hp), le_trans hc.2 (Nat.mul_le_mul_left _ hp)⟩
  have hLoop_t : tmFftTabLoop.timeOf s0 ≤ 4 * (fftTabCs * M) + 120 * M := by
    unfold tmFftTabLoop; rw [tmLoopBounded_timeOf]
    dsimp only [s0]
    have hsub : N + 1 - 0 + 1 = N + 2 := by omega
    rw [hsub]
    have h1 : (N + 2) * (4 * (fftTabCs * (fftTabBoundU ((0, N), [])) ^ fftTabDs) + 20 * fftTabBoundU ((0, N), []) + 40) =
        4 * (fftTabCs * ((fftTabBoundU s0) ^ fftTabDs * (N + 2))) +
        20 * (fftTabBoundU s0 * (N + 2)) + 40 * (N + 2) := by ring
    rw [h1]
    have ha := Nat.mul_le_mul_left fftTabCs hU0_pow
    have hSt0' : (fftTabStEnc ((0, N), [])).length ≤ 10 * M := hSt0_M
    have hFin' : (fftTableEnc (fftTabFinal ((0, N), []))).length ≤ M := le_trans hFinLen hU0_lin
    omega
  have hLoop_s : tmFftTabLoop.spaceOf s0 ≤ fftTabCs * M + 80 * M := by
    unfold tmFftTabLoop; rw [tmLoopBounded_spaceOf]
    have ha := Nat.mul_le_mul_left fftTabCs hU0_only
    have hFin' : (fftTableEnc (fftTabFinal s0)).length ≤ M := le_trans hFinLen hU0_lin
    omega
  have hOutL : (fftTableEnc (fftTabFinal s0)).length ≤ M := le_trans hFinLen hU0_lin
  have hComp := ArithSubroutines.comp_ts mInit.spec tmFftTabLoop N hInit_b ⟨hLoop_t, hLoop_s⟩
  have hKeq : K * (N + 1) ^ D = 400 * (Ci * M) + 400 * (fftTabCs * M) + 4000 * M := by dsimp only [K, M]; ring
  unfold tmBuildFFTTable
  change (TM2Spec.comp mInit.spec tmFftTabLoop).timeOf N ≤ _ ∧ (TM2Spec.comp mInit.spec tmFftTabLoop).spaceOf N ≤ _
  have hNL_M : (natEnc N).length ≤ M := by omega
  have hSt0_M' : (fftTabStEnc ((0, N), [])).length ≤ 10 * M := hSt0_M
  have hOut_M' : (fftTableEnc (fftTabFinal ((0, N), []))).length ≤ M := hOutL
  rw [hKeq]
  exact ⟨hComp.1.trans (by omega), hComp.2.trans (by omega)⟩

/-! ## Section 2: Universal `rawMulAny` & `ptmMulAny` + Append / Wire-Growth Lemmas -/

/-- Universal raw mirror of `mulGadget` for ALL widths `1 ≤ W ≤ N` using `tbl = fftTable N`. -/
def rawMulAny (s : RawState) (xs ys zs : List ℕ) (tbl : FFTTable) : RawState :=
  if 16 ≤ xs.length then
    fftMulFn ((s, (xs, (ys, zs))), tbl.getD xs.length (0, (0, 0)))
  else
    rawSchoolbookMul s xs ys zs

lemma rawMulAny_eq (s : CircuitState) (xs ys zs : List ℕ) (N : ℕ) (hWN : xs.length ≤ N)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    rawMulAny (stateToRaw s) xs ys zs (fftTable N) =
      stateToRaw (mulGadget s xs ys zs hxy hxz hxs hys hzs) := by
  unfold rawMulAny
  by_cases h16 : 16 ≤ xs.length
  · rw [ite_eq_left h16, fftTable_getD h16 hWN]
    exact fftMulFn_eq_mulGadget s xs ys zs h16 hxy hxz hxs hys hzs
  · rw [ite_eq_right h16]
    unfold mulGadget; rw [dite_eq_right h16]
    exact rawSchoolbookMul_eq s xs ys zs (by omega) hxy hxz hxs hys hzs

abbrev mulAnyIn := (RawState × (List ℕ × (List ℕ × List ℕ))) × FFTTable
abbrev mulAnyInEnc : mulAnyIn → List Bool :=
  pairBitEnc (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))) fftTableEnc

noncomputable def ptmMulAny : PTM2 mulAnyInEnc rawStateEnc (fun p => rawMulAny p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let aE := pairBitEnc rawStateEnc b3E
  let mA := PTM2.fst aE fftTableEnc; let mTbl := PTM2.snd aE fftTableEnc
  let mW := ((mA.comp (PTM2.snd rawStateEnc b3E)).comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))).comp
    (PTM2.listLength natEnc 0)
  let mGe16 := ((PTM2.const mulAnyInEnc natEnc 16).pair mW).comp PTM2.natLe
  let mTriple := (mTbl.pair mW).comp (PTM2.listGetD fftTripleEnc (0, (0, 0)))
  let mFft := (mA.pair mTriple).comp ptmFftMul
  let mSb := mA.comp ptmSchoolbookMul
  exact (mGe16.cond mFft mSb).weaken (fun p => by unfold rawMulAny; by_cases h : 16 ≤ p.1.2.1.length <;> simp [h])
attribute [irreducible] ptmMulAny

private lemma rawClampConst_append' (n : ℕ) (gs : List RawGate) (xs : List ℕ) (a : ℕ) :
    (rawClampConst (n, gs) xs a).1 = (rawClampConst (n, []) xs a).1 ∧
    (rawClampConst (n, gs) xs a).2 = gs ++ (rawClampConst (n, []) xs a).2 := by
  unfold rawClampConst; split_ifs <;> simp

private lemma rawAdd_append' (n : ℕ) (gs : List RawGate) (xs ys zs : List ℕ) :
    (rawAdd (n, gs) xs ys zs).1 = (rawAdd (n, []) xs ys zs).1 ∧
    (rawAdd (n, gs) xs ys zs).2 = gs ++ (rawAdd (n, []) xs ys zs).2 := by
  unfold rawAdd rawAddCarry; simp [List.append_assoc]

private lemma countedIter_raw_append {Ctx : Type} (step : ℕ → Ctx → RawState → RawState) (ctx : Ctx)
    (hstep : ∀ k n gs, (step k ctx (n, gs)).1 = (step k ctx (n, [])).1 ∧
      (step k ctx (n, gs)).2 = gs ++ (step k ctx (n, [])).2)
    (n : ℕ) (gs : List RawGate) :
    ∀ N, (countedIter step ctx (n, gs) N).1 = (countedIter step ctx (n, []) N).1 ∧
      (countedIter step ctx (n, gs) N).2 = gs ++ (countedIter step ctx (n, []) N).2
  | 0 => ⟨rfl, by simp [countedIter]⟩
  | N + 1 => by
    unfold countedIter
    rcases countedIter_raw_append step ctx hstep n gs N with ⟨h1, h2⟩
    set r0 := countedIter step ctx (n, []) N
    have hsp : countedIter step ctx (n, gs) N = (r0.1, gs ++ r0.2) := Prod.ext h1 h2
    rw [hsp]
    rcases hstep N r0.1 (gs ++ r0.2) with ⟨a1, a2⟩
    rcases hstep N r0.1 r0.2 with ⟨b1, b2⟩
    exact ⟨a1.trans b1.symm, by rw [a2, b2, List.append_assoc]⟩

private lemma condIter_append {Ctx : Type} {step : ℕ → Ctx → RawState → RawState} {ctx : Ctx}
    (hstep : ∀ k m g, (step k ctx (m, g)).1 = (step k ctx (m, [])).1 ∧
      (step k ctx (m, g)).2 = g ++ (step k ctx (m, [])).2)
    (cond : Prop) [Decidable cond] (N : ℕ) (gs : List RawGate) (r : RawState) :
    (if cond then countedIter step ctx (r.1, gs ++ r.2) N else (r.1, gs ++ r.2)) =
    let r' := if cond then countedIter step ctx r N else r
    (r'.1, gs ++ r'.2) := by
  rcases r with ⟨m, rgs⟩
  split_ifs
  · rcases countedIter_raw_append step ctx hstep m (gs ++ rgs) N with ⟨a1, a2⟩
    rcases countedIter_raw_append step ctx hstep m rgs N with ⟨b1, b2⟩
    dsimp only
    exact Prod.ext (a1.trans b1.symm) (by rw [a2, b2, List.append_assoc])
  · rfl

private lemma condIter_append0 {Ctx : Type} {step : ℕ → Ctx → RawState → RawState} {ctx : Ctx}
    (hstep : ∀ k m g, (step k ctx (m, g)).1 = (step k ctx (m, [])).1 ∧
      (step k ctx (m, g)).2 = g ++ (step k ctx (m, [])).2)
    (cond : Prop) [Decidable cond] (N : ℕ) (n : ℕ) (gs : List RawGate) :
    (if cond then countedIter step ctx (n, gs) N else (n, gs)) =
    let r' := if cond then countedIter step ctx (n, []) N else (n, [])
    (r'.1, gs ++ r'.2) := by
  have h := condIter_append (step := step) (ctx := ctx) hstep cond N gs (n, [])
  simpa only [List.append_nil] using h

private lemma carryStepFn_append (L : ℕ) (ctx : carryCtx) (n : ℕ) (gs : List RawGate) :
    (carryStepFn L ctx (n, gs)).1 = (carryStepFn L ctx (n, [])).1 ∧
    (carryStepFn L ctx (n, gs)).2 = gs ++ (carryStepFn L ctx (n, [])).2 := by
  unfold carryStepFn; dsimp only
  set bC := min ctx.1.1.2.2 (fftCap ctx.2.2.1 ctx.2.2.2)
  rcases rawClampConst_append' (n + bC + bC) gs _ 0 with ⟨c1a, c1b⟩
  set r1 := rawClampConst (n + bC + bC, []) (rangeFromCap n bC ctx.2.2.1 ctx.2.2.2) 0
  have hr1 : rawClampConst (n + bC + bC, gs) (rangeFromCap n bC ctx.2.2.1 ctx.2.2.2) 0 = (r1.1, gs ++ r1.2) := Prod.ext c1a c1b
  rw [hr1]
  rcases rawClampConst_append' r1.1 (gs ++ r1.2) _ 0 with ⟨c2a, c2b⟩
  rcases rawClampConst_append' r1.1 r1.2 _ 0 with ⟨c2a', c2b'⟩
  set r2 := rawClampConst r1 (rangeFromCap (n + bC) bC ctx.2.2.1 ctx.2.2.2) 0
  have hr2 : rawClampConst (r1.1, gs ++ r1.2) (rangeFromCap (n + bC) bC ctx.2.2.1 ctx.2.2.2) 0 = (r2.1, gs ++ r2.2) :=
    Prod.ext (c2a.trans c2a'.symm) (by rw [c2b, c2b', List.append_assoc])
  rw [hr2]
  rcases rawAdd_append' r2.1 (gs ++ r2.2) _ _ _ with ⟨a1, a2⟩
  rcases rawAdd_append' r2.1 r2.2 _ _ _ with ⟨a1', a2'⟩
  exact ⟨a1.trans a1'.symm, by rw [a2, a2', List.append_assoc]⟩

private lemma condIter_append_pair {Ctx : Type} {step : ℕ → Ctx → RawState → RawState} {ctx : Ctx}
    (hstep : ∀ k m g, (step k ctx (m, g)).1 = (step k ctx (m, [])).1 ∧
      (step k ctx (m, g)).2 = g ++ (step k ctx (m, [])).2)
    (cond : Prop) [Decidable cond] (N : ℕ) (gs : List RawGate) (r r0 : RawState)
    (h1 : r.1 = r0.1) (h2 : r.2 = gs ++ r0.2) :
    (if cond then countedIter step ctx r N else r).1 =
      (if cond then countedIter step ctx r0 N else r0).1 ∧
    (if cond then countedIter step ctx r N else r).2 =
      gs ++ (if cond then countedIter step ctx r0 N else r0).2 := by
  have hr : r = (r0.1, gs ++ r0.2) := Prod.ext h1 h2
  rw [hr, condIter_append hstep cond N gs r0]; exact ⟨rfl, rfl⟩

private lemma fftFwdFn_append (p1 : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (n : ℕ) (gs : List RawGate) (inRef : List ℕ × (List ℕ × ℕ)) :
    (fftFwdFn (p1, ((n, gs), inRef))).1 = (fftFwdFn (p1, ((n, []), inRef))).1 ∧
    (fftFwdFn (p1, ((n, gs), inRef))).2.1 = (fftFwdFn (p1, ((n, []), inRef))).2.1 ∧
    (fftFwdFn (p1, ((n, gs), inRef))).2.2 = gs ++ (fftFwdFn (p1, ((n, []), inRef))).2.2 := by
  rcases p1 with ⟨⟨p, R₁, R₂⟩, b, w, ρVal⟩
  rcases inRef with ⟨inFull, ref1, ref2⟩
  unfold fftFwdFn; dsimp only
  have h1 := condIter_append_pair
    (step := fun k (ctx : dftL1Ctx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.2.2.1) (fftCap ctx.2.2.1 ctx.2.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]),
          dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2)]))
    (ctx := (((p, (R₁, R₂)), (b, (w, natPowMod ρVal R₂ p))), (inFull, (ref1, ref2))))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₂ ≤ fftCap ref1 ref2) R₂ gs (n, gs) (n, []) rfl (by simp)
  have h2 := condIter_append_pair
    (step := fun k (ctx : twL2Ctx) (st : RawState) =>
      let k₁ := k / ctx.1.1.2.2; let j₂ := k % ctx.1.1.2.2
      (st.1 + min ctx.1.2.1 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.2.1, ctx.1.2.1, 1,
          min (natPowMod ctx.1.2.2.1 (k₁ * j₂) ctx.1.1.1) ctx.1.1.1]),
          rangeFromCap (ctx.1.2.2.2 + (j₂ * ctx.1.1.2.1 + k₁) * ctx.1.2.1) ctx.1.2.1 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.2.1 ctx.2.1 ctx.2.2)]))
    (ctx := (((p, (R₁, R₂)), (w, (ρVal, n))), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₁ * R₂ ≤ fftCap ref1 ref2) (R₁ * R₂) gs _ _ h1.1 h1.2
  rw [h1.1]
  set base2 := (if R₂ ≤ fftCap ref1 ref2 then
    countedIter (fun k (ctx : dftL1Ctx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.2.2.1) (fftCap ctx.2.2.1 ctx.2.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]),
          dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2)]))
      (((p, (R₁, R₂)), (b, (w, natPowMod ρVal R₂ p))), (inFull, (ref1, ref2))) (n, []) R₂
    else (n, [])).1
  have h3 := condIter_append_pair
    (step := fun k (ctx : dftContigCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
          rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
    (ctx := (((p, (R₂, w)), (natPowMod ρVal R₁ p, (1, base2))), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₁ ≤ fftCap ref1 ref2) R₁ gs _ _ h2.1 h2.2
  exact ⟨h2.1, h3.1, h3.2⟩

private lemma fftInvFn_append (p1 : (((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (n : ℕ) (gs : List RawGate) (ref : List ℕ × ℕ) :
    (fftInvFn (p1, ((n, gs), ref))).1 = (fftInvFn (p1, ((n, []), ref))).1 ∧
    (fftInvFn (p1, ((n, gs), ref))).2.1 = (fftInvFn (p1, ((n, []), ref))).2.1 ∧
    (fftInvFn (p1, ((n, gs), ref))).2.2 = gs ++ (fftInvFn (p1, ((n, []), ref))).2.2 := by
  rcases p1 with ⟨⟨⟨p, R₁, R₂⟩, D, w⟩, ⟨ρVal, D_inv⟩, baseX, baseY⟩
  rcases ref with ⟨ref1, ref2⟩
  unfold fftInvFn; dsimp only
  have h1 := condIter_append_pair
    (step := fun k (ctx : pwMulCtx) (st : RawState) =>
      (st.1 + min ctx.1.1.2 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((7, [ctx.1.1.1, ctx.1.1.2]),
          rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.1.2 ctx.2.1 ctx.2.2)]))
    (ctx := (((p, w), (baseX, baseY)), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₁ * R₂ ≤ fftCap ref1 ref2) (R₁ * R₂) gs (n, gs) (n, []) rfl (by simp)
  have h2 := condIter_append_pair
    (step := fun k (ctx : dftContigCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
          rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
    (ctx := (((p, (R₂, w)), (natPowMod (natPowMod ρVal (D - 1) p) R₁ p, (1, n))), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₁ ≤ fftCap ref1 ref2) R₁ gs _ _ h1.1 h1.2
  rw [h1.1]
  set s4_0 := if R₁ * R₂ ≤ fftCap ref1 ref2 then
    countedIter (fun k (ctx : pwMulCtx) (st : RawState) =>
      (st.1 + min ctx.1.1.2 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((7, [ctx.1.1.1, ctx.1.1.2]),
          rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.1.2 ctx.2.1 ctx.2.2)]))
      (((p, w), (baseX, baseY)), (ref1, ref2)) (n, []) (R₁ * R₂)
    else (n, [])
  have h3 := condIter_append_pair
    (step := fun k (ctx : twL5bCtx) (st : RawState) =>
      (st.1 + min ctx.1.1.2.2 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.1.2.2, ctx.1.1.2.2, 1,
          min (natPowMod ctx.1.2.1 ((k / ctx.1.1.2.1) * (k % ctx.1.1.2.1)) ctx.1.1.1) ctx.1.1.1]),
          rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2.2) ctx.1.1.2.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.1.2.2 ctx.2.1 ctx.2.2)]))
    (ctx := (((p, (R₂, w)), (natPowMod ρVal (D - 1) p, s4_0.1)), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₁ * R₂ ≤ fftCap ref1 ref2) (R₁ * R₂) gs _ _ h2.1 h2.2
  rw [h2.1]
  set s5a_0 := if R₁ ≤ fftCap ref1 ref2 then
    countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
          rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
      (((p, (R₂, w)), (natPowMod (natPowMod ρVal (D - 1) p) R₁ p, (1, n))), (ref1, ref2)) s4_0 R₁
    else s4_0
  have h4 := condIter_append_pair
    (step := fun k (ctx : dftL5cCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.2.1.1) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1.1, ctx.1.2.1.1, ctx.1.2.1.2, ctx.1.2.2.1]),
          dftL5cXFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1.1 k ctx.1.2.2.2 ctx.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.1.1) ctx.2.1 ctx.2.2)]))
    (ctx := (((p, (R₁, R₂)), ((w, natPowMod (natPowMod ρVal (D - 1) p) R₂ p), (D_inv, s5a_0.1))), (ref1, ref2)))
    (fun _ _ _ => ⟨rfl, by simp⟩) (R₂ ≤ fftCap ref1 ref2) R₂ gs _ _ h3.1 h3.2
  exact ⟨h3.1, h4.1, h4.2⟩

lemma fftMulFn_append (n : ℕ) (gs : List RawGate) (xs ys zs : List ℕ) (fft : ℕ × (ℕ × ℕ)) :
    (fftMulFn (((n, gs), (xs, (ys, zs))), fft)).1 = (fftMulFn (((n, []), (xs, (ys, zs))), fft)).1 ∧
    (fftMulFn (((n, gs), (xs, (ys, zs))), fft)).2 = gs ++ (fftMulFn (((n, []), (xs, (ys, zs))), fft)).2 := by
  unfold fftMulFn; dsimp only
  have hc : ∀ (r : RawState) (ws : List ℕ),
      rawClampConst (r.1, gs ++ r.2) ws 0 = let r' := rawClampConst r ws 0; (r'.1, gs ++ r'.2) := fun r ws => by
    rcases r with ⟨m, rgs⟩
    rcases rawClampConst_append' m (gs ++ rgs) ws 0 with ⟨a1, a2⟩
    rcases rawClampConst_append' m rgs ws 0 with ⟨b1, b2⟩
    dsimp only
    exact Prod.ext (a1.trans b1.symm) (by rw [a2, b2, List.append_assoc])
  have hc0 : ∀ (m : ℕ) (ws : List ℕ),
      rawClampConst (m, gs) ws 0 = let r' := rawClampConst (m, []) ws 0; (r'.1, gs ++ r'.2) := fun m ws => by
    simpa only [List.append_nil] using hc (m, []) ws
  rw [hc0]; dsimp only
  generalize rawClampConst (_, []) _ 0 = s4
  rw [hc s4]; dsimp only; generalize rawClampConst s4 _ 0 = s5
  rw [hc s5]; dsimp only; generalize rawClampConst s5 _ 0 = s6
  rcases fftFwdFn_append _ s6.1 (gs ++ s6.2) _ with ⟨f1a, f1b, f1c⟩
  rcases fftFwdFn_append _ s6.1 s6.2 _ with ⟨f1a', f1b', f1c'⟩
  set fx := fftFwdFn (_, (s6, _))
  have hfx : fftFwdFn (_, ((s6.1, gs ++ s6.2), _)) = (fx.1, (fx.2.1, gs ++ fx.2.2)) :=
    Prod.ext (f1a.trans f1a'.symm) (Prod.ext (f1b.trans f1b'.symm) (by rw [f1c, f1c', List.append_assoc]))
  rw [hfx]
  rcases fftFwdFn_append _ fx.2.1 (gs ++ fx.2.2) _ with ⟨f2a, f2b, f2c⟩
  rcases fftFwdFn_append _ fx.2.1 fx.2.2 _ with ⟨f2a', f2b', f2c'⟩
  set fy := fftFwdFn (_, (fx.2, _))
  have hfy : fftFwdFn (_, ((fx.2.1, gs ++ fx.2.2), _)) = (fy.1, (fy.2.1, gs ++ fy.2.2)) :=
    Prod.ext (f2a.trans f2a'.symm) (Prod.ext (f2b.trans f2b'.symm) (by rw [f2c, f2c', List.append_assoc]))
  rw [hfy]
  rcases fftInvFn_append _ fy.2.1 (gs ++ fy.2.2) _ with ⟨ia, ib, ic⟩
  rcases fftInvFn_append _ fy.2.1 fy.2.2 _ with ⟨ia', ib', ic'⟩
  set inv := fftInvFn (_, (fy.2, _))
  have hinv : fftInvFn (_, ((fy.2.1, gs ++ fy.2.2), _)) = (inv.1, (inv.2.1, gs ++ inv.2.2)) :=
    Prod.ext (ia.trans ia'.symm) (Prod.ext (ib.trans ib'.symm) (by rw [ic, ic', List.append_assoc]))
  rw [hinv]
  rw [hc (inv.2.1 + _, inv.2.2)]; dsimp only
  generalize rawClampConst (inv.2.1 + _, inv.2.2) _ 0 = cs2
  rw [hc cs2]; dsimp only; generalize rawClampConst cs2 _ 0 = cs3
  rw [condIter_append (hstep := fun L m g => carryStepFn_append L _ m g)]; dsimp only
  exact ⟨rfl, rfl⟩

lemma rawMulAny_append (n : ℕ) (gs : List RawGate) (xs ys zs : List ℕ) (tbl : FFTTable) :
    (rawMulAny (n, gs) xs ys zs tbl).1 = (rawMulAny (n, []) xs ys zs tbl).1 ∧
    (rawMulAny (n, gs) xs ys zs tbl).2 = gs ++ (rawMulAny (n, []) xs ys zs tbl).2 := by
  unfold rawMulAny
  split_ifs
  · exact fftMulFn_append n gs xs ys zs _
  · unfold rawSchoolbookMul; dsimp only
    rcases rawClampConst_append' (n + xs.length + xs.length) gs _ 0 with ⟨c1a, c1b⟩
    set r1 := rawClampConst (n + xs.length + xs.length, []) _ 0
    have hr1 : rawClampConst (n + xs.length + xs.length, gs) _ 0 = (r1.1, gs ++ r1.2) := Prod.ext c1a c1b
    rw [hr1]
    rcases rawClampConst_append' r1.1 (gs ++ r1.2) _ 0 with ⟨c2a, c2b⟩
    rcases rawClampConst_append' r1.1 r1.2 _ 0 with ⟨c2a', c2b'⟩
    exact ⟨c2a.trans c2a'.symm, by rw [c2b, c2b']; simp only [List.append_assoc]⟩

private lemma countedIter_fst_le {Ctx : Type} (step : ℕ → Ctx → RawState → RawState) (ctx : Ctx) (B : ℕ)
    (hstep : ∀ k st, (step k ctx st).1 ≤ st.1 + B) (st0 : RawState) :
    ∀ N, (countedIter step ctx st0 N).1 ≤ st0.1 + N * B
  | 0 => by simp [countedIter]
  | N + 1 => by
    unfold countedIter
    have h1 := hstep N (countedIter step ctx st0 N)
    have h2 := countedIter_fst_le step ctx B hstep st0 N
    rw [Nat.add_mul, one_mul]; omega

private lemma condIter_fst_le {Ctx : Type} (step : ℕ → Ctx → RawState → RawState) (ctx : Ctx) (B N : ℕ)
    (hstep : ∀ k st, (step k ctx st).1 ≤ st.1 + B) (st : RawState) (C : ℕ) :
    (if N ≤ C then countedIter step ctx st N else st).1 ≤ st.1 + C * B := by
  split_ifs with h
  · exact le_trans (countedIter_fst_le step ctx B hstep st N) (Nat.add_le_add_left (Nat.mul_le_mul_right B h) _)
  · omega

lemma rawMulAny_fst_le (s : RawState) (xs ys zs : List ℕ) (tbl : FFTTable) :
    let p := (tbl.getD xs.length (0, (0, 0))).1
    let C := fftCap xs p
    (rawMulAny s xs ys zs tbl).1 ≤ s.1 + 30 * (C + 1) ^ 2 + 2 * xs.length + 10 := by
  intro p C
  unfold rawMulAny
  have hcl0 : ∀ (st : RawState) (ws : List ℕ), (rawClampConst st ws 0).1 = st.1 := fun st ws => by
    unfold rawClampConst ltTwoPowBool; simp
  split_ifs with h16
  · unfold fftMulFn; dsimp only
    have hfwd : ∀ (p1 : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (st : RawState) (inF : List ℕ),
        (fftFwdFn (p1, (st, (inF, (xs, p))))).2.1 ≤ st.1 + 3 * C * C := fun p1 st inF => by
      unfold fftFwdFn; dsimp only
      set s1 := if p1.1.2.2 ≤ C then
        countedIter (fun k (ctx : dftL1Ctx) (st : RawState) =>
          (st.1 + min (ctx.1.1.2.1 * ctx.1.2.2.1) (fftCap ctx.2.2.1 ctx.2.2.2),
            st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]),
              dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2)]))
          (((p1.1.1, (p1.1.2.1, p1.1.2.2)), (p1.2.1, (p1.2.2.1, natPowMod p1.2.2.2 p1.1.2.2 p1.1.1))), (inF, (xs, p))) st p1.1.2.2
        else st
      have ha : s1.1 ≤ st.1 + C * C :=
        condIter_fst_le _ _ C p1.1.2.2 (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) st C
      set s2 := if p1.1.2.1 * p1.1.2.2 ≤ C then
        countedIter (fun k (ctx : twL2Ctx) (st : RawState) =>
          let k₁ := k / ctx.1.1.2.2; let j₂ := k % ctx.1.1.2.2
          (st.1 + min ctx.1.2.1 (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.2.1, ctx.1.2.1, 1,
              min (natPowMod ctx.1.2.2.1 (k₁ * j₂) ctx.1.1.1) ctx.1.1.1]),
              rangeFromCap (ctx.1.2.2.2 + (j₂ * ctx.1.1.2.1 + k₁) * ctx.1.2.1) ctx.1.2.1 ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 ctx.1.2.1 ctx.2.1 ctx.2.2)]))
          (((p1.1.1, (p1.1.2.1, p1.1.2.2)), (p1.2.2.1, (p1.2.2.2, st.1))), (xs, p)) s1 (p1.1.2.1 * p1.1.2.2)
        else s1
      have hb : s2.1 ≤ s1.1 + C * C :=
        condIter_fst_le _ _ C (p1.1.2.1 * p1.1.2.2) (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) s1 C
      have hc : (if p1.1.2.1 ≤ C then
        countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
          (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
              rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
          (((p1.1.1, (p1.1.2.2, p1.2.2.1)), (natPowMod p1.2.2.2 p1.1.2.1 p1.1.1, (1, s1.1))), (xs, p)) s2 p1.1.2.1
        else s2).1 ≤ s2.1 + C * C :=
        condIter_fst_le _ _ C p1.1.2.1 (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) s2 C
      have h3 : 3 * C * C = C * C + C * C + C * C := by ring
      exact le_trans hc (by omega)
    have hinv : ∀ (p1 : (((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) (st : RawState),
        (fftInvFn (p1, (st, (xs, p)))).2.1 ≤ st.1 + 4 * C * C := fun p1 st => by
      unfold fftInvFn; dsimp only
      set s4 := if p1.1.1.2.1 * p1.1.1.2.2 ≤ C then
        countedIter (fun k (ctx : pwMulCtx) (st : RawState) =>
          (st.1 + min ctx.1.1.2 (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((7, [ctx.1.1.1, ctx.1.1.2]),
              rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
              rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 ctx.1.1.2 ctx.2.1 ctx.2.2)]))
          (((p1.1.1.1, p1.1.2.2), (p1.2.2.1, p1.2.2.2)), (xs, p)) st (p1.1.1.2.1 * p1.1.1.2.2)
        else st
      have h1 : s4.1 ≤ st.1 + C * C :=
        condIter_fst_le _ _ C (p1.1.1.2.1 * p1.1.1.2.2) (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) st C
      set s5a := if p1.1.1.2.1 ≤ C then
        countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
          (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
              rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
          (((p1.1.1.1, (p1.1.1.2.2, p1.1.2.2)), (natPowMod (natPowMod p1.2.1.1 (p1.1.2.1 - 1) p1.1.1.1) p1.1.1.2.1 p1.1.1.1, (1, st.1))), (xs, p)) s4 p1.1.1.2.1
        else s4
      have h2 : s5a.1 ≤ s4.1 + C * C :=
        condIter_fst_le _ _ C p1.1.1.2.1 (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) s4 C
      set s5b := if p1.1.1.2.1 * p1.1.1.2.2 ≤ C then
        countedIter (fun k (ctx : twL5bCtx) (st : RawState) =>
          (st.1 + min ctx.1.1.2.2 (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.1.2.2, ctx.1.1.2.2, 1,
              min (natPowMod ctx.1.2.1 ((k / ctx.1.1.2.1) * (k % ctx.1.1.2.1)) ctx.1.1.1) ctx.1.1.1]),
              rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2.2) ctx.1.1.2.2 ctx.2.1 ctx.2.2 ++
              rangeFromCap st.1 ctx.1.1.2.2 ctx.2.1 ctx.2.2)]))
          (((p1.1.1.1, (p1.1.1.2.2, p1.1.2.2)), (natPowMod p1.2.1.1 (p1.1.2.1 - 1) p1.1.1.1, s4.1)), (xs, p)) s5a (p1.1.1.2.1 * p1.1.1.2.2)
        else s5a
      have h3 : s5b.1 ≤ s5a.1 + C * C :=
        condIter_fst_le _ _ C (p1.1.1.2.1 * p1.1.1.2.2) (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) s5a C
      have h4 : (if p1.1.1.2.2 ≤ C then
        countedIter (fun k (ctx : dftL5cCtx) (st : RawState) =>
          (st.1 + min (ctx.1.1.2.1 * ctx.1.2.1.1) (fftCap ctx.2.1 ctx.2.2),
            st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1.1, ctx.1.2.1.1, ctx.1.2.1.2, ctx.1.2.2.1]),
              dftL5cXFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1.1 k ctx.1.2.2.2 ctx.2 ++
              rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.1.1) ctx.2.1 ctx.2.2)]))
          (((p1.1.1.1, (p1.1.1.2.1, p1.1.1.2.2)), ((p1.1.2.2, natPowMod (natPowMod p1.2.1.1 (p1.1.2.1 - 1) p1.1.1.1) p1.1.1.2.2 p1.1.1.1), (p1.2.1.2, s5a.1))), (xs, p)) s5b p1.1.1.2.2
        else s5b).1 ≤ s5b.1 + C * C :=
        condIter_fst_le _ _ C p1.1.1.2.2 (fun _ _ => Nat.add_le_add_left (Nat.min_le_right _ C) _) s5b C
      have h4eq : 4 * C * C = C * C + C * C + C * C + C * C := by ring
      exact le_trans h4 (by omega)
    have hs6_gen : ∀ (a b c : ℕ) (w1 w2 w3 : List ℕ),
        (rawClampConst (rawClampConst (rawClampConst (s.1 + min a C + min b C + min c C, s.2) w1 0) w2 0) w3 0).1 ≤
          s.1 + 3 * C := fun a b c w1 w2 w3 => by
      rw [hcl0, hcl0, hcl0]
      have := Nat.min_le_right a C; have := Nat.min_le_right b C; have := Nat.min_le_right c C; omega
    have hcs3_gen : ∀ (st : RawState) (a : ℕ) (w1 w2 : List ℕ),
        (rawClampConst (rawClampConst (st.1 + min a C, st.2) w1 0) w2 0).1 ≤ st.1 + C := fun st a w1 w2 => by
      rw [hcl0, hcl0]; exact Nat.add_le_add_left (Nat.min_le_right a C) _
    have hcar : ∀ (L : ℕ) (ctx : carryCtx) (st : RawState),
        ctx.2.2 = (xs, p) → (carryStepFn L ctx st).1 ≤ st.1 + 4 * C + 2 := fun L ctx st hctx => by
      unfold carryStepFn; dsimp only
      have hadd1 : ∀ (a : RawState) (u v w : List ℕ), (rawAdd a u v w).1 = a.1 + u.length + 2 := fun a u v w => by
        unfold rawAdd rawAddCarry; dsimp only; omega
      rw [hadd1, hcl0, hcl0, List.length_append, hctx]; dsimp only
      have h3' := Nat.min_le_right ctx.1.1.2.2 (fftCap xs p)
      have h1'' : (rangeFromCap (ctx.1.2.2.1 + (L % ctx.1.1.2.1 * ctx.1.1.1 + L / ctx.1.1.2.1) * ctx.1.2.1) ctx.1.2.1 xs p).length ≤ C :=
        rangeFromCap_len_le _ _ xs p
      have h2'' : (rangeFromCap st.1 (min ctx.1.1.2.2 (fftCap xs p)) xs p).length ≤ C :=
        rangeFromCap_len_le _ _ xs p
      omega
    have hring : 30 * (C + 1) ^ 2 = 30 * (C * C) + 60 * C + 30 := by ring
    have hmul4 : C * (4 * C + 2) = 4 * (C * C) + 2 * C := by ring
    refine le_trans (condIter_fst_le carryStepFn _ (4 * C + 2) _ (fun L st => hcar L _ st rfl) _ C) ?_
    refine le_trans (Nat.add_le_add_right (hcs3_gen _ _ _ _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (hinv _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hfwd _ _ _) _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hfwd _ _ _) _) _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hs6_gen _ _ _ _ _ _) _) _) _) _) _) ?_
    have h3 : 3 * C * C = 3 * (C * C) := by ring
    have h4 : 4 * C * C = 4 * (C * C) := by ring
    omega
  · unfold rawSchoolbookMul; dsimp only
    rw [hcl0, hcl0]; omega

end PrimeDirichletTM2.TM2.AffineCounting
