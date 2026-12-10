import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm

/-!
# Loop Wrapper, List Helpers on `natListBitEnc`, and Trial-Division Primality (`FinTM2`)

Modular helper primitives shared by `CRTPrimesAndRecon.lean` and `Transcendentals/`:
1. `tmLoopSimple`: ergonomic invariant/measure wrapper around `tmLoopBounded`.
2. `tmNatListHeadD`, `tmNatListTail`, `tmNatListRev` (`O((|xs|+1)^2)` time, `O(|xs|+1)` space).
3. `isPrimeTrial`, `isPrimeTrial_iff`, and `[irreducible]` `tmIsPrimeTrial`
   (`O((Nat.sqrt n + 1) * (|n| + 1)^2)` time, `O(|n| + 1)` space).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

/-! ## Section 0: Ergonomic Loop Wrapper -/

/-- Ergonomic invariant/measure wrapper around `tmLoopBounded`. -/
noncomputable def tmLoopSimple {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (g : α → β) (Mstep : TM2Spec ea (sumBitEnc ea eb) step)
    (I : α → α → Prop) (Φ : α → ℕ) (fuel Tstep Sstep : α → ℕ)
    (hinit : ∀ x0, I x0 x0)
    (hstep : ∀ x0 x, I x0 x →
      match step x with
      | .inl x' => I x0 x' ∧ Φ x' < Φ x
      | .inr y => y = g x0)
    (hfuel : ∀ x0, Φ x0 < fuel x0)
    (hT : ∀ x0 x, I x0 x → 2 * Mstep.timeOf x + 4 * (ea x).length +
        4 * Sum.elim (fun x' => (ea x').length) (fun y => (eb y).length) (step x) + 12 ≤ Tstep x0)
    (hS : ∀ x0 x, I x0 x → max (Mstep.spaceOf x) (max (ea x).length
        (Sum.elim (fun x' => (ea x').length) (fun y => (eb y).length) (step x))) ≤ Sstep x0) :
    TM2Spec ea eb g :=
  tmLoopBounded g Mstep (fun x0 => fuel x0 * Tstep x0) Sstep (fun x0 =>
    loopTrace_of_measure_le (I x0) Φ (fun _ => g x0) (fuel x0) (Tstep x0) (Sstep x0)
      (fun x hx => by
        have ht := hT x0 x hx
        have hs := hS x0 x hx
        have hm := hstep x0 x hx
        refine ⟨?_, ?_, ?_⟩
        · cases hst : step x with
          | inl x' => simp only [hst, Sum.elim_inl] at ht ⊢; omega
          | inr y => simp only [hst, Sum.elim_inr] at ht ⊢; omega
        · cases hst : step x with
          | inl x' => simp only [hst, Sum.elim_inl] at hs ⊢; exact hs
          | inr y => simp only [hst, Sum.elim_inr] at hs ⊢; exact hs
        · cases hst : step x with
          | inl x' => simp only [hst] at hm ⊢; exact ⟨hm.1, trivial, hm.2⟩
          | inr y => simp only [hst] at hm ⊢; exact hm)
      x0 (hinit x0) (hfuel x0))

lemma tmLoopSimple_timeOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (g : α → β) (Mstep : TM2Spec ea (sumBitEnc ea eb) step)
    (I : α → α → Prop) (Φ : α → ℕ) (fuel Tstep Sstep : α → ℕ)
    (hinit hstep hfuel hT hS) (x0 : α) :
    (tmLoopSimple g Mstep I Φ fuel Tstep Sstep hinit hstep hfuel hT hS).timeOf x0 =
      4 * (ea x0).length + fuel x0 * Tstep x0 + 4 * (eb (g x0)).length + 14 :=
  tmLoopBounded_timeOf ..

lemma tmLoopSimple_spaceOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (g : α → β) (Mstep : TM2Spec ea (sumBitEnc ea eb) step)
    (I : α → α → Prop) (Φ : α → ℕ) (fuel Tstep Sstep : α → ℕ)
    (hinit hstep hfuel hT hS) (x0 : α) :
    (tmLoopSimple g Mstep I Φ fuel Tstep Sstep hinit hstep hfuel hT hS).spaceOf x0 =
      max (Sstep x0) (max (ea x0).length (eb (g x0)).length) + 1 +
        (ea x0).length + (eb (g x0)).length :=
  tmLoopBounded_spaceOf ..

/-! ## Section 1: List Helpers on `natListBitEnc` -/

lemma natListBitEnc_length_ge_two_mul (xs : List ℕ) :
    2 * xs.length ≤ (natListBitEnc xs).length := by
  induction xs with
  | nil => simp [natListBitEnc_nil_len]
  | cons x xs ih => rw [natListBitEnc_cons_len, List.length_cons]; omega

lemma natEnc_headD_le_list (xs : List ℕ) :
    (natEnc (xs.headD 0)).length ≤ (natListBitEnc xs).length := by
  cases xs with
  | nil => simp [natEnc_length_zero]
  | cons x xs => rw [List.headD_cons, natListBitEnc_cons_len]; omega

lemma natListBitEnc_tail_le (xs : List ℕ) :
    (natListBitEnc xs.tail).length ≤ (natListBitEnc xs).length := by
  cases xs with
  | nil => simp
  | cons x xs => rw [List.tail_cons, natListBitEnc_cons_len]; omega

lemma natListBitEnc_reverse_length (xs : List ℕ) :
    (natListBitEnc xs.reverse).length = (natListBitEnc xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hApp : ∀ as bs : List ℕ,
        (natListBitEnc (as ++ bs)).length =
          (natListBitEnc as).length + (natListBitEnc bs).length := by
      intro as bs; induction as with
      | nil => simp [natListBitEnc_nil_len]
      | cons a as iha => simp only [List.cons_append, natListBitEnc_cons_len, iha]; omega
    rw [List.reverse_cons, hApp, ih, natListBitEnc_cons_len, natListBitEnc_cons_len,
      natListBitEnc_nil_len]
    omega

/-- Pad empty list to `[0]` so its encoding equals `pairBitEnc natEnc natListBitEnc (headD 0, tail)`. -/
private noncomputable def tmNatListHeadTail :
    TM2Spec natListBitEnc (pairBitEnc natEnc natListBitEnc) (fun xs => (xs.headD 0, xs.tail)) :=
  let mPad := TM2Spec.cond (tmListIsNil natEnc)
    (TM2Spec.const natListBitEnc natListBitEnc [0]) (TM2Spec.id natListBitEnc)
  { tm := mPad.tm, inputAlphabet := mPad.inputAlphabet, outputAlphabet := mPad.outputAlphabet,
    timeOf := mPad.timeOf, spaceOf := mPad.spaceOf,
    runs := fun xs => by
      have h := mPad.runs xs
      have henc : natListBitEnc (if xs.isEmpty then [0] else xs) =
          pairBitEnc natEnc natListBitEnc (xs.headD 0, xs.tail) := by cases xs <;> rfl
      rw [← henc]; exact h }

private lemma tmNatListHeadTail_cost (xs : List ℕ) :
    tmNatListHeadTail.timeOf xs ≤ 40 * (natListBitEnc xs).length + 80 ∧
    tmNatListHeadTail.spaceOf xs ≤ 20 * (natListBitEnc xs).length + 40 := by
  dsimp only [tmNatListHeadTail]
  have h0L : (natListBitEnc [0]).length = 2 := by
    rw [natListBitEnc_cons_len, natEnc_length_zero, natListBitEnc_nil_len]
  have hNilT : (tmListIsNil natEnc).timeOf xs ≤ 2 * (natListBitEnc xs).length + 5 :=
    tmListIsNil_timeOf_le natEnc xs
  have hNilS : (tmListIsNil natEnc).spaceOf xs ≤ (natListBitEnc xs).length + 2 :=
    tmListIsNil_spaceOf_le natEnc xs
  have hc := cond_ts (tmListIsNil natEnc)
    (TM2Spec.const natListBitEnc natListBitEnc [0]) (TM2Spec.id natListBitEnc) xs
    (tB := 4 * (natListBitEnc xs).length + 10) (sB := 3 * (natListBitEnc xs).length + 6)
    ⟨hNilT, hNilS⟩
    ⟨by split_ifs
        · rw [tm2Spec_const_timeOf]; change 2 * (natListBitEnc xs).length + 5 ≤ _; omega
        · rw [tm2Spec_id_timeOf]; change 4 * (natListBitEnc xs).length + 6 ≤ _; omega,
     by split_ifs
        · rw [tm2Spec_const_spaceOf]; change (natListBitEnc xs).length + (natListBitEnc [0]).length + 1 ≤ _; omega
        · rw [tm2Spec_id_spaceOf]; change 3 * (natListBitEnc xs).length + 1 ≤ _; omega⟩
  have hlen : (natListBitEnc (if xs.isEmpty then [0] else xs)).length ≤
      (natListBitEnc xs).length + 2 := by
    split_ifs
    · rw [h0L]; omega
    · omega
  change _ ≤ _ ∧ _ ≤ _ at hc
  dsimp only [natListBitEnc] at hc hlen ⊢
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmNatListHeadTail

noncomputable def tmNatListHeadD : TM2Spec natListBitEnc natEnc (fun xs => xs.headD 0) :=
  TM2Spec.comp tmNatListHeadTail (TM2Spec.fst natEnc natListBitEnc)

lemma tmNatListHeadD_cost (xs : List ℕ) :
    tmNatListHeadD.timeOf xs ≤ 150 * (natListBitEnc xs).length + 300 ∧
    tmNatListHeadD.spaceOf xs ≤ 50 * (natListBitEnc xs).length + 100 := by
  dsimp only [tmNatListHeadD]
  have hht := tmNatListHeadTail_cost xs
  have h1 := natEnc_headD_le_list xs; have h2 := natListBitEnc_tail_le xs
  have hlen : (pairBitEnc natEnc natListBitEnc (xs.headD 0, xs.tail)).length ≤
      3 * (natListBitEnc xs).length + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hFstT : (TM2Spec.fst natEnc natListBitEnc).timeOf (xs.headD 0, xs.tail) ≤
      12 * (natListBitEnc xs).length + 15 := by
    rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hFstS : (TM2Spec.fst natEnc natListBitEnc).spaceOf (xs.headD 0, xs.tail) ≤
      7 * (natListBitEnc xs).length + 5 := by
    rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hc := comp_ts tmNatListHeadTail (TM2Spec.fst natEnc natListBitEnc) xs hht ⟨hFstT, hFstS⟩
  dsimp only at hc
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmNatListHeadD

noncomputable def tmNatListTail : TM2Spec natListBitEnc natListBitEnc List.tail :=
  let m := TM2Spec.comp tmNatListHeadTail (TM2Spec.snd natEnc natListBitEnc)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatListTail_cost (xs : List ℕ) :
    tmNatListTail.timeOf xs ≤ 150 * (natListBitEnc xs).length + 300 ∧
    tmNatListTail.spaceOf xs ≤ 50 * (natListBitEnc xs).length + 100 := by
  dsimp only [tmNatListTail, TM2Spec.weaken]
  have hht := tmNatListHeadTail_cost xs
  have h1 := natEnc_headD_le_list xs; have h2 := natListBitEnc_tail_le xs
  have hlen : (pairBitEnc natEnc natListBitEnc (xs.headD 0, xs.tail)).length ≤
      3 * (natListBitEnc xs).length + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hSndT : (TM2Spec.snd natEnc natListBitEnc).timeOf (xs.headD 0, xs.tail) ≤
      12 * (natListBitEnc xs).length + 15 := by
    rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hSndS : (TM2Spec.snd natEnc natListBitEnc).spaceOf (xs.headD 0, xs.tail) ≤
      7 * (natListBitEnc xs).length + 5 := by
    rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  have hc := comp_ts tmNatListHeadTail (TM2Spec.snd natEnc natListBitEnc) xs hht ⟨hSndT, hSndS⟩
  dsimp only at hc
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmNatListTail

private abbrev natList2Enc := pairBitEnc natListBitEnc natListBitEnc

private def natListRevStep (p : List ℕ × List ℕ) : (List ℕ × List ℕ) ⊕ List ℕ :=
  if p.1.isEmpty then .inr p.2 else .inl (p.1.tail, p.1.headD 0 :: p.2)

private noncomputable def tmNatListRevStep :
    TM2Spec natList2Enc (sumBitEnc natList2Enc natListBitEnc) natListRevStep :=
  let mF := TM2Spec.fst natListBitEnc natListBitEnc
  let mS := TM2Spec.snd natListBitEnc natListBitEnc
  TM2Spec.cond (TM2Spec.comp mF (tmListIsNil natEnc))
    (TM2Spec.comp mS (tmInr natList2Enc natListBitEnc))
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp mF tmNatListTail)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF tmNatListHeadD) mS) (tmListCons natEnc)))
      (tmInl natList2Enc natListBitEnc))

private lemma tmNatListRevStep_cost (p : List ℕ × List ℕ) :
    tmNatListRevStep.timeOf p ≤
      60000 * ((natListBitEnc p.1).length + (natListBitEnc p.2).length + 1) + 60000 ∧
    tmNatListRevStep.spaceOf p ≤
      5000 * ((natListBitEnc p.1).length + (natListBitEnc p.2).length + 1) + 5000 := by
  dsimp only [tmNatListRevStep]
  set W := (natListBitEnc p.1).length + (natListBitEnc p.2).length + 1
  have h1W : (natListBitEnc p.1).length ≤ W := by omega
  have h2W : (natListBitEnc p.2).length ≤ W := by omega
  have hpLen : (pairBitEnc natListBitEnc natListBitEnc p).length ≤ 2 * W + 2 := by
    rw [pairBitEnc_length]; omega
  have hHd : (natEnc (p.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list p.1) h1W
  have hTl : (natListBitEnc p.1.tail).length ≤ W := le_trans (natListBitEnc_tail_le p.1) h1W
  have hF : (TM2Spec.fst natListBitEnc natListBitEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.fst natListBitEnc natListBitEnc).spaceOf p ≤ 10 * W + 10 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hS : (TM2Spec.snd natListBitEnc natListBitEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.snd natListBitEnc natListBitEnc).spaceOf p ≤ 10 * W + 10 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hNilT : (tmListIsNil natEnc).timeOf p.1 ≤ 10 * W + 10 :=
    le_trans (tmListIsNil_timeOf_le natEnc p.1) (by change 2 * (natListBitEnc p.1).length + 5 ≤ _; omega)
  have hNilS : (tmListIsNil natEnc).spaceOf p.1 ≤ 10 * W + 10 :=
    le_trans (tmListIsNil_spaceOf_le natEnc p.1) (by change (natListBitEnc p.1).length + 2 ≤ _; omega)
  have hIs := comp_ts_poly (TM2Spec.fst natListBitEnc natListBitEnc) (tmListIsNil natEnc) p hF
    ⟨hNilT, hNilS⟩ (cT := 300) (cS := 200)
    (by simp only [boolBitEnc_len]; omega)
    (by simp only [boolBitEnc_len]; omega)
    (by norm_num) (by norm_num)
  have hInr := comp_ts_poly (TM2Spec.snd natListBitEnc natListBitEnc)
    (tmInr natList2Enc natListBitEnc) p hS
    ⟨le_trans (tmInr_timeOf_le _ _ p.2) (by omega),
     le_trans (tmInr_spaceOf_le _ _ p.2) (by omega)⟩
    (c₂ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    (by simp only [sumBitEnc_inr_len]; omega)
    (by simp only [sumBitEnc_inr_len]; omega)
    (by norm_num) (by norm_num)
  have hTlC := comp_ts_poly (TM2Spec.fst natListBitEnc natListBitEnc) tmNatListTail p hF
    ⟨le_trans (tmNatListTail_cost p.1).1 (by omega),
     le_trans (tmNatListTail_cost p.1).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 900) (cS := 250)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hHdC := comp_ts_poly (TM2Spec.fst natListBitEnc natListBitEnc) tmNatListHeadD p hF
    ⟨le_trans (tmNatListHeadD_cost p.1).1 (by omega),
     le_trans (tmNatListHeadD_cost p.1).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 900) (cS := 250)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hPrC := pair_ts_poly (TM2Spec.comp (TM2Spec.fst natListBitEnc natListBitEnc) tmNatListHeadD)
    (TM2Spec.snd natListBitEnc natListBitEnc) p hHdC hS
    (cT := 2200) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  have hConsL : (natListBitEnc (p.1.headD 0 :: p.2)).length ≤ 3 * W + 2 := by
    rw [natListBitEnc_cons_len]; omega
  have hConsT : (tmListCons natEnc).timeOf (p.1.headD 0, p.2) ≤ 20 * W + 20 :=
    le_trans (tmListCons_timeOf_le natEnc _)
      (by dsimp only; change 8 * (natEnc (p.1.headD 0)).length + 4 * (natListBitEnc p.2).length + 14 ≤ _; omega)
  have hConsS : (tmListCons natEnc).spaceOf (p.1.headD 0, p.2) ≤ 10 * W + 10 :=
    le_trans (tmListCons_spaceOf_le natEnc _)
      (by dsimp only; change 6 * (natEnc (p.1.headD 0)).length + 3 * (natListBitEnc p.2).length + 7 ≤ _; omega)
  have hCons := comp_ts_poly _ (tmListCons natEnc) p hPrC ⟨hConsT, hConsS⟩
    (cT := 4700) (cS := 700)
    (by simp only [pairBitEnc_length]; dsimp only [natListBitEnc] at h1W h2W hHd hConsL ⊢; omega)
    (by simp only [pairBitEnc_length]; dsimp only [natListBitEnc] at h1W h2W hHd hConsL ⊢; omega)
    (by norm_num) (by norm_num)
  have hNx := pair_ts_poly _ _ p hTlC hCons (cT := 12000) (cS := 1200)
    (by dsimp only [natListBitEnc] at hpLen hTl hConsL ⊢; omega)
    (by dsimp only [natListBitEnc] at hpLen hTl hConsL ⊢; omega)
    (by norm_num) (by norm_num)
  have hNxL : (natList2Enc (p.1.tail, p.1.headD 0 :: p.2)).length ≤ 5 * W + 6 := by
    simp only [natList2Enc, pairBitEnc_length]; omega
  have hInl := comp_ts_poly _ (tmInl natList2Enc natListBitEnc) p hNx
    ⟨le_trans (tmInl_timeOf_le _ _ _) (by dsimp only; omega),
     le_trans (tmInl_spaceOf_le _ _ _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 25000) (cS := 1500)
    (by rw [sumBitEnc_inl_len]; dsimp only [natList2Enc] at hNxL ⊢; omega)
    (by rw [sumBitEnc_inl_len]; dsimp only [natList2Enc] at hNxL ⊢; omega)
    (by norm_num) (by norm_num)
  exact cond_ts_poly _ _ _ p hIs
    ⟨by split_ifs
        · exact le_trans hInr.1 (by omega)
        · exact hInl.1,
     by split_ifs
        · exact le_trans hInr.2 (by omega)
        · exact hInl.2⟩
    (c₂ := 25000) (s₂ := 1500) (cT := 60000) (cS := 5000)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;>
        (dsimp only [natList2Enc] at hNxL ⊢; omega))
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;>
        (dsimp only [natList2Enc] at hNxL ⊢; omega))
    (by norm_num) (by norm_num)

attribute [irreducible] tmNatListRevStep

private noncomputable def tmNatListRevLoop :
    TM2Spec natList2Enc natListBitEnc (fun p => p.1.reverse ++ p.2) :=
  tmLoopSimple (fun p => p.1.reverse ++ p.2) tmNatListRevStep
    (fun p0 p => p.1.reverse ++ p.2 = p0.1.reverse ++ p0.2 ∧
      (natListBitEnc p.1).length + (natListBitEnc p.2).length ≤
        (natListBitEnc p0.1).length + (natListBitEnc p0.2).length)
    (fun p => p.1.length)
    (fun p0 => (natListBitEnc p0.1).length + 1)
    (fun p0 => 15 * 10 ^ 4 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length + 1) + 15 * 10 ^ 4)
    (fun p0 => 6000 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length + 1) + 6000)
    (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 p ⟨hinv, hle⟩ => by
      cases hp1 : p.1 with
      | nil => simp [natListRevStep, hp1]; simpa [hp1] using hinv
      | cons x xs =>
        simp only [natListRevStep, hp1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons]
        rw [hp1, natListBitEnc_cons_len] at hle
        exact ⟨⟨by simpa [hp1, List.reverse_cons, List.append_assoc] using hinv,
          by rw [natListBitEnc_cons_len]; omega⟩, by simp⟩)
    (fun p0 => by have := natListBitEnc_length_ge_two_mul p0.1; omega)
    (fun p0 p ⟨_, hle⟩ => by
      have hst := (tmNatListRevStep_cost p).1
      have hL1 : (natList2Enc p).length ≤
          2 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length) + 2 := by
        simp only [natList2Enc, pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (natList2Enc x').length) (fun y => (natListBitEnc y).length)
          (natListRevStep p) ≤
          5 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length) + 6 := by
        dsimp only [natListRevStep]; split_ifs
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inl, natList2Enc, pairBitEnc_length, natListBitEnc_cons_len]
          have := natEnc_headD_le_list p.1; have := natListBitEnc_tail_le p.1; omega
      omega)
    (fun p0 p ⟨_, hle⟩ => by
      have hst := (tmNatListRevStep_cost p).2
      have hL1 : (natList2Enc p).length ≤
          2 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length) + 2 := by
        simp only [natList2Enc, pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (natList2Enc x').length) (fun y => (natListBitEnc y).length)
          (natListRevStep p) ≤
          5 * ((natListBitEnc p0.1).length + (natListBitEnc p0.2).length) + 6 := by
        dsimp only [natListRevStep]; split_ifs
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inl, natList2Enc, pairBitEnc_length, natListBitEnc_cons_len]
          have := natEnc_headD_le_list p.1; have := natListBitEnc_tail_le p.1; omega
      exact max_le (by omega) (max_le (by omega) (by omega)))

private lemma tmNatListRevLoop_init_cost (xs : List ℕ) :
    tmNatListRevLoop.timeOf (xs, []) ≤ 32 * 10 ^ 4 * ((natListBitEnc xs).length + 1) ^ 2 + 32 * 10 ^ 4 ∧
    tmNatListRevLoop.spaceOf (xs, []) ≤ 7000 * ((natListBitEnc xs).length + 1) + 7000 := by
  set L := (natListBitEnc xs).length + 1
  have hL1 : 1 ≤ L := by omega
  have hLle : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  dsimp only [tmNatListRevLoop]
  rw [tmLoopSimple_timeOf, tmLoopSimple_spaceOf]
  simp only [natList2Enc, pairBitEnc_length, natListBitEnc_nil_len, List.append_nil,
    natListBitEnc_reverse_length]
  have hL : (natListBitEnc xs).length + 0 + 1 = L := by omega
  have hL' : (natListBitEnc xs).length + 1 = L := rfl
  have hsq : L * (15 * 10 ^ 4 * L + 15 * 10 ^ 4) ≤ 3 * 10 ^ 5 * L ^ 2 := by
    have : 15 * 10 ^ 4 * L + 15 * 10 ^ 4 ≤ 3 * 10 ^ 5 * L := by omega
    calc L * (15 * 10 ^ 4 * L + 15 * 10 ^ 4) ≤ L * (3 * 10 ^ 5 * L) := Nat.mul_le_mul_left L this
      _ = 3 * 10 ^ 5 * L ^ 2 := by ring
  constructor
  · rw [hL']; dsimp only [L] at hsq hLle ⊢; omega
  · rw [hL]; omega

attribute [irreducible] tmNatListRevLoop

noncomputable def tmNatListRev : TM2Spec natListBitEnc natListBitEnc List.reverse :=
  let m := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id natListBitEnc) (tmListNil natListBitEnc natEnc))
    tmNatListRevLoop
  m.weaken (fun xs => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatListRev_cost (xs : List ℕ) :
    tmNatListRev.timeOf xs ≤ 8 * 10 ^ 5 * ((natListBitEnc xs).length + 1) ^ 2 + 8 * 10 ^ 5 ∧
    tmNatListRev.spaceOf xs ≤ 10 ^ 4 * ((natListBitEnc xs).length + 1) + 10 ^ 4 := by
  dsimp only [tmNatListRev, TM2Spec.weaken]
  set L := (natListBitEnc xs).length + 1
  have hL1 : 1 ≤ L := by omega
  have hLle : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hP := pair_ts (TM2Spec.id natListBitEnc) (tmListNil natListBitEnc natEnc) xs
    ⟨le_of_eq (tm2Spec_id_timeOf natListBitEnc xs), le_of_eq (tm2Spec_id_spaceOf natListBitEnc xs)⟩
    ⟨tmListNil_timeOf_le _ _ xs, tmListNil_spaceOf_le _ _ xs⟩
  have hLoop := tmNatListRevLoop_init_cost xs
  have hc := comp_ts _ tmNatListRevLoop xs hP hLoop
  simp only [natList2Enc, pairBitEnc_length, natListBitEnc_nil_len, List.append_nil,
    natListBitEnc_reverse_length, natListBitEnc] at hc hLoop hLle ⊢
  dsimp only [L, natListBitEnc] at hLle hc ⊢
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmNatListRev

/-! ## Section 2: Trial-Division Primality (`isPrimeTrial`, `tmIsPrimeTrial`) -/

def trialDivLoop (d r n : ℕ) : Bool :=
  if _h : r < d then true
  else if n % d = 0 then false
  else trialDivLoop (d + 1) r n
termination_by r + 1 - d

lemma trialDivLoop_iff (d r n : ℕ) :
    trialDivLoop d r n = true ↔ ∀ k, d ≤ k → k ≤ r → ¬ (k ∣ n) := by
  unfold trialDivLoop
  split_ifs with h1 h2
  · constructor
    · intro _ k hk1 hk2; omega
    · intro _; rfl
  · constructor
    · intro h; simp at h
    · intro h; exact absurd (Nat.dvd_of_mod_eq_zero h2) (h d le_rfl (by omega))
  · rw [trialDivLoop_iff (d + 1) r n]
    constructor
    · intro h k hk1 hk2
      by_cases hkd : k = d
      · subst hkd; intro hdvd; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact h k (by omega) hk2
    · intro h k hk1 hk2; exact h k (by omega) hk2
termination_by r + 1 - d

def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false else trialDivLoop 2 (Nat.sqrt n) n

theorem isPrimeTrial_iff (n : ℕ) : isPrimeTrial n = true ↔ Nat.Prime n := by
  unfold isPrimeTrial
  split_ifs with hlt
  · constructor
    · intro h; simp at h
    · intro hp; have := hp.two_le; omega
  · rw [trialDivLoop_iff]
    constructor
    · intro h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm1 hm2 hdvd => ?_⟩
      by_cases hms : m ≤ Nat.sqrt n
      · exact h m hm1 hms hdvd
      · have hq_dvd : (n / m) ∣ n := Nat.div_dvd_of_dvd hdvd
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
        have hq2 : 2 ≤ n / m := by
          by_contra hq; have : n / m ≤ 1 := by omega
          have : m * (n / m) ≤ m * 1 := Nat.mul_le_mul_left m this
          omega
        have hqs : n / m ≤ Nat.sqrt n := by
          by_contra hbig
          have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
          have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * (n / m) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        exact h (n / m) hq2 hqs hq_dvd
    · intro hp k hk1 hk2 hdvd
      rcases hp.eq_one_or_self_of_dvd k hdvd with hk_eq | hk_eq
      · omega
      · have hsq : k * k ≤ n := Nat.le_sqrt.mp hk2
        rw [hk_eq] at hsq
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega

private def trialStep (s : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ Bool :=
  if s.2.1 < s.1 then .inr true
  else if s.2.2 % s.1 = 0 then .inr false
  else .inl (s.1 + 1, (s.2.1, s.2.2))

private noncomputable def tmTrialStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc boolBitEnc) trialStep :=
  let mStop := TM2Spec.comp (TM2Spec.pair tmP3_2 tmP3_1) tmNatLt
  let mDiv0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmP3_3 tmP3_1) tmNatMod) tmIsZero
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp tmP3_1 (tmAddConst 1)) (TM2Spec.pair tmP3_2 tmP3_3))
    (tmInl nat3Enc boolBitEnc)
  let m := TM2Spec.cond mStop
    (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr true))
    (TM2Spec.cond mDiv0
      (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr false))
      mNext)
  m.weaken (fun s => by simp [trialStep]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmTrialStep_cost (s : ℕ × (ℕ × ℕ)) :
    tmTrialStep.timeOf s ≤
      7 * 10 ^ 9 * ((natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 2 +
        7 * 10 ^ 9 ∧
    tmTrialStep.spaceOf s ≤
      10 ^ 5 * ((natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1) +
        10 ^ 5 := by
  dsimp only [tmTrialStep, TM2Spec.weaken]
  set W := (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWle : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hs1W : (natEnc s.1).length ≤ W := by omega
  have hs2W : (natEnc s.2.1).length ≤ W := by omega
  have hs3W : (natEnc s.2.2).length ≤ W := by omega
  have hsLen : (nat3Enc s).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hP := tmP3_cost s
  have hP1 : tmP3_1.timeOf s ≤ 100 * W ^ 2 + 100 ∧ tmP3_1.spaceOf s ≤ 40 * W + 40 :=
    ⟨by omega, by omega⟩
  have hP2 : tmP3_2.timeOf s ≤ 100 * W ^ 2 + 100 ∧ tmP3_2.spaceOf s ≤ 40 * W + 40 :=
    ⟨by omega, by omega⟩
  have hP3 : tmP3_3.timeOf s ≤ 100 * W ^ 2 + 100 ∧ tmP3_3.spaceOf s ≤ 40 * W + 40 :=
    ⟨by omega, by omega⟩
  have hStP := pair_ts_poly tmP3_2 tmP3_1 s hP2 hP1 (cT := 700) (cS := 300)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hStop := comp_ts_poly _ tmNatLt s hStP
    ⟨le_trans (tmNatLt_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatLt_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 2000) (cS := 500)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)
  have hModP := pair_ts_poly tmP3_3 tmP3_1 s hP3 hP1 (cT := 700) (cS := 300)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hModC : tmNatMod.timeOf (s.2.2, s.1) ≤ 3 * 10 ^ 8 * W ^ 2 + 3 * 10 ^ 8 ∧
      tmNatMod.spaceOf (s.2.2, s.1) ≤ 22000 * W + 22000 := by
    have h1 := tmNatMod_timeOf_le (s.2.2, s.1); have h2 := tmNatMod_spaceOf_le (s.2.2, s.1)
    have hle : (natEnc s.2.2).length + (natEnc s.1).length + 1 ≤ W := by omega
    have hsq : ((natEnc s.2.2).length + (natEnc s.1).length + 1) ^ 2 ≤ W ^ 2 :=
      Nat.pow_le_pow_left hle 2
    exact ⟨le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_left _ hsq) le_rfl),
      le_trans h2 (Nat.add_le_add (Nat.mul_le_mul_left _ hle) le_rfl)⟩
  have hModL : (natEnc (s.2.2 % s.1)).length ≤ (natEnc s.2.2).length :=
    natEnc_length_mono (Nat.mod_le _ _)
  have hMod := comp_ts_poly _ tmNatMod s hModP hModC (cT := 7 * 10 ^ 8) (cS := 30000)
    (by rw [nat2Enc_len]; dsimp only; omega)
    (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hDiv0 := comp_ts_poly _ tmIsZero s hMod
    ⟨le_trans (tmIsZero_cost _).1 (by dsimp only; omega),
     le_trans (tmIsZero_cost _).2 (by dsimp only; omega)⟩
    (c₂ := 200) (s₂ := 50) (cT := 15 * 10 ^ 8) (cS := 31000)
    (by rw [boolBitEnc_len]; dsimp only; omega)
    (by rw [boolBitEnc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hD1L : (natEnc (s.1 + 1)).length ≤ (natEnc s.1).length + 1 := natEnc_length_succ_le s.1
  have hD1 := comp_ts_poly tmP3_1 (tmAddConst 1) s hP1
    ⟨le_trans (tmAddConst_cost 1 s.1).1 (by rw [natEnc_length_one]; omega),
     le_trans (tmAddConst_cost 1 s.1).2 (by rw [natEnc_length_one]; omega)⟩
    (c₂ := 400) (s₂ := 200) (cT := 1200) (cS := 400)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hR := pair_ts_poly tmP3_2 tmP3_3 s hP2 hP3 (cT := 700) (cS := 300)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hNxP := pair_ts_poly _ _ s hD1 hR (cT := 4500) (cS := 900)
    (by rw [nat2Enc_len]; dsimp only; omega)
    (by rw [nat2Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)
  have hNxL : (nat3Enc (s.1 + 1, (s.2.1, s.2.2))).length ≤ 2 * W + 6 := by
    rw [nat3Enc_len]; dsimp only; omega
  have hNext := comp_ts_poly _ (tmInl nat3Enc boolBitEnc) s hNxP
    ⟨le_trans (tmInl_timeOf_le _ _ _) (by omega), le_trans (tmInl_spaceOf_le _ _ _) (by omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 10000) (cS := 1100)
    (by rw [sumBitEnc_inl_len]; omega) (by rw [sumBitEnc_inl_len]; omega)
    (by norm_num) (by norm_num)
  have hCstF : (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr false)).timeOf s ≤
      50 * W ^ 2 + 50 ∧
      (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr false)).spaceOf s ≤
      50 * W + 50 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega,
     by rw [tm2Spec_const_spaceOf]; simp only [sumBitEnc_inr_len, boolBitEnc_len]; omega⟩
  have hInner := cond_ts_poly _ _ _ s hDiv0
    ⟨by split_ifs
        · exact le_trans hCstF.1 (by omega)
        · exact hNext.1,
     by split_ifs
        · exact le_trans hCstF.2 (by omega)
        · exact hNext.2⟩
    (c₂ := 10000) (s₂ := 1100) (cT := 31 * 10 ^ 8) (cS := 33000)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len, boolBitEnc_len] <;> omega)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len, boolBitEnc_len] <;> omega)
    (by norm_num) (by norm_num)
  have hCstT : (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr true)).timeOf s ≤
      31 * 10 ^ 8 * W ^ 2 + 31 * 10 ^ 8 ∧
      (TM2Spec.const nat3Enc (sumBitEnc nat3Enc boolBitEnc) (.inr true)).spaceOf s ≤
      33000 * W + 33000 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega,
     by rw [tm2Spec_const_spaceOf]; simp only [sumBitEnc_inr_len, boolBitEnc_len]; omega⟩
  exact cond_ts_poly _ _ _ s hStop
    ⟨by split_ifs
        · exact hCstT.1
        · exact hInner.1,
     by split_ifs
        · exact hCstT.2
        · exact hInner.2⟩
    (c₂ := 31 * 10 ^ 8) (s₂ := 33000) (cT := 7 * 10 ^ 9) (cS := 10 ^ 5)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len, boolBitEnc_len] <;> omega)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len, boolBitEnc_len] <;> omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmTrialStep

private def trialMaxW (s0 : ℕ × (ℕ × ℕ)) : ℕ :=
  max (natEnc s0.1).length ((natEnc s0.2.1).length + 1) +
    (natEnc s0.2.1).length + (natEnc s0.2.2).length + 1

private noncomputable def tmTrialLoop :
    TM2Spec nat3Enc boolBitEnc (fun s => trialDivLoop s.1 s.2.1 s.2.2) :=
  tmLoopSimple (fun s => trialDivLoop s.1 s.2.1 s.2.2) tmTrialStep
    (fun s0 s => s.2 = s0.2 ∧ s0.1 ≤ s.1 ∧ s.1 ≤ max s0.1 (s0.2.1 + 1) ∧
      trialDivLoop s.1 s.2.1 s.2.2 = trialDivLoop s0.1 s0.2.1 s0.2.2)
    (fun s => s.2.1 + 1 - s.1)
    (fun s0 => s0.2.1 + 2 - s0.1 + 1)
    (fun s0 => 15 * 10 ^ 9 * (trialMaxW s0) ^ 2 + 15 * 10 ^ 9)
    (fun s0 => 11 * 10 ^ 4 * trialMaxW s0 + 11 * 10 ^ 4)
    (fun _ => ⟨rfl, le_rfl, le_max_left _ _, rfl⟩)
    (fun s0 s ⟨h2, hlo, hhi, hfn⟩ => by
      dsimp only [trialStep]
      split_ifs with hlt hmod
      · rw [← hfn]; unfold trialDivLoop; simp [hlt]
      · rw [← hfn]; unfold trialDivLoop; simp [hlt, hmod]
      · refine ⟨⟨h2, by omega, by have := congrArg Prod.fst h2; omega, ?_⟩, by dsimp only; omega⟩
        rw [← hfn]; conv_rhs => unfold trialDivLoop
        simp [hlt, hmod])
    (fun _ => by omega)
    (fun s0 s ⟨h2, _, hhi, _⟩ => by
      have hs1L : (natEnc s.1).length ≤ max (natEnc s0.1).length ((natEnc s0.2.1).length + 1) := by
        rcases le_max_iff.mp hhi with h | h
        · exact le_trans (natEnc_length_mono h) (le_max_left _ _)
        · exact le_trans (natEnc_length_mono h)
            (le_trans (natEnc_length_succ_le s0.2.1) (le_max_right _ _))
      have hW : (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤
          trialMaxW s0 := by dsimp only [trialMaxW]; rw [h2]; omega
      have hW1 : 1 ≤ trialMaxW s0 := by dsimp only [trialMaxW]; omega
      have hWsq : trialMaxW s0 ≤ (trialMaxW s0) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
      have hC := le_trans (tmTrialStep_cost s).1
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)) le_rfl)
      have hL1 : (nat3Enc s).length ≤ 2 * trialMaxW s0 + 4 := by rw [nat3Enc_len]; omega
      have hL2 : Sum.elim (fun x' => (nat3Enc x').length) (fun y => (boolBitEnc y).length)
          (trialStep s) ≤ 2 * trialMaxW s0 + 6 := by
        dsimp only [trialStep]; split_ifs
        · simp only [Sum.elim_inr, boolBitEnc_len]; omega
        · simp only [Sum.elim_inr, boolBitEnc_len]; omega
        · simp only [Sum.elim_inl, nat3Enc_len]; have := natEnc_length_succ_le s.1; omega
      have hsmall : 4 * (2 * trialMaxW s0 + 4) + 4 * (2 * trialMaxW s0 + 6) + 12 ≤
          10 ^ 9 * (trialMaxW s0) ^ 2 + 10 ^ 9 := by omega
      have heq : 2 * (7 * 10 ^ 9 * (trialMaxW s0) ^ 2 + 7 * 10 ^ 9) +
          (10 ^ 9 * (trialMaxW s0) ^ 2 + 10 ^ 9) =
          15 * 10 ^ 9 * (trialMaxW s0) ^ 2 + 15 * 10 ^ 9 := by ring
      omega)
    (fun s0 s ⟨h2, _, hhi, _⟩ => by
      have hs1L : (natEnc s.1).length ≤ max (natEnc s0.1).length ((natEnc s0.2.1).length + 1) := by
        rcases le_max_iff.mp hhi with h | h
        · exact le_trans (natEnc_length_mono h) (le_max_left _ _)
        · exact le_trans (natEnc_length_mono h)
            (le_trans (natEnc_length_succ_le s0.2.1) (le_max_right _ _))
      have hW : (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤
          trialMaxW s0 := by dsimp only [trialMaxW]; rw [h2]; omega
      have hC := le_trans (tmTrialStep_cost s).2
        (Nat.add_le_add (Nat.mul_le_mul_left _ hW) le_rfl)
      have hL1 : (nat3Enc s).length ≤ 2 * trialMaxW s0 + 4 := by rw [nat3Enc_len]; omega
      have hL2 : Sum.elim (fun x' => (nat3Enc x').length) (fun y => (boolBitEnc y).length)
          (trialStep s) ≤ 2 * trialMaxW s0 + 6 := by
        dsimp only [trialStep]; split_ifs
        · simp only [Sum.elim_inr, boolBitEnc_len]; omega
        · simp only [Sum.elim_inr, boolBitEnc_len]; omega
        · simp only [Sum.elim_inl, nat3Enc_len]; have := natEnc_length_succ_le s.1; omega
      exact max_le (by omega) (max_le (by omega) (by omega)))

private lemma tmTrialLoop_init_cost (n : ℕ) :
    tmTrialLoop.timeOf (2, (Nat.sqrt n, n)) ≤
      3 * 10 ^ 11 * ((Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2) + 3 * 10 ^ 11 ∧
    tmTrialLoop.spaceOf (2, (Nat.sqrt n, n)) ≤
      5 * 10 ^ 5 * ((natEnc n).length + 1) + 5 * 10 ^ 5 := by
  set L := (natEnc n).length + 1
  set R := Nat.sqrt n + 1
  set X := R * L ^ 2
  have hL1 : 1 ≤ L := by omega
  have hR1 : 1 ≤ R := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLX : L ≤ X := le_trans hLsq (Nat.le_mul_of_pos_left (L ^ 2) hR1)
  have hSqLen : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.sqrt_le_self n)
  have h2Len : (natEnc 2).length = 2 := by decide
  dsimp only [tmTrialLoop]
  rw [tmLoopSimple_timeOf, tmLoopSimple_spaceOf]
  simp only [trialMaxW, nat3Enc_len, boolBitEnc_len, h2Len]
  have hM : max 2 ((natEnc (Nat.sqrt n)).length + 1) + (natEnc (Nat.sqrt n)).length +
      (natEnc n).length + 1 ≤ 4 * L := by dsimp only [L]; omega
  have hMsq : (max 2 ((natEnc (Nat.sqrt n)).length + 1) + (natEnc (Nat.sqrt n)).length +
      (natEnc n).length + 1) ^ 2 ≤ 16 * L ^ 2 := by
    have := Nat.pow_le_pow_left hM 2
    have he : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    omega
  have hIter : Nat.sqrt n + 2 - 2 + 1 = R := by dsimp only [R]; omega
  have hProd : R * (15 * 10 ^ 9 * (16 * L ^ 2) + 15 * 10 ^ 9) ≤ 255 * 10 ^ 9 * X := by
    have h1 : 15 * 10 ^ 9 * (16 * L ^ 2) + 15 * 10 ^ 9 ≤ 255 * 10 ^ 9 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    calc R * (15 * 10 ^ 9 * (16 * L ^ 2) + 15 * 10 ^ 9)
        ≤ R * (255 * 10 ^ 9 * L ^ 2) := Nat.mul_le_mul_left R h1
      _ = 255 * 10 ^ 9 * X := by dsimp only [X]; ring
  have hStepLe : (Nat.sqrt n + 2 - 2 + 1) * (15 * 10 ^ 9 *
      (max 2 ((natEnc (Nat.sqrt n)).length + 1) + (natEnc (Nat.sqrt n)).length +
        (natEnc n).length + 1) ^ 2 + 15 * 10 ^ 9) ≤ 255 * 10 ^ 9 * X := by
    rw [hIter]
    exact le_trans (Nat.mul_le_mul_left R
      (Nat.add_le_add (Nat.mul_le_mul_left _ hMsq) le_rfl)) hProd
  constructor
  · clear hProd
    have : 4 * (2 * 2 + 2 * (natEnc (Nat.sqrt n)).length + (natEnc n).length + 4) +
        4 * 1 + 14 ≤ 200 * X + 200 := by dsimp only [L] at hLX ⊢; omega
    omega
  · clear hProd hStepLe hMsq
    have hS1 : 11 * 10 ^ 4 * (max 2 ((natEnc (Nat.sqrt n)).length + 1) +
        (natEnc (Nat.sqrt n)).length + (natEnc n).length + 1) + 11 * 10 ^ 4 ≤
        44 * 10 ^ 4 * L + 11 * 10 ^ 4 := by
      have := Nat.mul_le_mul_left (11 * 10 ^ 4) hM
      have : 11 * 10 ^ 4 * (4 * L) = 44 * 10 ^ 4 * L := by ring
      omega
    dsimp only [L] at hS1 ⊢
    omega

attribute [irreducible] tmTrialLoop

noncomputable def tmIsPrimeTrial : TM2Spec natEnc boolBitEnc isPrimeTrial :=
  let mLt2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLt
  let mInit := TM2Spec.pair (TM2Spec.const natEnc natEnc 2)
    (TM2Spec.pair tmNatISqrt (TM2Spec.id natEnc))
  let m := TM2Spec.cond mLt2 (TM2Spec.const natEnc boolBitEnc false) (TM2Spec.comp mInit tmTrialLoop)
  m.weaken (fun n => by simp [isPrimeTrial]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmIsPrimeTrial_cost (n : ℕ) :
    tmIsPrimeTrial.timeOf n ≤
      2 * 10 ^ 12 * (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2 + 2 * 10 ^ 12 ∧
    tmIsPrimeTrial.spaceOf n ≤ 10 ^ 6 * ((natEnc n).length + 1) + 10 ^ 6 := by
  dsimp only [tmIsPrimeTrial, TM2Spec.weaken]
  set L := (natEnc n).length + 1
  set R := Nat.sqrt n + 1
  set X := R * L ^ 2
  have hL1 : 1 ≤ L := by omega
  have hR1 : 1 ≤ R := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLsqX : L ^ 2 ≤ X := Nat.le_mul_of_pos_left (L ^ 2) hR1
  have hLX : L ≤ X := le_trans hLsq hLsqX
  have hSqLen : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.sqrt_le_self n)
  have h2Len : (natEnc 2).length = 2 := by decide
  have hLtP := pair_ts_poly (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) n (X := X) (Y := L)
    ⟨by rw [tm2Spec_id_timeOf]; dsimp only [L] at hLX ⊢; omega,
     by rw [tm2Spec_id_spaceOf]; dsimp only [L]; omega⟩
    ⟨by rw [tm2Spec_const_timeOf]; dsimp only [L] at hLX ⊢; omega,
     by rw [tm2Spec_const_spaceOf, h2Len]; dsimp only [L]; omega⟩
    (c₁ := 10) (s₁ := 10) (c₂ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    (by rw [h2Len]; dsimp only [L] at hLX ⊢; omega) (by rw [h2Len]; dsimp only [L]; omega)
    (by norm_num) (by norm_num)
  have hLt2 := comp_ts_poly _ tmNatLt n hLtP
    ⟨le_trans (tmNatLt_timeOf_le _) (by dsimp only; rw [h2Len]; dsimp only [L] at hLX ⊢; omega),
     le_trans (tmNatLt_spaceOf_le _) (by dsimp only; rw [h2Len]; dsimp only [L]; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 1000) (cS := 400)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; rw [h2Len]; dsimp only [L] at hLX ⊢; omega)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; rw [h2Len]; dsimp only [L]; omega)
    (by norm_num) (by norm_num)
  have hSqrt : tmNatISqrt.timeOf n ≤ 15 * 10 ^ 7 * X + 15 * 10 ^ 7 ∧
      tmNatISqrt.spaceOf n ≤ 12000 * L + 12000 :=
    ⟨le_trans (tmNatISqrt_timeOf_le n)
      (Nat.add_le_add (Nat.mul_le_mul_left _ hLsqX) le_rfl),
     tmNatISqrt_spaceOf_le n⟩
  have hR2 := pair_ts_poly tmNatISqrt (TM2Spec.id natEnc) n hSqrt
    ⟨by rw [tm2Spec_id_timeOf]; dsimp only [L] at hLX ⊢; omega,
     by rw [tm2Spec_id_spaceOf]; dsimp only [L]; omega⟩
    (c₂ := 10) (s₂ := 10) (cT := 4 * 10 ^ 8) (cS := 13000)
    (by dsimp only [L] at hLX ⊢; omega) (by dsimp only [L]; omega) (by norm_num) (by norm_num)
  have hInit := pair_ts_poly (TM2Spec.const natEnc natEnc 2) _ n
    ⟨by rw [tm2Spec_const_timeOf]; dsimp only [L] at hLX ⊢; omega,
     by rw [tm2Spec_const_spaceOf, h2Len]; dsimp only [L]; omega⟩
    hR2 (c₁ := 10) (s₁ := 10) (cT := 10 ^ 9) (cS := 14000)
    (by rw [nat2Enc_len]; dsimp only; rw [h2Len]; dsimp only [L] at hLX ⊢; omega)
    (by rw [nat2Enc_len]; dsimp only; rw [h2Len]; dsimp only [L]; omega)
    (by norm_num) (by norm_num)
  have hLoop := tmTrialLoop_init_cost n
  have hMain := comp_ts_poly _ tmTrialLoop n hInit hLoop (cT := 7 * 10 ^ 11) (cS := 6 * 10 ^ 5)
    (by rw [nat3Enc_len, boolBitEnc_len]; dsimp only; rw [h2Len]; dsimp only [L] at hLX ⊢; omega)
    (by rw [nat3Enc_len, boolBitEnc_len]; dsimp only; rw [h2Len]; dsimp only [L]; omega)
    (by norm_num) (by norm_num)
  have hRes := cond_ts_poly _ (TM2Spec.const natEnc boolBitEnc false) _ n hLt2
    ⟨by split_ifs
        · rw [tm2Spec_const_timeOf]; dsimp only [L] at hLX ⊢; omega
        · exact hMain.1,
     by split_ifs
        · rw [tm2Spec_const_spaceOf, boolBitEnc_len]; dsimp only [L]; omega
        · exact hMain.2⟩
    (c₂ := 7 * 10 ^ 11) (s₂ := 6 * 10 ^ 5) (cT := 2 * 10 ^ 12) (cS := 10 ^ 6)
    (by rw [boolBitEnc_len]; dsimp only [L] at hLX ⊢; omega)
    (by rw [boolBitEnc_len]; dsimp only [L]; omega)
    (by norm_num) (by norm_num)
  exact ⟨by dsimp only [X, R, L] at hRes; rw [mul_assoc]; exact hRes.1, hRes.2⟩

attribute [irreducible] tmIsPrimeTrial

end PrimeDirichletTM2.TM2.ArithSubroutines
