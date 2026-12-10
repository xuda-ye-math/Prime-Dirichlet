import PrimeDirichletTM2.Model.Encodings
import PrimeDirichletTM2.BTNEngine.PolyTM2
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith

/-!
# 1-Pass `StackProg` Encoding Adapters (`EncodingAdaptersTM2`)

Linear-time, linear-space, `[irreducible]` `FinTM2` encoding bridges shared across
`PrimeDirichletTM2.AffineCounting`:

- `tmRawBitsToBoolListBit` & `tmBoolListBitToRaw`: raw `List Bool ↔ boolListBitEnc`.
- `tmDecodeRatEnc`: `Model.ratEnc q ↦ pairBitEnc intBitEnc natEnc (q.num, q.den)`.
- `tmDecodeBoolPairRaw`: `List (Bool × Bool) ↦ pairBitEnc id id (l.map fst, l.map snd)`.
- `tmDecodeBoolTripleRaw`: `List (Bool × Bool × Bool) ↦ pairBitEnc id (pairBitEnc id id) ...`.
- `tmOptionNatToEnc`: `pairBitEnc boolBitEnc natEnc ↦ Model.optionNatBitEnc`.
- `tmBoolNatPairToOpt`: `pairBitEnc boolBitEnc nat2Enc ↦ Model.optionNatPairEnc`.
-/

open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

private lemma boolListBitEnc_cons (b : Bool) (bs : List Bool) :
    boolListBitEnc (b :: bs) = [false, b, true, false] ++ boolListBitEnc bs := rfl

lemma boolListBitEnc_length_eq (l : List Bool) : (boolListBitEnc l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [boolListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
    change 2 * 1 + 2 + _ = _; omega

private lemma doubleBits_append' (l₁ l₂ : List Bool) :
    doubleBits (l₁ ++ l₂) = doubleBits l₁ ++ doubleBits l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

/-! ## Section 1: Raw `List Bool` ↔ `boolListBitEnc` -/

private inductive RawK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype RawK where elems := {.kIn, .kTmp, .kOut}; complete x := by cases x <;> simp
@[reducible] private def rawΓ : RawK → Type := fun _ => Bool
private abbrev Rawσ := Bool × Option Bool
private def rawSlTmp : Slot Rawσ Bool where
  get s := s.2; set s o := (s.1, o); get_set _ _ := rfl; set_set _ _ _ := rfl

private lemma raw_ws (s : Store rawΓ Rawσ) :
    storeWorkSpace RawK.kIn RawK.kOut s = (s.stk .kTmp).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : RawK => k ≠ RawK.kIn ∧ k ≠ RawK.kOut) = {.kTmp} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_singleton]

private def rawToListStepAct : Action rawΓ Rawσ :=
  .pop .kIn (fun _ o => match o with | none => (false, none) | some b => (true, some b))
    (.branch (fun v => v.1)
      (.push .kTmp (fun _ => false)
        (.push .kTmp (fun v => v.2.getD false)
          (.push .kTmp (fun _ => true)
            (.push .kTmp (fun _ => false) (.load (fun _ => (true, none)) .done)))))
      .done)

private def rawToListProg : Prog Unit rawΓ Rawσ :=
  .seq (.act (.load (fun _ => (true, none)) .done))
    (.seq (.loop (fun v => v.1) (.act rawToListStepAct))
          (transferMapStackProg .kTmp .kOut _root_.id rawSlTmp))

/-- 1-pass linear-time/space converter `raw List Bool → boolListBitEnc`. -/
noncomputable def tmRawBitsToBoolListBit :
    TM2Spec (fun l : List Bool => l) boolListBitEnc _root_.id :=
  TM2Spec.of_stackProg (K := RawK) (Γ := rawΓ) (σ := Rawσ) (P := Unit)
    (fun l => l) boolListBitEnc _root_.id .kIn .kOut (false, none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => rawToListProg) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩, trivial⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨trivial, trivial⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun l => 12 * l.length + 12) 0 (fun l => 4 * l.length) (fun l => by
      have hloop : ∀ (xs acc : List Bool),
          RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.loop (fun v => v.1) (.act rawToListStepAct))
            ⟨(true, none), fun k => match k with | .kIn => xs | .kTmp => acc | .kOut => []⟩
            (2 * xs.length + 3) 0 (acc.length + 4 * xs.length)
            ⟨(false, none), fun k => match k with
              | .kIn => [] | .kTmp => (boolListBitEnc xs).reverse ++ acc | .kOut => []⟩ := by
        intro xs; induction xs with
        | nil =>
          intro acc
          let s0 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          let s1 : Store rawΓ Rawσ := ⟨(false, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          have hact : rawToListStepAct.run s0 = s1 :=
            (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.act rawToListStepAct) s0 1 0 (acc.length + 0) s1 := by
            rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0]) (by rw [hact, raw_ws]; simp [s1])
          have r2 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.loop (fun v => v.1) (.act rawToListStepAct)) s1 1 0 (acc.length + 0) s1 :=
            (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [raw_ws]; simp [s1])
          simpa [s0, s1, boolListBitEnc, listBitEnc] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro acc
          let s0 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => b :: bs | .kTmp => acc | .kOut => []⟩
          let acc' : List Bool := false :: true :: b :: false :: acc
          let s1 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => bs | .kTmp => acc' | .kOut => []⟩
          have hact : rawToListStepAct.run s0 = s1 :=
            (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, acc', Function.update]⟩
          have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.act rawToListStepAct) s0 1 0 (acc.length + 4 * (bs.length + 1)) s1 := by
            rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0]) (by rw [hact, raw_ws]; simp [s1, acc']; omega)
          have r2 := (ih acc').mono (S' := acc.length + 4 * (bs.length + 1)) le_rfl le_rfl (by simp [acc']; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [boolListBitEnc_cons, acc', List.reverse_cons, List.append_assoc]⟩
      let s0 : Store rawΓ Rawσ := initStore RawK.kIn ((false, none) : Rawσ) (l.map (Equiv.refl Bool))
      let s1 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
      let s2 : Store rawΓ Rawσ := ⟨(false, none), fun k => match k with | .kIn => [] | .kTmp => (boolListBitEnc l).reverse | .kOut => []⟩
      have r0 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.act (.load (fun _ => (true, none)) .done)) s0 1 0 (4 * l.length) s1 := by
        have ha : (Action.load (Γ := rawΓ) (fun _ : Rawσ => (true, none)) .done).run s0 = s1 :=
          (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore]⟩
        rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0, initStore]) (by rw [ha, raw_ws]; simp [s1])
      have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (.loop (fun v => v.1) (.act rawToListStepAct)) s1 (2 * l.length + 3) 0 (4 * l.length) s2 := by
        simpa [s1, s2] using hloop l []
      have r2 : RunsWithin RawK.kIn RawK.kOut (fun _ => rawToListProg) (transferMapStackProg .kTmp .kOut _root_.id rawSlTmp)
          s2 (8 * l.length + 2) 0 (4 * l.length) (haltStore RawK.kOut (false, none) ((boolListBitEnc l).map (Equiv.refl Bool))) := by
        have hr := transferMapStackProg_spec (k₀ := RawK.kIn) (k₁ := RawK.kOut) (body := fun _ => rawToListProg)
          RawK.kTmp RawK.kOut (by decide) _root_.id rawSlTmp s2
        simp only [or_true, ↓reduceIte, add_zero, raw_ws, s2, List.length_reverse, boolListBitEnc_length_eq] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [Function.update]
      exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp))

lemma polyTM2_rawBitsToBoolListBit : PolyTM2 tmRawBitsToBoolListBit :=
  ⟨20, 1, fun l => by
    change 12 * l.length + 12 + 2 ≤ _ ∧ 4 * l.length + 0 + 1 + l.length + (boolListBitEnc l).length ≤ _
    dsimp only; rw [boolListBitEnc_length_eq, pow_one]; omega⟩
attribute [irreducible] tmRawBitsToBoolListBit

private def listToRawStepAct : Action rawΓ Rawσ :=
  .pop .kIn (fun _ o => match o with | none => (false, none) | some _ => (true, none))
    (.branch (fun v => v.1)
      (.pop .kIn (fun _ o => (true, o))
        (.pop .kIn (fun v _ => v)
          (.pop .kIn (fun v _ => v)
            (.push .kTmp (fun v => v.2.getD false) (.load (fun _ => (true, none)) .done)))))
      .done)

private def listToRawProg : Prog Unit rawΓ Rawσ :=
  .seq (.act (.load (fun _ => (true, none)) .done))
    (.seq (.loop (fun v => v.1) (.act listToRawStepAct))
          (transferMapStackProg .kTmp .kOut _root_.id rawSlTmp))

/-- 1-pass linear-time/space converter `boolListBitEnc → raw List Bool`. -/
noncomputable def tmBoolListBitToRaw :
    TM2Spec boolListBitEnc (fun l : List Bool => l) _root_.id :=
  TM2Spec.of_stackProg (K := RawK) (Γ := rawΓ) (σ := Rawσ) (P := Unit)
    boolListBitEnc (fun l => l) _root_.id .kIn .kOut (false, none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => listToRawProg) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, trivial⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun l => 4 * l.length + 12) 0 (fun l => l.length) (fun l => by
      have hloop : ∀ (xs acc : List Bool),
          RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.loop (fun v => v.1) (.act listToRawStepAct))
            ⟨(true, none), fun k => match k with | .kIn => boolListBitEnc xs | .kTmp => acc | .kOut => []⟩
            (2 * xs.length + 3) 0 (acc.length + xs.length)
            ⟨(false, none), fun k => match k with
              | .kIn => [] | .kTmp => xs.reverse ++ acc | .kOut => []⟩ := by
        intro xs; induction xs with
        | nil =>
          intro acc
          let s0 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          let s1 : Store rawΓ Rawσ := ⟨(false, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          have hact : listToRawStepAct.run s0 = s1 :=
            (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.act listToRawStepAct) s0 1 0 (acc.length + 0) s1 := by
            rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0]) (by rw [hact, raw_ws]; simp [s1])
          have r2 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.loop (fun v => v.1) (.act listToRawStepAct)) s1 1 0 (acc.length + 0) s1 :=
            (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [raw_ws]; simp [s1])
          simpa [s0, s1, boolListBitEnc, listBitEnc] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro acc
          let s0 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => false :: b :: true :: false :: boolListBitEnc bs | .kTmp => acc | .kOut => []⟩
          let s1 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => boolListBitEnc bs | .kTmp => b :: acc | .kOut => []⟩
          have hact : listToRawStepAct.run s0 = s1 :=
            (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
          have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.act listToRawStepAct) s0 1 0 (acc.length + (bs.length + 1)) s1 := by
            rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0]) (by rw [hact, raw_ws]; simp [s1])
          have r2 := (ih (b :: acc)).mono (S' := acc.length + (bs.length + 1)) le_rfl le_rfl (by simp; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [List.reverse_cons, List.append_assoc]⟩
      let s0 : Store rawΓ Rawσ := initStore RawK.kIn ((false, none) : Rawσ) ((boolListBitEnc l).map (Equiv.refl Bool))
      let s1 : Store rawΓ Rawσ := ⟨(true, none), fun k => match k with | .kIn => boolListBitEnc l | .kTmp => [] | .kOut => []⟩
      let s2 : Store rawΓ Rawσ := ⟨(false, none), fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => []⟩
      have r0 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.act (.load (fun _ => (true, none)) .done)) s0 1 0 l.length s1 := by
        have ha : (Action.load (Γ := rawΓ) (fun _ : Rawσ => (true, none)) .done).run s0 = s1 :=
          (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore]⟩
        rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [raw_ws]; simp [s0, initStore]) (by rw [ha, raw_ws]; simp [s1])
      have r1 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (.loop (fun v => v.1) (.act listToRawStepAct)) s1 (2 * l.length + 3) 0 l.length s2 := by
        simpa [s1, s2] using hloop l []
      have r2 : RunsWithin RawK.kIn RawK.kOut (fun _ => listToRawProg) (transferMapStackProg .kTmp .kOut _root_.id rawSlTmp)
          s2 (2 * l.length + 2) 0 l.length (haltStore RawK.kOut (false, none) (l.map (Equiv.refl Bool))) := by
        have hr := transferMapStackProg_spec (k₀ := RawK.kIn) (k₁ := RawK.kOut) (body := fun _ => listToRawProg)
          RawK.kTmp RawK.kOut (by decide) _root_.id rawSlTmp s2
        simp only [or_true, ↓reduceIte, add_zero, raw_ws, s2, List.length_reverse] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [Function.update]
      exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp))

lemma polyTM2_boolListBitToRaw : PolyTM2 tmBoolListBitToRaw :=
  ⟨20, 1, fun l => by
    change 4 * l.length + 12 + 2 ≤ _ ∧ l.length + 0 + 1 + (boolListBitEnc l).length + l.length ≤ _
    rw [boolListBitEnc_length_eq, pow_one]; omega⟩
attribute [irreducible] tmBoolListBitToRaw

/-! ## Section 2: 1-Pass `ratEnc` Decoder (`tmDecodeRatEnc`) -/

private inductive RatDecK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype RatDecK where elems := {.kIn, .kTmp, .kOut}; complete x := by cases x <;> simp
@[reducible] private def ratDecΓ : RatDecK → Type
  | .kIn => Option Bool | .kTmp => Bool | .kOut => Bool
private abbrev RatDecσ := Bool × Bool × Option (Option Bool)
private def ratDecSlTmp : Slot RatDecσ Bool where
  get s := match s.2.2 with | some (some b) => some b | _ => none
  set s o := (s.1, s.2.1, o.map some)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private lemma ratDec_ws (s : Store ratDecΓ RatDecσ) :
    storeWorkSpace RatDecK.kIn RatDecK.kOut s = (s.stk .kTmp).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : RatDecK => k ≠ RatDecK.kIn ∧ k ≠ RatDecK.kOut) = {.kTmp} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_singleton]

private def ratDecEmit : Bool → List (Option Bool) → List Bool
  | _, [] => []
  | false, some b :: rs => false :: b :: ratDecEmit false rs
  | false, none :: rs => true :: false :: ratDecEmit true rs
  | true, some b :: rs => b :: ratDecEmit true rs
  | true, none :: rs => ratDecEmit true rs

private lemma ratDecEmit_false_map_some (bs : List Bool) (rest : List (Option Bool)) :
    ratDecEmit false (bs.map some ++ rest) = doubleBits bs ++ ratDecEmit false rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ratDecEmit, doubleBits, ih]

private lemma ratDecEmit_true_map_some (bs : List Bool) :
    ratDecEmit true (bs.map some) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ratDecEmit, ih]

private lemma ratDecEmit_ratEnc (q : ℚ) :
    ratDecEmit false (ratEnc q) = pairBitEnc intBitEnc natEnc (q.num, q.den) := by
  unfold ratEnc
  rw [List.append_assoc, ratDecEmit_false_map_some]
  simp only [List.cons_append, List.nil_append, ratDecEmit, ratDecEmit_true_map_some, pairBitEnc, natEnc]
  simp [List.append_assoc]

private lemma ratDecEmit_len_le (ph : Bool) (l : List (Option Bool)) :
    (ratDecEmit ph l).length ≤ 2 * l.length := by
  induction l generalizing ph with
  | nil => simp [ratDecEmit]
  | cons o os ih =>
    cases ph <;> cases o <;> simp only [ratDecEmit, List.length_cons]
    · have := ih true; omega
    · have := ih false; omega
    · have := ih true; omega
    · have := ih true; omega

private def ratDecStepAct : Action ratDecΓ RatDecσ :=
  .pop .kIn (fun s o => match o with | none => (false, false, none) | some x => (true, s.2.1, some x))
    (.branch (fun v => v.1)
      (.branch (fun v => v.2.1)
        (.branch (fun v => (v.2.2.getD none).isSome)
          (.push .kTmp (fun v => (v.2.2.getD none).getD false) (.load (fun v => (true, v.2.1, none)) .done))
          (.load (fun v => (true, v.2.1, none)) .done))
        (.branch (fun v => (v.2.2.getD none).isSome)
          (.push .kTmp (fun _ => false)
            (.push .kTmp (fun v => (v.2.2.getD none).getD false) (.load (fun _ => (true, false, none)) .done)))
          (.push .kTmp (fun _ => true)
            (.push .kTmp (fun _ => false) (.load (fun _ => (true, true, none)) .done)))))
      .done)

private def ratDecProg : Prog Unit ratDecΓ RatDecσ :=
  .seq (.act (.load (fun _ => (true, false, none)) .done))
    (.seq (.loop (fun v => v.1) (.act ratDecStepAct))
          (transferMapStackProg .kTmp .kOut _root_.id ratDecSlTmp))

/-- 1-pass linear-time/space decoder `Model.ratEnc q ↦ pairBitEnc intBitEnc natEnc (q.num, q.den)`. -/
noncomputable def tmDecodeRatEnc :
    TM2Spec ratEnc (pairBitEnc intBitEnc natEnc) (fun q : ℚ => (q.num, q.den)) :=
  TM2Spec.of_stackProg (K := RatDecK) (Γ := ratDecΓ) (σ := RatDecσ) (P := Unit)
    ratEnc (pairBitEnc intBitEnc natEnc) (fun q => (q.num, q.den)) .kIn .kOut (false, false, none)
    (Equiv.refl (Option Bool)) (Equiv.refl Bool) (fun _ => ratDecProg) ()
    (fun _ => ⟨trivial, ⟨⟨⟨⟨⟨by decide, trivial⟩, trivial⟩,
      ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩, trivial⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun q => 8 * (ratEnc q).length + 12) 0 (fun q => 2 * (ratEnc q).length) (fun q => by
      have hloop : ∀ (l : List (Option Bool)) (ph : Bool) (acc : List Bool),
          RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.loop (fun v => v.1) (.act ratDecStepAct))
            ⟨(true, ph, none), fun k => match k with | .kIn => l | .kTmp => acc | .kOut => []⟩
            (2 * l.length + 3) 0 (acc.length + 2 * l.length)
            ⟨(false, false, none), fun k => match k with
              | .kIn => [] | .kTmp => (ratDecEmit ph l).reverse ++ acc | .kOut => []⟩ := by
        intro l; induction l with
        | nil =>
          intro ph acc
          let s0 : Store ratDecΓ RatDecσ := ⟨(true, ph, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          let s1 : Store ratDecΓ RatDecσ := ⟨(false, false, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
          have hact : ratDecStepAct.run s0 = s1 :=
            (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act ratDecStepAct) s0 1 0 (acc.length + 0) s1 := by
            rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0]) (by rw [hact, ratDec_ws]; simp [s1])
          have r2 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.loop (fun v => v.1) (.act ratDecStepAct)) s1 1 0 (acc.length + 0) s1 :=
            (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [ratDec_ws]; simp [s1])
          simpa [s0, s1, ratDecEmit] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons x xs ih =>
          intro ph acc
          let s0 : Store ratDecΓ RatDecσ := ⟨(true, ph, none), fun k => match k with | .kIn => x :: xs | .kTmp => acc | .kOut => []⟩
          cases ph with
          | false =>
            cases x with
            | none =>
              let s1 : Store ratDecΓ RatDecσ := ⟨(true, true, none), fun k => match k with | .kIn => xs | .kTmp => false :: true :: acc | .kOut => []⟩
              have hact : ratDecStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
              have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act ratDecStepAct) s0 1 0 (acc.length + 2 * (xs.length + 1)) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0]) (by rw [hact, ratDec_ws]; simp [s1]; omega)
              have r2 := (ih true (false :: true :: acc)).mono (S' := acc.length + 2 * (xs.length + 1)) le_rfl le_rfl (by simp; omega)
              refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
              refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratDecEmit, List.reverse_cons, List.append_assoc]⟩
            | some b =>
              let s1 : Store ratDecΓ RatDecσ := ⟨(true, false, none), fun k => match k with | .kIn => xs | .kTmp => b :: false :: acc | .kOut => []⟩
              have hact : ratDecStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
              have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act ratDecStepAct) s0 1 0 (acc.length + 2 * (xs.length + 1)) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0]) (by rw [hact, ratDec_ws]; simp [s1]; omega)
              have r2 := (ih false (b :: false :: acc)).mono (S' := acc.length + 2 * (xs.length + 1)) le_rfl le_rfl (by simp; omega)
              refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
              refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratDecEmit, List.reverse_cons, List.append_assoc]⟩
          | true =>
            cases x with
            | none =>
              let s1 : Store ratDecΓ RatDecσ := ⟨(true, true, none), fun k => match k with | .kIn => xs | .kTmp => acc | .kOut => []⟩
              have hact : ratDecStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
              have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act ratDecStepAct) s0 1 0 (acc.length + 2 * (xs.length + 1)) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0]) (by rw [hact, ratDec_ws]; simp [s1])
              have r2 := (ih true acc).mono (S' := acc.length + 2 * (xs.length + 1)) le_rfl le_rfl (by omega)
              refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
              refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratDecEmit]⟩
            | some b =>
              let s1 : Store ratDecΓ RatDecσ := ⟨(true, true, none), fun k => match k with | .kIn => xs | .kTmp => b :: acc | .kOut => []⟩
              have hact : ratDecStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
              have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act ratDecStepAct) s0 1 0 (acc.length + 2 * (xs.length + 1)) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0]) (by rw [hact, ratDec_ws]; simp [s1]; omega)
              have r2 := (ih true (b :: acc)).mono (S' := acc.length + 2 * (xs.length + 1)) le_rfl le_rfl (by simp; omega)
              refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
              refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratDecEmit, List.reverse_cons, List.append_assoc]⟩
      set lin := ratEnc q
      let s0 : Store ratDecΓ RatDecσ := initStore RatDecK.kIn ((false, false, none) : RatDecσ) (lin.map (Equiv.refl (Option Bool)))
      let s1 : Store ratDecΓ RatDecσ := ⟨(true, false, none), fun k => match k with | .kIn => lin | .kTmp => [] | .kOut => []⟩
      let s2 : Store ratDecΓ RatDecσ := ⟨(false, false, none), fun k => match k with | .kIn => [] | .kTmp => (ratDecEmit false lin).reverse | .kOut => []⟩
      have r0 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.act (.load (fun _ => (true, false, none)) .done)) s0 1 0 (2 * lin.length) s1 := by
        have ha : (Action.load (Γ := ratDecΓ) (fun _ : RatDecσ => (true, false, none)) .done).run s0 = s1 :=
          (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore]⟩
        rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [ratDec_ws]; simp [s0, initStore]) (by rw [ha, ratDec_ws]; simp [s1])
      have r1 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (.loop (fun v => v.1) (.act ratDecStepAct)) s1 (2 * lin.length + 3) 0 (2 * lin.length) s2 := by
        simpa [s1, s2] using hloop lin false []
      have r2 : RunsWithin RatDecK.kIn RatDecK.kOut (fun _ => ratDecProg) (transferMapStackProg .kTmp .kOut _root_.id ratDecSlTmp)
          s2 (4 * lin.length + 2) 0 (2 * lin.length) (haltStore RatDecK.kOut (false, false, none) ((pairBitEnc intBitEnc natEnc (q.num, q.den)).map (Equiv.refl Bool))) := by
        have hr := transferMapStackProg_spec (k₀ := RatDecK.kIn) (k₁ := RatDecK.kOut) (body := fun _ => ratDecProg)
          RatDecK.kTmp RatDecK.kOut (by decide) _root_.id ratDecSlTmp s2
        have hlen := ratDecEmit_len_le false lin
        simp only [or_true, ↓reduceIte, add_zero, ratDec_ws, s2, List.length_reverse] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [Function.update, lin, ratDecEmit_ratEnc]
      exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp))

lemma tmDecodeRatEnc_cost (q : ℚ) :
    tmDecodeRatEnc.timeOf q ≤ 8 * (ratEnc q).length + 14 ∧
    tmDecodeRatEnc.spaceOf q ≤ 6 * (ratEnc q).length + 4 := by
  have hlen : (pairBitEnc intBitEnc natEnc (q.num, q.den)).length ≤ 2 * (ratEnc q).length := by
    rw [← ratDecEmit_ratEnc]; exact ratDecEmit_len_le false (ratEnc q)
  change 8 * (ratEnc q).length + 12 + 2 ≤ _ ∧
    2 * (ratEnc q).length + 0 + 1 + (ratEnc q).length + (pairBitEnc intBitEnc natEnc (q.num, q.den)).length ≤ _
  omega
attribute [irreducible] tmDecodeRatEnc

/-! ## Section 3: 1-Pass `Bool × Bool` & `Bool × Bool × Bool` Unzips and Option Encoders -/

private inductive Unz2K | kIn | k1 | k2 | kOut deriving DecidableEq
private instance : Fintype Unz2K where elems := {.kIn, .k1, .k2, .kOut}; complete x := by cases x <;> simp
@[reducible] private def unz2Γ : Unz2K → Type
  | .kIn => Bool × Bool | _ => Bool
private abbrev Unz2σ := Bool × Bool × Bool

private lemma unz2_ws (s : Store unz2Γ Unz2σ) :
    storeWorkSpace Unz2K.kIn Unz2K.kOut s = (s.stk .k1).length + (s.stk .k2).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : Unz2K => k ≠ Unz2K.kIn ∧ k ≠ Unz2K.kOut) = {.k1, .k2} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]

private def u2SetT : Action unz2Γ Unz2σ := .load (fun _ => (true, false, false)) .done
private def u2UnzAct : Action unz2Γ Unz2σ :=
  .pop .kIn (fun _ o => match o with | none => (false, false, false) | some (a, b) => (true, a, b))
    (.branch (fun v => v.1) (.push .k1 (fun v => v.2.1) (.push .k2 (fun v => v.2.2) .done)) .done)
private def u2Em2Act : Action unz2Γ Unz2σ :=
  .pop .k2 (fun _ o => match o with | none => (false, false, false) | some b => (true, b, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) .done) .done)
private def u2SepAct : Action unz2Γ Unz2σ :=
  .push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done)
private def u2Em1Act : Action unz2Γ Unz2σ :=
  .pop .k1 (fun _ o => match o with | none => (false, false, false) | some b => (true, b, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) (.push .kOut (fun _ => false) .done)) .done)
private def u2Prog : Prog Unit unz2Γ Unz2σ :=
  .seq (.act u2SetT) (.seq (.loop (fun v => v.1) (.act u2UnzAct))
    (.seq (.act u2SetT) (.seq (.loop (fun v => v.1) (.act u2Em2Act))
      (.seq (.act u2SepAct) (.seq (.act u2SetT) (.loop (fun v => v.1) (.act u2Em1Act)))))))

/-- 1-pass linear-time/space unzipper `List (Bool × Bool) → pairBitEnc id id (l.map fst, l.map snd)`. -/
noncomputable def tmDecodeBoolPairRaw :
    TM2Spec (fun l : List (Bool × Bool) => l) (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l))
      (fun l => (l.map Prod.fst, l.map Prod.snd)) :=
  TM2Spec.of_stackProg (K := Unz2K) (Γ := unz2Γ) (σ := Unz2σ) (P := Unit)
    (fun l => l) (pairBitEnc id id) (fun l => (l.map Prod.fst, l.map Prod.snd))
    .kIn .kOut (false, false, false) (Equiv.refl (Bool × Bool)) (Equiv.refl Bool) (fun _ => u2Prog) ()
    (fun _ => by simp [u2Prog, Prog.noPush, Action.noPush, u2SetT, u2UnzAct, u2Em2Act, u2SepAct, u2Em1Act])
    (fun _ => by simp [u2Prog, Prog.noPop, Action.noPop, u2SetT, u2UnzAct, u2Em2Act, u2SepAct, u2Em1Act])
    (fun l => 8 * l.length + 20) 0 (fun l => 2 * l.length) (fun l => by
      have rUnz : ∀ (xs : List (Bool × Bool)) (b1 b2 : Bool) (a1 a2 : List Bool) (S : ℕ),
          a1.length + a2.length + 2 * xs.length ≤ S →
          RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2UnzAct))
            ⟨(true, b1, b2), fun k => match k with | .kIn => xs | .k1 => a1 | .k2 => a2 | .kOut => []⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false), fun k => match k with
              | .kIn => [] | .k1 => (xs.map Prod.fst).reverse ++ a1 | .k2 => (xs.map Prod.snd).reverse ++ a2 | .kOut => []⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 a1 a2 S hS
          let s0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => a1 | .k2 => a2 | .kOut => []⟩
          let s1 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => a1 | .k2 => a2 | .kOut => []⟩
          have ha : u2UnzAct.run s0 = s1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2UnzAct) s0 1 0 S s1 := by
            rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [unz2_ws]; simp [s0] at hS ⊢; omega) (by rw [ha, unz2_ws]; simp [s1] at hS ⊢; omega)
          have r2 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2UnzAct)) s1 1 0 S s1 :=
            (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [unz2_ws]; simp [s1] at hS ⊢; omega)
          simpa [s0, s1] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons p xs ih =>
          intro b1 b2 a1 a2 S hS; rcases p with ⟨x, y⟩
          let s0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => (x, y) :: xs | .k1 => a1 | .k2 => a2 | .kOut => []⟩
          let s1 : Store unz2Γ Unz2σ := ⟨(true, x, y), fun k => match k with | .kIn => xs | .k1 => x :: a1 | .k2 => y :: a2 | .kOut => []⟩
          have ha : u2UnzAct.run s0 = s1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0]⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2UnzAct) s0 1 0 S s1 := by
            rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [unz2_ws]; simp [s0] at hS ⊢; omega) (by rw [ha, unz2_ws]; simp [s1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih x y (x :: a1) (y :: a2) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩
      have rEm2 : ∀ (xs : List Bool) (b1 b2 : Bool) (s1 out : List Bool) (S : ℕ),
          s1.length + xs.length ≤ S →
          RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em2Act))
            ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => xs | .kOut => out⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .kOut => xs.reverse ++ out⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 s1 out S hS
          let u0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .kOut => out⟩
          let u1 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .kOut => out⟩
          have ha : u2Em2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2Em2Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz2_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz2_ws]; simp [u1] at hS ⊢; omega)
          have r2 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em2Act)) u1 1 0 S u1 :=
            (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [unz2_ws]; simp [u1] at hS ⊢; omega)
          simpa [u0, u1] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro b1 b2 s1 out S hS
          let u0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => b :: bs | .kOut => out⟩
          let u1 : Store unz2Γ Unz2σ := ⟨(true, b, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => bs | .kOut => b :: out⟩
          have ha : u2Em2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2Em2Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz2_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz2_ws]; simp [u1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih b false s1 (b :: out) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩
      have rEm1 : ∀ (xs : List Bool) (b1 b2 : Bool) (out : List Bool) (S : ℕ),
          xs.length ≤ S →
          RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em1Act))
            ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => xs | .k2 => [] | .kOut => out⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .kOut => doubleBits xs.reverse ++ out⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 out S hS
          let u0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .kOut => out⟩
          let u1 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .kOut => out⟩
          have ha : u2Em1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2Em1Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz2_ws]; simp [u0]) (by rw [ha, unz2_ws]; simp [u1])
          have r2 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em1Act)) u1 1 0 S u1 :=
            (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [unz2_ws]; simp [u1])
          simpa [u0, u1, doubleBits] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro b1 b2 out S hS
          let u0 : Store unz2Γ Unz2σ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .k1 => b :: bs | .k2 => [] | .kOut => out⟩
          let u1 : Store unz2Γ Unz2σ := ⟨(true, b, false), fun k => match k with | .kIn => [] | .k1 => bs | .k2 => [] | .kOut => false :: b :: out⟩
          have ha : u2Em1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
          have r1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2Em1Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz2_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz2_ws]; simp [u1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih b false (false :: b :: out) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [doubleBits_append', doubleBits]⟩
      set l1 := l.map Prod.fst; set l2 := l.map Prod.snd; set S := 2 * l.length
      let u0 : Store unz2Γ Unz2σ := initStore Unz2K.kIn ((false, false, false) : Unz2σ) (l.map (Equiv.refl (Bool × Bool)))
      let u1 : Store unz2Γ Unz2σ := ⟨(true, false, false), fun k => match k with | .kIn => l | .k1 => [] | .k2 => [] | .kOut => []⟩
      let u2 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .kOut => []⟩
      let u3 : Store unz2Γ Unz2σ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .kOut => []⟩
      let u4 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .kOut => l2⟩
      let u5 : Store unz2Γ Unz2σ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .kOut => true :: false :: l2⟩
      let u6 : Store unz2Γ Unz2σ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .kOut => true :: false :: l2⟩
      let u7 : Store unz2Γ Unz2σ := haltStore Unz2K.kOut ((false, false, false) : Unz2σ) ((pairBitEnc id id (l1, l2)).map (Equiv.refl Bool))
      have p0 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2SetT) u0 1 0 S u1 := by
        have h : u2SetT.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0, initStore]⟩
        rw [← h]; exact RunsWithin.act_le _ u0 (by rw [unz2_ws]; simp [u0, initStore]) (by rw [h, unz2_ws]; simp [u1])
      have p1 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2UnzAct)) u1 (2 * l.length + 3) 0 S u2 := by
        simpa [u1, u2, l1, l2] using rUnz l false false [] [] S (by simp [S])
      have p2 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2SetT) u2 1 0 S u3 := by
        have h : u2SetT.run u2 = u3 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
        rw [← h]; exact RunsWithin.act_le _ u2 (by rw [unz2_ws]; simp [u2, l1, l2, S]; omega) (by rw [h, unz2_ws]; simp [u3, l1, l2, S]; omega)
      have p3 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em2Act)) u3 (2 * l.length + 3) 0 S u4 := by
        simpa [u3, u4, l1, l2] using rEm2 l2.reverse false false l1.reverse [] S (by simp [l1, l2, S]; omega)
      have p4 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2SepAct) u4 1 0 S u5 := by
        have h : u2SepAct.run u4 = u5 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u4]⟩
        rw [← h]; exact RunsWithin.act_le _ u4 (by rw [unz2_ws]; simp [u4, l1, S]; omega) (by rw [h, unz2_ws]; simp [u5, l1, S]; omega)
      have p5 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.act u2SetT) u5 1 0 S u6 := by
        have h : u2SetT.run u5 = u6 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
        rw [← h]; exact RunsWithin.act_le _ u5 (by rw [unz2_ws]; simp [u5, l1, S]; omega) (by rw [h, unz2_ws]; simp [u6, l1, S]; omega)
      have p6 : RunsWithin Unz2K.kIn Unz2K.kOut (fun _ => u2Prog) (.loop (fun v => v.1) (.act u2Em1Act)) u6 (2 * l.length + 3) 0 S u7 := by
        refine runsWithin_congr_end (by simpa [u6, l1] using rEm1 l1.reverse false false (true :: false :: l2) S (by simp [l1, S]; omega)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [pairBitEnc, id_eq, l1, List.cons_append, List.nil_append, List.append_assoc]⟩
      exact (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq p6)))))).mono (by omega) (by simp) (by simp))

lemma tmDecodeBoolPairRaw_cost (l : List (Bool × Bool)) :
    tmDecodeBoolPairRaw.timeOf l ≤ 8 * l.length + 22 ∧
    tmDecodeBoolPairRaw.spaceOf l ≤ 6 * l.length + 4 := by
  change 8 * l.length + 20 + 2 ≤ _ ∧
    2 * l.length + 0 + 1 + l.length + (pairBitEnc id id (l.map Prod.fst, l.map Prod.snd)).length ≤ _
  rw [pairBitEnc_length]; simp; omega
attribute [irreducible] tmDecodeBoolPairRaw

private inductive Unz3K | kIn | k1 | k2 | k3 | kOut deriving DecidableEq
private instance : Fintype Unz3K where elems := {.kIn, .k1, .k2, .k3, .kOut}; complete x := by cases x <;> simp
@[reducible] private def unz3Γ : Unz3K → Type
  | .kIn => Bool × Bool × Bool | _ => Bool
private abbrev Unz3σ := Bool × Bool × Bool × Bool

private lemma unz3_ws (s : Store unz3Γ Unz3σ) :
    storeWorkSpace Unz3K.kIn Unz3K.kOut s =
      (s.stk .k1).length + (s.stk .k2).length + (s.stk .k3).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : Unz3K => k ≠ Unz3K.kIn ∧ k ≠ Unz3K.kOut) = {.k1, .k2, .k3} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega

private def u3SetT : Action unz3Γ Unz3σ := .load (fun _ => (true, false, false, false)) .done
private def u3UnzAct : Action unz3Γ Unz3σ :=
  .pop .kIn (fun _ o => match o with | none => (false, false, false, false) | some (a, b, c) => (true, a, b, c))
    (.branch (fun v => v.1)
      (.push .k1 (fun v => v.2.1) (.push .k2 (fun v => v.2.2.1) (.push .k3 (fun v => v.2.2.2) .done))) .done)
private def u3Em3Act : Action unz3Γ Unz3σ :=
  .pop .k3 (fun _ o => match o with | none => (false, false, false, false) | some b => (true, b, false, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) .done) .done)
private def u3SepAct : Action unz3Γ Unz3σ :=
  .push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done)
private def u3Em2Act : Action unz3Γ Unz3σ :=
  .pop .k2 (fun _ o => match o with | none => (false, false, false, false) | some b => (true, b, false, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) (.push .kOut (fun _ => false) .done)) .done)
private def u3Em1Act : Action unz3Γ Unz3σ :=
  .pop .k1 (fun _ o => match o with | none => (false, false, false, false) | some b => (true, b, false, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) (.push .kOut (fun _ => false) .done)) .done)
private def u3Prog : Prog Unit unz3Γ Unz3σ :=
  .seq (.act u3SetT) (.seq (.loop (fun v => v.1) (.act u3UnzAct))
    (.seq (.act u3SetT) (.seq (.loop (fun v => v.1) (.act u3Em3Act))
      (.seq (.act u3SepAct) (.seq (.act u3SetT) (.seq (.loop (fun v => v.1) (.act u3Em2Act))
        (.seq (.act u3SepAct) (.seq (.act u3SetT) (.loop (fun v => v.1) (.act u3Em1Act))))))))))

/-- 1-pass linear-time/space unzipper for `List (Bool × Bool × Bool)` into
`pairBitEnc id (pairBitEnc id id)` (used to decode `Model.encodePiAPInput`). -/
noncomputable def tmDecodeBoolTripleRaw :
    TM2Spec (fun l : List (Bool × Bool × Bool) => l)
      (pairBitEnc (fun l : List Bool => l) (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l)))
      (fun l => (l.map Prod.fst, (l.map (fun t => t.2.1), l.map (fun t => t.2.2)))) :=
  TM2Spec.of_stackProg (K := Unz3K) (Γ := unz3Γ) (σ := Unz3σ) (P := Unit)
    (fun l => l) (pairBitEnc id (pairBitEnc id id))
    (fun l => (l.map Prod.fst, (l.map (fun t => t.2.1), l.map (fun t => t.2.2))))
    .kIn .kOut (false, false, false, false) (Equiv.refl (Bool × Bool × Bool)) (Equiv.refl Bool) (fun _ => u3Prog) ()
    (fun _ => by simp [u3Prog, Prog.noPush, Action.noPush, u3SetT, u3UnzAct, u3Em3Act, u3SepAct, u3Em2Act, u3Em1Act])
    (fun _ => by simp [u3Prog, Prog.noPop, Action.noPop, u3SetT, u3UnzAct, u3Em3Act, u3SepAct, u3Em2Act, u3Em1Act])
    (fun l => 10 * l.length + 28) 0 (fun l => 3 * l.length) (fun l => by
      have rUnz : ∀ (xs : List (Bool × Bool × Bool)) (b1 b2 b3 : Bool) (a1 a2 a3 : List Bool) (S : ℕ),
          a1.length + a2.length + a3.length + 3 * xs.length ≤ S →
          RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3UnzAct))
            ⟨(true, b1, b2, b3), fun k => match k with | .kIn => xs | .k1 => a1 | .k2 => a2 | .k3 => a3 | .kOut => []⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false, false), fun k => match k with
              | .kIn => [] | .k1 => (xs.map Prod.fst).reverse ++ a1
              | .k2 => (xs.map (fun t => t.2.1)).reverse ++ a2
              | .k3 => (xs.map (fun t => t.2.2)).reverse ++ a3 | .kOut => []⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 b3 a1 a2 a3 S hS
          let s0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => a1 | .k2 => a2 | .k3 => a3 | .kOut => []⟩
          let s1 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => a1 | .k2 => a2 | .k3 => a3 | .kOut => []⟩
          have ha : u3UnzAct.run s0 = s1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3UnzAct) s0 1 0 S s1 := by
            rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [unz3_ws]; simp [s0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [s1] at hS ⊢; omega)
          have r2 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3UnzAct)) s1 1 0 S s1 :=
            (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [unz3_ws]; simp [s1] at hS ⊢; omega)
          simpa [s0, s1] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons p xs ih =>
          intro b1 b2 b3 a1 a2 a3 S hS; rcases p with ⟨x, y, z⟩
          let s0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => (x, y, z) :: xs | .k1 => a1 | .k2 => a2 | .k3 => a3 | .kOut => []⟩
          let s1 : Store unz3Γ Unz3σ := ⟨(true, x, y, z), fun k => match k with | .kIn => xs | .k1 => x :: a1 | .k2 => y :: a2 | .k3 => z :: a3 | .kOut => []⟩
          have ha : u3UnzAct.run s0 = s1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0]⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3UnzAct) s0 1 0 S s1 := by
            rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [unz3_ws]; simp [s0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [s1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih x y z (x :: a1) (y :: a2) (z :: a3) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩
      have rEm3 : ∀ (xs : List Bool) (b1 b2 b3 : Bool) (s1 s2 out : List Bool) (S : ℕ),
          s1.length + s2.length + xs.length ≤ S →
          RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em3Act))
            ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => xs | .kOut => out⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => [] | .kOut => xs.reverse ++ out⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 b3 s1 s2 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => [] | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => [] | .kOut => out⟩
          have ha : u3Em3Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em3Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [u1] at hS ⊢; omega)
          have r2 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em3Act)) u1 1 0 S u1 :=
            (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [unz3_ws]; simp [u1] at hS ⊢; omega)
          simpa [u0, u1] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro b1 b2 b3 s1 s2 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => b :: bs | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(true, b, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => s2 | .k3 => bs | .kOut => b :: out⟩
          have ha : u3Em3Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em3Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [u1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih b false false s1 s2 (b :: out) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩
      have rEm2 : ∀ (xs : List Bool) (b1 b2 b3 : Bool) (s1 out : List Bool) (S : ℕ),
          s1.length + xs.length ≤ S →
          RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em2Act))
            ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => xs | .k3 => [] | .kOut => out⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .k3 => [] | .kOut => doubleBits xs.reverse ++ out⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 b3 s1 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .k3 => [] | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => [] | .k3 => [] | .kOut => out⟩
          have ha : u3Em2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em2Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [u1] at hS ⊢; omega)
          have r2 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em2Act)) u1 1 0 S u1 :=
            (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [unz3_ws]; simp [u1] at hS ⊢; omega)
          simpa [u0, u1, doubleBits] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro b1 b2 b3 s1 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => b :: bs | .k3 => [] | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(true, b, false, false), fun k => match k with | .kIn => [] | .k1 => s1 | .k2 => bs | .k3 => [] | .kOut => false :: b :: out⟩
          have ha : u3Em2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em2Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [u1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih b false false s1 (false :: b :: out) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [doubleBits_append', doubleBits]⟩
      have rEm1 : ∀ (xs : List Bool) (b1 b2 b3 : Bool) (out : List Bool) (S : ℕ),
          xs.length ≤ S →
          RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em1Act))
            ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => xs | .k2 => [] | .k3 => [] | .kOut => out⟩
            (2 * xs.length + 3) 0 S
            ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .k3 => [] | .kOut => doubleBits xs.reverse ++ out⟩ := by
        intro xs; induction xs with
        | nil =>
          intro b1 b2 b3 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .k3 => [] | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => [] | .k2 => [] | .k3 => [] | .kOut => out⟩
          have ha : u3Em1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em1Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0]) (by rw [ha, unz3_ws]; simp [u1])
          have r2 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em1Act)) u1 1 0 S u1 :=
            (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [unz3_ws]; simp [u1])
          simpa [u0, u1, doubleBits] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
        | cons b bs ih =>
          intro b1 b2 b3 out S hS
          let u0 : Store unz3Γ Unz3σ := ⟨(true, b1, b2, b3), fun k => match k with | .kIn => [] | .k1 => b :: bs | .k2 => [] | .k3 => [] | .kOut => out⟩
          let u1 : Store unz3Γ Unz3σ := ⟨(true, b, false, false), fun k => match k with | .kIn => [] | .k1 => bs | .k2 => [] | .k3 => [] | .kOut => false :: b :: out⟩
          have ha : u3Em1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
          have r1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3Em1Act) u0 1 0 S u1 := by
            rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, unz3_ws]; simp [u1] at hS ⊢; omega)
          refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 (ih b false false (false :: b :: out) S (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [doubleBits_append', doubleBits]⟩
      set l1 := l.map Prod.fst; set l2 := l.map (fun t => t.2.1); set l3 := l.map (fun t => t.2.2); set S := 3 * l.length
      let u0 : Store unz3Γ Unz3σ := initStore Unz3K.kIn ((false, false, false, false) : Unz3σ) (l.map (Equiv.refl (Bool × Bool × Bool)))
      let u1 : Store unz3Γ Unz3σ := ⟨(true, false, false, false), fun k => match k with | .kIn => l | .k1 => [] | .k2 => [] | .k3 => [] | .kOut => []⟩
      let u2 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .k3 => l3.reverse | .kOut => []⟩
      let u3 : Store unz3Γ Unz3σ := ⟨(true, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .k3 => l3.reverse | .kOut => []⟩
      let u4 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .k3 => [] | .kOut => l3⟩
      let u5 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .k3 => [] | .kOut => true :: false :: l3⟩
      let u6 : Store unz3Γ Unz3σ := ⟨(true, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => l2.reverse | .k3 => [] | .kOut => true :: false :: l3⟩
      let o23 : List Bool := doubleBits l2 ++ true :: false :: l3
      let u7 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .k3 => [] | .kOut => o23⟩
      let u8 : Store unz3Γ Unz3σ := ⟨(false, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .k3 => [] | .kOut => true :: false :: o23⟩
      let u9 : Store unz3Γ Unz3σ := ⟨(true, false, false, false), fun k => match k with | .kIn => [] | .k1 => l1.reverse | .k2 => [] | .k3 => [] | .kOut => true :: false :: o23⟩
      let u10 : Store unz3Γ Unz3σ := haltStore Unz3K.kOut ((false, false, false, false) : Unz3σ) ((pairBitEnc id (pairBitEnc id id) (l1, (l2, l3))).map (Equiv.refl Bool))
      have p0 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SetT) u0 1 0 S u1 := by
        have h : u3SetT.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0, initStore]⟩
        rw [← h]; exact RunsWithin.act_le _ u0 (by rw [unz3_ws]; simp [u0, initStore]) (by rw [h, unz3_ws]; simp [u1])
      have p1 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3UnzAct)) u1 (2 * l.length + 3) 0 S u2 := by
        simpa [u1, u2, l1, l2, l3] using rUnz l false false false [] [] [] S (by simp [S])
      have p2 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SetT) u2 1 0 S u3 := by
        have h : u3SetT.run u2 = u3 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
        rw [← h]; exact RunsWithin.act_le _ u2 (by rw [unz3_ws]; simp [u2, l1, l2, l3, S]; omega) (by rw [h, unz3_ws]; simp [u3, l1, l2, l3, S]; omega)
      have p3 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em3Act)) u3 (2 * l.length + 3) 0 S u4 := by
        simpa [u3, u4, l1, l2, l3] using rEm3 l3.reverse false false false l1.reverse l2.reverse [] S (by simp [l1, l2, l3, S]; omega)
      have p4 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SepAct) u4 1 0 S u5 := by
        have h : u3SepAct.run u4 = u5 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u4]⟩
        rw [← h]; exact RunsWithin.act_le _ u4 (by rw [unz3_ws]; simp [u4, l1, l2, S]; omega) (by rw [h, unz3_ws]; simp [u5, l1, l2, S]; omega)
      have p5 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SetT) u5 1 0 S u6 := by
        have h : u3SetT.run u5 = u6 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
        rw [← h]; exact RunsWithin.act_le _ u5 (by rw [unz3_ws]; simp [u5, l1, l2, S]; omega) (by rw [h, unz3_ws]; simp [u6, l1, l2, S]; omega)
      have p6 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em2Act)) u6 (2 * l.length + 3) 0 S u7 := by
        simpa [u6, u7, o23, l1, l2] using rEm2 l2.reverse false false false l1.reverse (true :: false :: l3) S (by simp [l1, l2, S]; omega)
      have p7 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SepAct) u7 1 0 S u8 := by
        have h : u3SepAct.run u7 = u8 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u7]⟩
        rw [← h]; exact RunsWithin.act_le _ u7 (by rw [unz3_ws]; simp [u7, l1, S]; omega) (by rw [h, unz3_ws]; simp [u8, l1, S]; omega)
      have p8 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.act u3SetT) u8 1 0 S u9 := by
        have h : u3SetT.run u8 = u9 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
        rw [← h]; exact RunsWithin.act_le _ u8 (by rw [unz3_ws]; simp [u8, l1, S]; omega) (by rw [h, unz3_ws]; simp [u9, l1, S]; omega)
      have p9 : RunsWithin Unz3K.kIn Unz3K.kOut (fun _ => u3Prog) (.loop (fun v => v.1) (.act u3Em1Act)) u9 (2 * l.length + 3) 0 S u10 := by
        refine runsWithin_congr_end (by simpa [u9, l1] using rEm1 l1.reverse false false false (true :: false :: o23) S (by simp [l1, S]; omega)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [o23, pairBitEnc, id_eq, l1, List.cons_append, List.nil_append, List.append_assoc]⟩
      exact (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq (p8.seq p9))))))))).mono (by omega) (by simp) (by simp))

lemma tmDecodeBoolTripleRaw_cost (l : List (Bool × Bool × Bool)) :
    tmDecodeBoolTripleRaw.timeOf l ≤ 10 * l.length + 30 ∧
    tmDecodeBoolTripleRaw.spaceOf l ≤ 10 * l.length + 8 := by
  change 10 * l.length + 28 + 2 ≤ _ ∧
    3 * l.length + 0 + 1 + l.length + (pairBitEnc id (pairBitEnc id id) _).length ≤ _
  rw [pairBitEnc_length, pairBitEnc_length]; simp; omega
attribute [irreducible] tmDecodeBoolTripleRaw

/-- Linear-time/space encoder `(isSome, n) ↦ optionNatBitEnc (if isSome then some n else none)`. -/
noncomputable def tmOptionNatToEnc :
    TM2Spec (pairBitEnc boolBitEnc natEnc) optionNatBitEnc (fun p : Bool × ℕ => if p.1 then some p.2 else none) :=
  let mSome := TM2Spec.comp (TM2Spec.snd boolBitEnc natEnc)
    (tmPrependBit true natEnc optionNatBitEnc some (fun _ => rfl))
  TM2Spec.cond (TM2Spec.fst boolBitEnc natEnc) mSome
    (TM2Spec.const (pairBitEnc boolBitEnc natEnc) optionNatBitEnc none)

lemma polyTM2_optionNatToEnc : PolyTM2 tmOptionNatToEnc := by
  have hPrep : PolyTM2 (tmPrependBit true natEnc optionNatBitEnc some (fun _ => rfl)) :=
    ⟨12, 1, fun n => by
      change 4 * (natEnc n).length + 5 + 2 ≤ _ ∧ (natEnc n).length + 0 + 1 + (natEnc n).length + (true :: natEnc n).length ≤ _
      simp only [List.length_cons, pow_one]; omega⟩
  exact (PolyTM2.fst _ _).cond ((PolyTM2.snd _ _).comp hPrep) (PolyTM2.const _ _ none)
attribute [irreducible] tmOptionNatToEnc

private inductive OptPairK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype OptPairK where elems := {.kIn, .kTmp, .kOut}; complete x := by cases x <;> simp
@[reducible] private def optPairΓ : OptPairK → Type
  | .kIn => Bool | .kTmp => Option Bool | .kOut => Option Bool
private abbrev OptPairσ := Fin 3 × Option Bool × Option (Option Bool)
private def optPairSlTmp : Slot OptPairσ (Option Bool) where
  get s := s.2.2; set s o := (s.1, s.2.1, o); get_set _ _ := rfl; set_set _ _ _ := rfl
private def optPairSlIn : Slot OptPairσ Bool where
  get s := s.2.1; set s o := (s.1, o, s.2.2); get_set _ _ := rfl; set_set _ _ _ := rfl

private lemma optPair_ws (s : Store optPairΓ OptPairσ) :
    storeWorkSpace OptPairK.kIn OptPairK.kOut s = (s.stk .kTmp).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : OptPairK => k ≠ OptPairK.kIn ∧ k ≠ OptPairK.kOut) = {.kTmp} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_singleton]

private def optPairHdrAct : Action optPairΓ OptPairσ :=
  .pop .kIn (fun s _ => s)
    (.pop .kIn (fun _ o => (if o.getD false then 1 else 0, none, none))
      (.pop .kIn (fun s _ => s)
        (.pop .kIn (fun s _ => s)
          (.branch (fun v => decide (v.1.val = 1))
            (.push .kTmp (fun _ => some true) .done) .done))))

private def optPairPh1Act : Action optPairΓ OptPairσ :=
  .pop .kIn (fun s o => (s.1, o, none))
    (.branch (fun v => v.2.1.getD true)
      (.pop .kIn (fun _ _ => (2, none, none)) (.push .kTmp (fun _ => none) .done))
      (.pop .kIn (fun _ o => (1, o, none))
        (.push .kTmp (fun v => some (v.2.1.getD false)) (.load (fun _ => (1, none, none)) .done))))

private def optPairPh2Act : Action optPairΓ OptPairσ :=
  .pop .kIn (fun _ o => match o with | none => (0, none, none) | some b => (2, some b, none))
    (.branch (fun v => decide (v.1.val = 2))
      (.push .kTmp (fun v => some (v.2.1.getD false)) (.load (fun _ => (2, none, none)) .done))
      .done)

private def optPairProg : Prog Unit optPairΓ OptPairσ :=
  .seq (.act optPairHdrAct)
    (.cond (fun v => decide (v.1.val = 1))
      (.seq (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act))
        (.seq (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act))
              (transferMapStackProg .kTmp .kOut _root_.id optPairSlTmp)))
      (clearStackProg .kIn optPairSlIn))

/-- 1-pass linear-time/space converter `pairBitEnc boolBitEnc nat2Enc → Model.optionNatPairEnc`. -/
noncomputable def tmBoolNatPairToOpt :
    TM2Spec (pairBitEnc boolBitEnc nat2Enc) optionNatPairEnc
      (fun p : Bool × (ℕ × ℕ) => if p.1 then some p.2 else none) :=
  TM2Spec.of_stackProg (K := OptPairK) (Γ := optPairΓ) (σ := OptPairσ) (P := Unit)
    (pairBitEnc boolBitEnc nat2Enc) optionNatPairEnc (fun p => if p.1 then some p.2 else none)
    .kIn .kOut (0, none, none) (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => optPairProg) ()
    (fun _ => by
      simp [optPairProg, Prog.noPush, Action.noPush, optPairHdrAct, optPairPh1Act, optPairPh2Act,
        transferMapStackProg_noPush, clearStackProg_noPush])
    (fun _ => by
      simp [optPairProg, Prog.noPop, Action.noPop, optPairHdrAct, optPairPh1Act, optPairPh2Act,
        transferMapStackProg_noPop, clearStackProg_noPop])
    (fun p => 6 * (pairBitEnc boolBitEnc nat2Enc p).length + 16) 0
    (fun p => (pairBitEnc boolBitEnc nat2Enc p).length) (fun p => by
      rcases p with ⟨flag, n1, n2⟩
      set l1 := natEnc n1; set l2 := natEnc n2
      set lin := pairBitEnc boolBitEnc nat2Enc (flag, (n1, n2))
      have hlin : lin = false :: flag :: true :: false :: (doubleBits l1 ++ true :: false :: l2) := by
        simp [lin, pairBitEnc, boolBitEnc, nat2Enc, doubleBits, l1, l2, List.append_assoc]
      have hlen : lin.length = 2 * l1.length + l2.length + 6 := by
        rw [hlin]; simp [doubleBits_length]; omega
      let s0 : Store optPairΓ OptPairσ := initStore OptPairK.kIn ((0, none, none) : OptPairσ) (lin.map (Equiv.refl Bool))
      cases flag with
      | false =>
        let s1 : Store optPairΓ OptPairσ := ⟨(0, none, none), fun k => match k with | .kIn => doubleBits l1 ++ true :: false :: l2 | _ => []⟩
        have ha : optPairHdrAct.run s0 = s1 :=
          (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore, hlin]⟩
        have r0 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairHdrAct) s0 1 0 lin.length s1 := by
          rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [optPair_ws]; simp [s0, initStore]) (by rw [ha, optPair_ws]; simp [s1])
        have r1 := clearStackProg_spec (k₀ := OptPairK.kIn) (k₁ := OptPairK.kOut) (body := fun _ => optPairProg)
          OptPairK.kIn optPairSlIn s1
        have r1' : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (clearStackProg .kIn optPairSlIn)
            s1 (2 * lin.length + 2) 0 lin.length (haltStore OptPairK.kOut (0, none, none) ([] : List (Option Bool))) := by
          rw [optPair_ws] at r1
          refine runsWithin_congr_end (r1.mono (by simp [s1, doubleBits_length, hlen]; omega) le_rfl (by simp [s1])) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s1]⟩
        have rc : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg)
            (.cond (fun v => decide (v.1.val = 1))
              (.seq (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act))
                (.seq (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act))
                      (transferMapStackProg .kTmp .kOut _root_.id optPairSlTmp)))
              (clearStackProg .kIn optPairSlIn))
            s1 (2 * lin.length + 3) 0 lin.length
            (haltStore OptPairK.kOut (0, none, none) ([] : List (Option Bool))) :=
          RunsWithin.cond_false (f := fun v : OptPairσ => decide (v.1.val = 1)) rfl r1'
        exact (r0.seq rc).mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | true =>
        have hph1 : ∀ (xs acc : List Bool) (accO : List (Option Bool)),
            accO.length + xs.length + 1 ≤ lin.length →
            RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act))
              ⟨(1, none, none), fun k => match k with | .kIn => doubleBits xs ++ true :: false :: acc | .kTmp => accO | .kOut => []⟩
              (2 * xs.length + 3) 0 lin.length
              ⟨(2, none, none), fun k => match k with | .kIn => acc | .kTmp => none :: (xs.map some).reverse ++ accO | .kOut => []⟩ := by
          intro xs; induction xs with
          | nil =>
            intro acc accO hS
            let u0 : Store optPairΓ OptPairσ := ⟨(1, none, none), fun k => match k with | .kIn => true :: false :: acc | .kTmp => accO | .kOut => []⟩
            let u1 : Store optPairΓ OptPairσ := ⟨(2, none, none), fun k => match k with | .kIn => acc | .kTmp => none :: accO | .kOut => []⟩
            have ha : optPairPh1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
            have r1 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairPh1Act) u0 1 0 lin.length u1 := by
              rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [optPair_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, optPair_ws]; simp [u1] at hS ⊢; omega)
            have r2 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act)) u1 1 0 lin.length u1 :=
              (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [optPair_ws]; simp [u1] at hS ⊢; omega)
            simpa [u0, u1, doubleBits] using (RunsWithin.loop_true (f := fun v : OptPairσ => decide (v.1.val = 1)) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
          | cons b bs ih =>
            intro acc accO hS
            let u0 : Store optPairΓ OptPairσ := ⟨(1, none, none), fun k => match k with | .kIn => false :: b :: doubleBits bs ++ true :: false :: acc | .kTmp => accO | .kOut => []⟩
            let u1 : Store optPairΓ OptPairσ := ⟨(1, none, none), fun k => match k with | .kIn => doubleBits bs ++ true :: false :: acc | .kTmp => some b :: accO | .kOut => []⟩
            have ha : optPairPh1Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
            have r1 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairPh1Act) u0 1 0 lin.length u1 := by
              rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [optPair_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, optPair_ws]; simp [u1] at hS ⊢; omega)
            refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v : OptPairσ => decide (v.1.val = 1)) rfl r1 (ih acc (some b :: accO) (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
            refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [List.reverse_cons, List.append_assoc]⟩
        have hph2 : ∀ (xs : List Bool) (accO : List (Option Bool)),
            accO.length + xs.length ≤ lin.length →
            RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act))
              ⟨(2, none, none), fun k => match k with | .kIn => xs | .kTmp => accO | .kOut => []⟩
              (2 * xs.length + 3) 0 lin.length
              ⟨(0, none, none), fun k => match k with | .kIn => [] | .kTmp => (xs.map some).reverse ++ accO | .kOut => []⟩ := by
          intro xs; induction xs with
          | nil =>
            intro accO hS
            let u0 : Store optPairΓ OptPairσ := ⟨(2, none, none), fun k => match k with | .kIn => [] | .kTmp => accO | .kOut => []⟩
            let u1 : Store optPairΓ OptPairσ := ⟨(0, none, none), fun k => match k with | .kIn => [] | .kTmp => accO | .kOut => []⟩
            have ha : optPairPh2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
            have r1 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairPh2Act) u0 1 0 lin.length u1 := by
              rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [optPair_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, optPair_ws]; simp [u1] at hS ⊢; omega)
            have r2 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act)) u1 1 0 lin.length u1 :=
              (RunsWithin.loop_false (s := u1) rfl).mono le_rfl le_rfl (by rw [optPair_ws]; simp [u1] at hS ⊢; omega)
            simpa [u0, u1] using (RunsWithin.loop_true (f := fun v : OptPairσ => decide (v.1.val = 2)) rfl r1 r2).mono (T' := 3) (by omega) le_rfl (max_le le_rfl le_rfl)
          | cons b bs ih =>
            intro accO hS
            let u0 : Store optPairΓ OptPairσ := ⟨(2, none, none), fun k => match k with | .kIn => b :: bs | .kTmp => accO | .kOut => []⟩
            let u1 : Store optPairΓ OptPairσ := ⟨(2, none, none), fun k => match k with | .kIn => bs | .kTmp => some b :: accO | .kOut => []⟩
            have ha : optPairPh2Act.run u0 = u1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0]⟩
            have r1 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairPh2Act) u0 1 0 lin.length u1 := by
              rw [← ha]; exact RunsWithin.act_le _ u0 (by rw [optPair_ws]; simp [u0] at hS ⊢; omega) (by rw [ha, optPair_ws]; simp [u1] at hS ⊢; omega)
            refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v : OptPairσ => decide (v.1.val = 2)) rfl r1 (ih (some b :: accO) (by simp at hS ⊢; omega))).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
            refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [List.reverse_cons, List.append_assoc]⟩
        let s1 : Store optPairΓ OptPairσ := ⟨(1, none, none), fun k => match k with | .kIn => doubleBits l1 ++ true :: false :: l2 | .kTmp => [some true] | .kOut => []⟩
        let s2 : Store optPairΓ OptPairσ := ⟨(2, none, none), fun k => match k with | .kIn => l2 | .kTmp => none :: (l1.map some).reverse ++ [some true] | .kOut => []⟩
        let s3 : Store optPairΓ OptPairσ := ⟨(0, none, none), fun k => match k with | .kIn => [] | .kTmp => (l2.map some).reverse ++ none :: (l1.map some).reverse ++ [some true] | .kOut => []⟩
        have ha : optPairHdrAct.run s0 = s1 := (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore, hlin]⟩
        have r0 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.act optPairHdrAct) s0 1 0 lin.length s1 := by
          rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [optPair_ws]; simp [s0, initStore]) (by rw [ha, optPair_ws]; simp [s1, hlen])
        have r1 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act))
            s1 (2 * l1.length + 3) 0 lin.length s2 := by
          simpa [s1, s2] using hph1 l1 l2 [some true] (by simp [hlen]; omega)
        have r2 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act))
            s2 (2 * l2.length + 3) 0 lin.length s3 := by
          simpa [s2, s3, List.append_assoc] using hph2 l2 (none :: (l1.map some).reverse ++ [some true]) (by simp [hlen]; omega)
        have r3 : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg) (transferMapStackProg .kTmp .kOut _root_.id optPairSlTmp)
            s3 (2 * (l1.length + l2.length + 2) + 2) 0 lin.length
            (haltStore OptPairK.kOut (0, none, none) ((optionNatPairEnc (some (n1, n2))).map (Equiv.refl (Option Bool)))) := by
          have hr := transferMapStackProg_spec (k₀ := OptPairK.kIn) (k₁ := OptPairK.kOut) (body := fun _ => optPairProg)
            OptPairK.kTmp OptPairK.kOut (by decide) _root_.id optPairSlTmp s3
          have hlen3 : (s3.stk .kTmp).length = l1.length + l2.length + 2 := by simp [s3]; omega
          simp only [or_true, ↓reduceIte, add_zero, optPair_ws, hlen3] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [s3, optionNatPairEnc, natPairEnc, l1, l2, natEnc, List.reverse_append, List.append_assoc]
        have rc : RunsWithin OptPairK.kIn OptPairK.kOut (fun _ => optPairProg)
            (.cond (fun v => decide (v.1.val = 1))
              (.seq (.loop (fun v => decide (v.1.val = 1)) (.act optPairPh1Act))
                (.seq (.loop (fun v => decide (v.1.val = 2)) (.act optPairPh2Act))
                      (transferMapStackProg .kTmp .kOut _root_.id optPairSlTmp)))
              (clearStackProg .kIn optPairSlIn))
            s1 (2 * l1.length + 3 + (2 * l2.length + 3 + (2 * (l1.length + l2.length + 2) + 2)) + 1) 0 lin.length
            (haltStore OptPairK.kOut (0, none, none) ((optionNatPairEnc (some (n1, n2))).map (Equiv.refl (Option Bool)))) :=
          RunsWithin.cond_true (f := fun v : OptPairσ => decide (v.1.val = 1)) rfl
            ((r1.seq (r2.seq r3)).mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl)) (max_le le_rfl (max_le le_rfl le_rfl)))
        exact (r0.seq rc).mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl))

lemma tmBoolNatPairToOpt_cost (p : Bool × (ℕ × ℕ)) :
    tmBoolNatPairToOpt.timeOf p ≤ 6 * (pairBitEnc boolBitEnc nat2Enc p).length + 18 ∧
    tmBoolNatPairToOpt.spaceOf p ≤ 3 * (pairBitEnc boolBitEnc nat2Enc p).length + 4 := by
  have hout : (optionNatPairEnc (if p.1 then some p.2 else none)).length ≤ (pairBitEnc boolBitEnc nat2Enc p).length := by
    cases p.1
    · simp [optionNatPairEnc]
    · simp only [↓reduceIte, optionNatPairEnc, natPairEnc, pairBitEnc_length, boolBitEnc,
        List.length_cons, List.length_append, List.length_map, natEnc]
      omega
  change 6 * (pairBitEnc boolBitEnc nat2Enc p).length + 16 + 2 ≤ _ ∧
    (pairBitEnc boolBitEnc nat2Enc p).length + 0 + 1 + (pairBitEnc boolBitEnc nat2Enc p).length +
      (optionNatPairEnc (if p.1 then some p.2 else none)).length ≤ _
  omega
attribute [irreducible] tmBoolNatPairToOpt

end PrimeDirichletTM2.TM2.AffineCounting
