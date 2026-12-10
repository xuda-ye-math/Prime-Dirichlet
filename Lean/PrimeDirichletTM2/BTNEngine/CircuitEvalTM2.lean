import PrimeDirichletTM2.BTNEngine.CircuitNormalizeTM2
import PrimeDirichletTM2.BTNEngine.GateEvalTM2
import PrimeDirichletTM2.BTNMath.CircuitIRHelpers
import PrimeDirichletTM2.StackMachine.SpacePreservingEmbed
import PrimeDirichletTM2.Model.Oracles

/-!
# Universal `CircuitDesc` `FinTM2` Oracle Adapter (`CircuitEvalTM2`)

Bridges any polynomial-time `CircuitDesc` family constructor `M_circ : TM2Spec eInst circuitDescEnc circFam`
into `Model.UniformPolyTimeBTNFamTM2` and `Model.BTNOracleTM2`:

1. **`tmParseTensorQuery`**: 1-pass `StackProg` parsing `Model.encodeTensorQuery (eInst a) isRight v y`
   into `pairBitEnc eInst (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))` in linear time & space.
2. **`tm2SpecToStrictIO_perInstance`**: wraps any `TM2Spec` into a genuine `TM2ComputableAux` with
   `Model.TM2IODiscipline` and exact per-instance `TM2OutputsInTimeSpace` bounds.
3. **`tmAdjFromCircuit` & `tmEvalTensorFromCircuit`**: compiled `FinTM2` adjacency-list and local
   tensor evaluators (left vertices = wire equality `allEqualTensor`, right vertices = `evalGate`).
4. **`btnFam_of_circuitFamily` & `contractCircuitFamilyTM2`**: universal adapter converting any
   covered (`AllWiresUsed`), nonempty, polynomial-vertex, linear-edge, linear-precision `CircuitDesc`
   family into a `TM2Spec eInst natEnc (fun a => (circFam a).evalWireSum.val)` with `TM2IODiscipline`,
   subexponential bit time `A_t * (size a)^d_t * 2^(c_t * size a / √(log (size a)))`, and
   `poly(size a)` working space via `Model.BTNOracleTM2` + `TM2Spec.of_perInstanceOutputs`.
-/

open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.StackProg
open PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: 1-Pass `StackProg` Tensor Query Parser (`tmParseTensorQuery`) -/

private inductive QParseK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype QParseK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def qParseΓ : QParseK → Type
  | .kIn => Option Bool
  | .kTmp => Bool
  | .kOut => Bool

private abbrev QParseσ := Fin 4 × Option (Option Bool) × Option Bool

private def qParseSlTmp : Slot QParseσ Bool where
  get s := s.2.2
  set s o := (s.1, s.2.1, o)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def qParseNextPhase (ph : Fin 4) : Fin 4 :=
  if ph.val = 0 then 1 else if ph.val = 1 then 2 else 3

private def qParsePushAct : Action qParseΓ QParseσ :=
  .pop .kIn (fun s o => (s.1, o, s.2.2))
    (.branch (fun s => (s.2.1.getD none).isSome)
      (.branch (fun s => decide (s.1.val = 3))
        (.push .kTmp (fun _ => false)
          (.push .kTmp (fun s => (s.2.1.getD none).getD false)
            (.push .kTmp (fun _ => true)
              (.push .kTmp (fun _ => false)
                (.load (fun s => (s.1, none, none)) .done)))))
        (.push .kTmp (fun _ => false)
          (.push .kTmp (fun s => (s.2.1.getD none).getD false)
            (.load (fun s => (s.1, none, none)) .done))))
      (.push .kTmp (fun _ => true)
        (.push .kTmp (fun _ => false)
          (.load (fun s => (qParseNextPhase s.1, none, none)) .done))))

private lemma qParsePushAct_noPush : qParsePushAct.noPush .kIn :=
  ⟨⟨⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
    ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
   ⟨by decide, ⟨by decide, trivial⟩⟩⟩

private lemma qParsePushAct_noPop : qParsePushAct.noPop .kOut :=
  ⟨by decide, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private def qParseEmit : Fin 4 → List (Option Bool) → List Bool
  | _, [] => []
  | ph, none :: rest => [true, false] ++ qParseEmit (qParseNextPhase ph) rest
  | ph, some b :: rest =>
    (if ph.val = 3 then [false, b, true, false] else [false, b]) ++ qParseEmit ph rest

private lemma qParseEmit_append (ph : Fin 4) (l1 l2 : List (Option Bool))
    (h1 : ∀ x ∈ l1, x.isSome = true) :
    qParseEmit ph (l1 ++ l2) = qParseEmit ph l1 ++ qParseEmit ph l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => have := h1 none (List.mem_cons_self ..); simp at this
    | some b =>
      simp only [List.cons_append, qParseEmit, List.append_assoc]
      rw [ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))]

private lemma qParseEmit_map_some_lt3 (ph : Fin 4) (hph : ph.val ≠ 3) (bs : List Bool) :
    qParseEmit ph (bs.map some) = doubleBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [qParseEmit, hph, doubleBits, ih]

private lemma qParseEmit_map_some_eq3 (bs : List Bool) :
    qParseEmit 3 (bs.map some) = boolListBitEnc bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [qParseEmit, boolListBitEnc, listBitEnc, boolBitEnc, doubleBits, ih]

private lemma qParseEmit_query (inst : List Bool) (isRight : Bool) (v : ℕ) (y : List Bool) :
    qParseEmit 0 (Model.encodeTensorQuery inst isRight v y) =
      pairBitEnc _root_.id (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))
        (inst, (isRight, (v, y))) := by
  unfold Model.encodeTensorQuery
  simp only [List.append_assoc]
  rw [qParseEmit_append 0 (inst.map some) _ (by intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; rfl)]
  rw [qParseEmit_map_some_lt3 0 (by decide)]
  simp only [List.cons_append, List.nil_append, qParseEmit, qParseNextPhase, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.reduceEqDiff]
  rw [qParseEmit_append 2 ((encodingNatBool.encode v).map some) _
    (by intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; rfl)]
  rw [qParseEmit_map_some_lt3 2 (by decide)]
  simp only [List.cons_append, List.nil_append, qParseEmit, qParseNextPhase,
    show (2 : Fin 4).val = 2 from rfl, Nat.reduceEqDiff, ↓reduceIte]
  rw [qParseEmit_map_some_eq3]
  simp only [pairBitEnc, id_eq, boolBitEnc, natEnc, doubleBits, List.cons_append, List.nil_append, List.append_assoc]

private lemma qParseEmit_len_le (ph : Fin 4) (l : List (Option Bool)) :
    (qParseEmit ph l).length ≤ 4 * l.length := by
  induction l generalizing ph with
  | nil => simp [qParseEmit]
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [qParseEmit, List.length_append, List.length_cons, List.length_nil]
      have := ih (qParseNextPhase ph); omega
    | some b =>
      simp only [qParseEmit, List.length_append, List.length_cons]
      have := ih ph; split_ifs <;> simp <;> omega

abbrev TensorQuery (α : Type) := α × (Bool × (ℕ × List Bool))

abbrev tensorQueryInEnc {α : Type} (eInst : α → List Bool) : TensorQuery α → List (Option Bool) :=
  fun q => Model.encodeTensorQuery (eInst q.1) q.2.1 q.2.2.1 q.2.2.2

abbrev tensorQueryOutEnc {α : Type} (eInst : α → List Bool) : TensorQuery α → List Bool :=
  pairBitEnc eInst (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))

/-- 1-pass linear-time, linear-space `FinTM2` parser decoding `Model.encodeTensorQuery` into
`pairBitEnc eInst (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))`. -/
noncomputable def tmParseTensorQuery {α : Type} (eInst : α → List Bool) :
    TM2Spec (tensorQueryInEnc eInst) (tensorQueryOutEnc eInst) _root_.id :=
  let peekIn : Action qParseΓ QParseσ := .peek .kIn (fun s o => (s.1, o, s.2.2)) .done
  let resetReg : Action qParseΓ QParseσ := .load (fun _ => ((0 : Fin 4), none, none)) .done
  let initProg : Prog Unit qParseΓ QParseσ :=
    .seq (.act peekIn)
      (.seq (.loop (fun s => s.2.1.isSome) (.seq (.act qParsePushAct) (.act peekIn)))
        (.seq (.act resetReg) (transferMapStackProg .kTmp .kOut _root_.id qParseSlTmp)))
  TM2Spec.of_stackProg (K := QParseK) (Γ := qParseΓ) (σ := QParseσ) (P := Unit)
    (tensorQueryInEnc eInst) (tensorQueryOutEnc eInst) _root_.id
    QParseK.kIn QParseK.kOut ((0 : Fin 4), none, none)
    (Equiv.refl (Option Bool)) (Equiv.refl Bool) (fun _ => initProg) ()
    (fun _ => ⟨trivial, ⟨⟨qParsePushAct_noPush, trivial⟩,
      ⟨trivial, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨qParsePushAct_noPop, trivial⟩,
      ⟨trivial, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun q => 14 * (tensorQueryInEnc eInst q).length + 12) 0
    (fun q => 4 * (tensorQueryInEnc eInst q).length + 4)
    (fun q => by
      have hws : ∀ s : Store qParseΓ QParseσ, storeWorkSpace QParseK.kIn QParseK.kOut s = (s.stk .kTmp).length := by
        intro s; unfold storeWorkSpace
        have hfilt : (Finset.univ.filter (fun k : QParseK => k ≠ .kIn ∧ k ≠ .kOut)) = {.kTmp} := by
          ext k; cases k <;> simp
        rw [hfilt, Finset.sum_singleton]
      have hloop : ∀ (l : List (Option Bool)) (ph : Fin 4) (acc : List Bool),
          ∃ ph' : Fin 4,
            RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg)
              (.loop (fun s => s.2.1.isSome) (.seq (.act qParsePushAct) (.act peekIn)))
              ⟨(ph, l.head?, none), fun k => match k with | .kIn => l | .kTmp => acc | .kOut => []⟩
              (4 * l.length + 1) 0 (acc.length + 4 * l.length)
              ⟨(ph', none, none), fun k => match k with
                | .kIn => [] | .kTmp => (qParseEmit ph l).reverse ++ acc | .kOut => []⟩ := by
        intro l; induction l with
        | nil =>
          intro ph acc
          refine ⟨ph, ?_⟩
          have hr := RunsWithin.loop_false (k₀ := QParseK.kIn) (k₁ := QParseK.kOut) (body := fun _ => initProg)
            (f := fun s => s.2.1.isSome) (p := .seq (.act qParsePushAct) (.act peekIn))
            (s := ⟨(ph, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩) rfl
          simpa [hws, qParseEmit] using hr
        | cons x xs ih =>
          intro ph acc
          let s0 : Store qParseΓ QParseσ :=
            ⟨(ph, some x, none), fun k => match k with | .kIn => x :: xs | .kTmp => acc | .kOut => []⟩
          cases x with
          | none =>
            let s1 : Store qParseΓ QParseσ :=
              ⟨(qParseNextPhase ph, none, none), fun k => match k with
                | .kIn => xs | .kTmp => false :: true :: acc | .kOut => []⟩
            let s2 : Store qParseΓ QParseσ :=
              ⟨(qParseNextPhase ph, xs.head?, none), fun k => match k with
                | .kIn => xs | .kTmp => false :: true :: acc | .kOut => []⟩
            have hact1 : qParsePushAct.run s0 = s1 := by
              refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
              funext k; cases k <;> simp [s0, Function.update]
            have hact2 : peekIn.run s1 = s2 := by
              refine (Store.mk.injEq ..).mpr ⟨by cases xs <;> rfl, ?_⟩
              funext k; cases k <;> rfl
            have r1 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act qParsePushAct)
                s0 1 0 (acc.length + 4 * (xs.length + 1)) s1 := by
              rw [← hact1]; exact RunsWithin.act_le _ s0 (by simp [hws, s0]) (by rw [hact1]; simp [hws, s1]; omega)
            have r2 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act peekIn)
                s1 1 0 (acc.length + 4 * (xs.length + 1)) s2 := by
              rw [← hact2]; exact RunsWithin.act_le _ s1 (by simp [hws, s1]; omega) (by rw [hact2]; simp [hws, s2]; omega)
            rcases ih (qParseNextPhase ph) (false :: true :: acc) with ⟨ph', rtail⟩
            refine ⟨ph', ?_⟩
            have hrun := RunsWithin.loop_true (f := fun s => s.2.1.isSome) (rfl : s0.var.2.1.isSome = true)
              (r1.seq r2) (rtail.mono (S' := acc.length + 4 * (xs.length + 1)) le_rfl le_rfl (by simp only [List.length_cons]; omega))
            refine runsWithin_congr_end (hrun.mono (by simp only [List.length_cons]; omega) le_rfl (by simp)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [qParseEmit, List.reverse_cons, List.append_assoc]
          | some b =>
            by_cases hph : ph.val = 3
            · let acc' : List Bool := false :: true :: b :: false :: acc
              let s1 : Store qParseΓ QParseσ :=
                ⟨(ph, none, none), fun k => match k with | .kIn => xs | .kTmp => acc' | .kOut => []⟩
              let s2 : Store qParseΓ QParseσ :=
                ⟨(ph, xs.head?, none), fun k => match k with | .kIn => xs | .kTmp => acc' | .kOut => []⟩
              have hdec : decide (ph.val = 3) = true := decide_eq_true hph
              have hact1 : qParsePushAct.run s0 = s1 := by
                dsimp only [s0, s1, acc', qParsePushAct, Action.run]
                simp only [hdec, ↓reduceIte]
                refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
                funext k; cases k <;> simp [Function.update]
              have hact2 : peekIn.run s1 = s2 := by
                refine (Store.mk.injEq ..).mpr ⟨by cases xs <;> rfl, ?_⟩
                funext k; cases k <;> rfl
              have r1 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act qParsePushAct)
                  s0 1 0 (acc.length + 4 * (xs.length + 1)) s1 := by
                rw [← hact1]; exact RunsWithin.act_le _ s0 (by simp [hws, s0]) (by rw [hact1]; simp [hws, s1, acc']; omega)
              have r2 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act peekIn)
                  s1 1 0 (acc.length + 4 * (xs.length + 1)) s2 := by
                rw [← hact2]; exact RunsWithin.act_le _ s1 (by simp [hws, s1, acc']; omega) (by rw [hact2]; simp [hws, s2, acc']; omega)
              rcases ih ph acc' with ⟨ph', rtail⟩
              refine ⟨ph', ?_⟩
              have hrun := RunsWithin.loop_true (f := fun s => s.2.1.isSome) (rfl : s0.var.2.1.isSome = true)
                (r1.seq r2) (rtail.mono (S' := acc.length + 4 * (xs.length + 1)) le_rfl le_rfl (by simp only [acc', List.length_cons]; omega))
              refine runsWithin_congr_end (hrun.mono (by simp only [List.length_cons]; omega) le_rfl (by simp)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
              funext k; cases k <;> simp [qParseEmit, hph, acc', List.reverse_cons, List.append_assoc]
            · let acc' : List Bool := b :: false :: acc
              let s1 : Store qParseΓ QParseσ :=
                ⟨(ph, none, none), fun k => match k with | .kIn => xs | .kTmp => acc' | .kOut => []⟩
              let s2 : Store qParseΓ QParseσ :=
                ⟨(ph, xs.head?, none), fun k => match k with | .kIn => xs | .kTmp => acc' | .kOut => []⟩
              have hdec : decide (ph.val = 3) = false := decide_eq_false hph
              have hact1 : qParsePushAct.run s0 = s1 := by
                dsimp only [s0, s1, acc', qParsePushAct, Action.run]
                simp only [hdec, Bool.false_eq_true, ↓reduceIte]
                refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
                funext k; cases k <;> simp [Function.update]
              have hact2 : peekIn.run s1 = s2 := by
                refine (Store.mk.injEq ..).mpr ⟨by cases xs <;> rfl, ?_⟩
                funext k; cases k <;> rfl
              have r1 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act qParsePushAct)
                  s0 1 0 (acc.length + 4 * (xs.length + 1)) s1 := by
                rw [← hact1]; exact RunsWithin.act_le _ s0 (by simp [hws, s0]) (by rw [hact1]; simp [hws, s1, acc']; omega)
              have r2 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act peekIn)
                  s1 1 0 (acc.length + 4 * (xs.length + 1)) s2 := by
                rw [← hact2]; exact RunsWithin.act_le _ s1 (by simp [hws, s1, acc']; omega) (by rw [hact2]; simp [hws, s2, acc']; omega)
              rcases ih ph acc' with ⟨ph', rtail⟩
              refine ⟨ph', ?_⟩
              have hrun := RunsWithin.loop_true (f := fun s => s.2.1.isSome) (rfl : s0.var.2.1.isSome = true)
                (r1.seq r2) (rtail.mono (S' := acc.length + 4 * (xs.length + 1)) le_rfl le_rfl (by simp only [acc', List.length_cons]; omega))
              refine runsWithin_congr_end (hrun.mono (by simp only [List.length_cons]; omega) le_rfl (by simp)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
              funext k; cases k <;> simp [qParseEmit, hph, acc', List.reverse_cons, List.append_assoc]
      set lin := tensorQueryInEnc eInst q
      let s0 : Store qParseΓ QParseσ := initStore QParseK.kIn (((0 : Fin 4), none, none) : QParseσ) lin
      let s1 : Store qParseΓ QParseσ :=
        ⟨((0 : Fin 4), lin.head?, none), fun k => match k with | .kIn => lin | .kTmp => [] | .kOut => []⟩
      have hact0 : peekIn.run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [s0, initStore], ?_⟩
        funext k; cases k <;> simp [s0, initStore]
      have r0 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act peekIn) s0 1 0 (4 * lin.length + 4) s1 := by
        rw [← hact0]; exact RunsWithin.act_le _ s0 (by simp [hws, s0, initStore]) (by rw [hact0]; simp [hws, s1])
      rcases hloop lin 0 [] with ⟨ph', r1⟩
      let s2 : Store qParseΓ QParseσ :=
        ⟨(ph', none, none), fun k => match k with | .kIn => [] | .kTmp => (qParseEmit 0 lin).reverse | .kOut => []⟩
      let s3 : Store qParseΓ QParseσ :=
        ⟨((0 : Fin 4), none, none), fun k => match k with | .kIn => [] | .kTmp => (qParseEmit 0 lin).reverse | .kOut => []⟩
      have r1' : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg)
          (.loop (fun s => s.2.1.isSome) (.seq (.act qParsePushAct) (.act peekIn)))
          s1 (4 * lin.length + 1) 0 (4 * lin.length + 4) s2 := by
        refine runsWithin_congr_end (r1.mono (S' := 4 * lin.length + 4) le_rfl le_rfl (by simp)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp
      have hres : resetReg.run s2 = s3 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
      have hqlen := qParseEmit_len_le 0 lin
      have r2 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg) (.act resetReg) s2 1 0 (4 * lin.length + 4) s3 := by
        rw [← hres]; exact RunsWithin.act_le _ s2 (by simp [hws, s2]; omega) (by rw [hres]; simp [hws, s3]; omega)
      have r3 : RunsWithin QParseK.kIn QParseK.kOut (fun _ => initProg)
          (transferMapStackProg .kTmp .kOut _root_.id qParseSlTmp) s3 (8 * lin.length + 2) 0 (4 * lin.length + 4)
          (haltStore QParseK.kOut ((0 : Fin 4), none, none) (tensorQueryOutEnc eInst q)) := by
        have hr := transferMapStackProg_spec (k₀ := QParseK.kIn) (k₁ := QParseK.kOut) (body := fun _ => initProg)
          QParseK.kTmp QParseK.kOut (by decide) _root_.id qParseSlTmp s3
        simp only [or_true, ↓reduceIte, add_zero, hws, s3, List.length_reverse] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        have hq := qParseEmit_query (eInst q.1) q.2.1 q.2.2.1 q.2.2.2
        funext k; cases k <;> simp [Function.update, lin, tensorQueryInEnc, tensorQueryOutEnc, hq]
        rfl
      have h1 : lin.map (Equiv.refl (Option Bool)) = lin := by simp
      have h2 : (tensorQueryOutEnc eInst (_root_.id q)).map (Equiv.refl Bool) = tensorQueryOutEnc eInst q := by simp
      rw [h1, h2]
      exact (r0.seq (r1'.seq (r2.seq r3))).mono (by omega) (by simp) (by simp))

lemma tmParseTensorQuery_timeOf_le {α : Type} (eInst : α → List Bool) (q : TensorQuery α) :
    (tmParseTensorQuery eInst).timeOf q ≤ 14 * (tensorQueryInEnc eInst q).length + 16 := by
  change 14 * (tensorQueryInEnc eInst q).length + 12 + 2 ≤ _; omega

lemma tmParseTensorQuery_spaceOf_le {α : Type} (eInst : α → List Bool) (q : TensorQuery α) :
    (tmParseTensorQuery eInst).spaceOf q ≤
      5 * (tensorQueryInEnc eInst q).length + (tensorQueryOutEnc eInst q).length + 6 := by
  change 4 * (tensorQueryInEnc eInst q).length + 4 + 0 + 1 +
    (tensorQueryInEnc eInst q).length + (tensorQueryOutEnc eInst q).length ≤ _
  omega

attribute [irreducible] tmParseTensorQuery

/-! ## Section 2: Per-Instance Strict-IO Wrapper (`tm2SpecToStrictIO_perInstance`) -/

/-- Per-instance strict-IO `FinTM2` bundle with `Model.TM2IODiscipline` and explicit per-instance
time/space bounds (supporting arbitrary mathematical size parameters `size a`). -/
structure StrictIOSpec {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) where
  machine : TM2ComputableAux αΓ βΓ
  io : Model.TM2IODiscipline machine.tm
  timeOf : α → ℕ
  spaceOf : α → ℕ
  runs : ∀ a : α,
    TM2OutputsInTimeSpace machine.tm
      ((ea a).map machine.inputAlphabet.invFun)
      (some ((eb (f a)).map machine.outputAlphabet.invFun))
      (timeOf a) (spaceOf a)

private inductive PerIOK | kIn | kTmpIn | kTmpOut | kOut deriving DecidableEq
private instance : Fintype PerIOK where
  elems := {.kIn, .kTmpIn, .kTmpOut, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def perIOΓ (αΓ βΓ : Type) : PerIOK → Type
  | .kIn => αΓ | .kTmpIn => αΓ | .kTmpOut => βΓ | .kOut => βΓ

private abbrev PerIOσ (αΓ βΓ : Type) := Option (αΓ ⊕ βΓ)

private def perIOSlIn {αΓ βΓ : Type} : Slot (PerIOσ αΓ βΓ) αΓ where
  get | some (.inl x) => some x | _ => none
  set _ | some x => some (.inl x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def perIOSlOut {αΓ βΓ : Type} : Slot (PerIOσ αΓ βΓ) βΓ where
  get | some (.inr x) => some x | _ => none
  set _ | some x => some (.inr x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- Wraps any `TM2Spec ea eb f` in a strict-IO host `FinTM2` carrying `Model.TM2IODiscipline` and
exact per-instance time `2 * M.timeOf a + 4 * |ea a| + 4 * |eb (f a)| + 12` and working space
`max (M.spaceOf a) (max |ea a| |eb (f a)|) + 1`. -/
noncomputable def tm2SpecToStrictIO_perInstance
    {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f) : StrictIOSpec ea eb f := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  letI : Inhabited (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kTmpIn)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kTmpOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (perIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₀⟩)) := ⟨M.inputAlphabet.symm default⟩
  let slIn : Slot (Famσ (PerIOσ αΓ βΓ) subs) (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kIn)) :=
    perIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slTmpIn : Slot (Famσ (PerIOσ αΓ βΓ) subs) (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kTmpIn)) :=
    perIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slSubOut : Slot (Famσ (PerIOσ αΓ βΓ) subs) (FamΓ (perIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    perIOSlOut.liftFamEquiv M.outputAlphabet
  let slTmpOut : Slot (Famσ (PerIOσ αΓ βΓ) subs) (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kTmpOut)) :=
    perIOSlOut.liftFamEquiv (Equiv.refl βΓ)
  let prog : Prog Unit (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) :=
    .seq (transferMapStackProg (.inl PerIOK.kIn) (.inl PerIOK.kTmpIn) _root_.id slIn)
    (.seq (transferMapStackProg (.inl PerIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn)
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PerIOK.kTmpOut) M.outputAlphabet slSubOut)
          (transferMapStackProg (.inl PerIOK.kTmpOut) (.inl PerIOK.kOut) _root_.id slTmpOut))))
  letI : Fintype (FamΓ (perIOΓ αΓ βΓ) subs (.inl .kIn)) := inferInstanceAs (Fintype αΓ)
  let tmHost : FinTM2 :=
    toFinTM2 (K := FamK PerIOK subs) (Γ := FamΓ (perIOΓ αΓ βΓ) subs)
      (σ := Famσ (PerIOσ αΓ βΓ) subs) (P := Unit)
      (.inl .kIn) (.inl .kOut) (none, none) (fun _ => prog) ()
  refine {
    machine := { tm := tmHost, inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl βΓ }
    io := toFinTM2_ioDiscipline (.inl PerIOK.kIn) (.inl PerIOK.kOut) (none, none) (fun _ => prog) () (by simp)
      (fun _ => ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () PerIOK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩)
      (fun _ => ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨runFamilyProg_writeOnly subs () PerIOK.kOut,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
         transferMapStackProg_writeOnly _ _ _ (by simp) _ _⟩⟩⟩⟩)
    timeOf := fun a => 2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12
    spaceOf := fun a => max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1
    runs := fun a => by
      have hrun : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog) prog
          (initStore (.inl PerIOK.kIn) (none, none) ((ea a).map (Equiv.refl αΓ)))
          (2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 10) 0
          (max (M.spaceOf a) (max (ea a).length (eb (f a)).length))
          (haltStore (.inl PerIOK.kOut) (none, none) ((eb (f a)).map (Equiv.refl βΓ))) := by
        let _ := M.tm.kDecidableEq; let _ := M.tm.kFin
        set la := ea a; set lb := eb (f a); set S := max (M.spaceOf a) (max la.length lb.length)
        rcases M.runs a with ⟨hM, hspM⟩
        have hfilt : (Finset.univ.filter (fun k : PerIOK => k ≠ PerIOK.kIn ∧ k ≠ PerIOK.kOut)) =
            {.kTmpIn, .kTmpOut} := by ext k; cases k <;> simp
        let h0 : ∀ k : PerIOK, List (perIOΓ αΓ βΓ k) := fun k => match k with | .kIn => la | _ => []
        let h1 : ∀ k : PerIOK, List (perIOΓ αΓ βΓ k) := fun k => match k with | .kTmpIn => la.reverse | _ => []
        let hNil : ∀ k : PerIOK, List (perIOΓ αΓ βΓ k) := fun _ => []
        let h4 : ∀ k : PerIOK, List (perIOΓ αΓ βΓ k) := fun k => match k with | .kTmpOut => lb.reverse | _ => []
        let hEnd : ∀ k : PerIOK, List (perIOΓ αΓ βΓ k) := fun k => match k with | .kOut => lb | _ => []
        let s0 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) := ⟨(none, none), combineFamStk subs h0 (emptyFamStk subs)⟩
        let s1 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) := ⟨(none, none), combineFamStk subs h1 (emptyFamStk subs)⟩
        let s2 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) :=
          ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
        let s3 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) :=
          ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk)⟩
        let s4 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) := ⟨(none, none), combineFamStk subs h4 (emptyFamStk subs)⟩
        let s5 : Store (FamΓ (perIOΓ αΓ βΓ) subs) (Famσ (PerIOσ αΓ βΓ) subs) := ⟨(none, none), combineFamStk subs hEnd (emptyFamStk subs)⟩
        have hs0_eq : initStore (.inl PerIOK.kIn) ((none, none) : Famσ (PerIOσ αΓ βΓ) subs)
            (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (perIOΓ αΓ βΓ) subs (.inl PerIOK.kIn))) = s0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [h0, combineFamStk]
          · simp [combineFamStk, emptyFamStk]
        have hs5_eq : s5 = haltStore (.inl PerIOK.kOut) ((none, none) : Famσ (PerIOσ αΓ βΓ) subs)
            (lb.map (Equiv.refl βΓ : βΓ ≃ FamΓ (perIOΓ αΓ βΓ) subs (.inl PerIOK.kOut))) := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [hEnd, combineFamStk]
          · simp [combineFamStk, emptyFamStk]
        have hws_hNil : storeWorkSpace PerIOK.kIn PerIOK.kOut (⟨none, hNil⟩ : Store (perIOΓ αΓ βΓ) (PerIOσ αΓ βΓ)) = 0 := by
          unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
        have r1 : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog)
            (transferMapStackProg (.inl PerIOK.kIn) (.inl PerIOK.kTmpIn) _root_.id slIn) s0 (2 * la.length + 2) 0 S s1 := by
          have hr := transferMapStackProg_spec (k₀ := .inl PerIOK.kIn) (k₁ := .inl PerIOK.kOut)
            (body := fun _ => prog) (.inl PerIOK.kIn) (.inl PerIOK.kTmpIn) (by simp) _root_.id slIn s0
          have hws : storeWorkSpace (.inl PerIOK.kIn) (.inl PerIOK.kOut) s0 = 0 := by
            rw [storeWorkSpace_combineFam, totalFamSpace_empty]; unfold storeWorkSpace
            rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
          have hcond : ¬ (((Sum.inl PerIOK.kIn : FamK PerIOK subs) ≠ .inl PerIOK.kIn ∧
              (Sum.inl PerIOK.kIn : FamK PerIOK subs) ≠ .inl PerIOK.kOut) ∨
              (Sum.inl PerIOK.kTmpIn : FamK PerIOK subs) = .inl PerIOK.kIn ∨
              (Sum.inl PerIOK.kTmpIn : FamK PerIOK subs) = .inl PerIOK.kOut) := by simp
          simp only [hcond, ↓reduceIte, hws, zero_add] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by change la.length ≤ S; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [s0, h0, h1, combineFamStk, Function.update]
          · simp [s0, combineFamStk, Function.update]
        have r2 : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog)
            (transferMapStackProg (.inl PerIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn) s1 (2 * la.length + 2) 0 S s2 := by
          have hr := transferMapStackProg_spec (k₀ := .inl PerIOK.kIn) (k₁ := .inl PerIOK.kOut)
            (body := fun _ => prog) (.inl PerIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr M.inputAlphabet.invFun slTmpIn s1
          have hcond : ((Sum.inl PerIOK.kTmpIn : FamK PerIOK subs) ≠ .inl PerIOK.kIn ∧
              (Sum.inl PerIOK.kTmpIn : FamK PerIOK subs) ≠ .inl PerIOK.kOut) ∨
              (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PerIOK subs) = .inl PerIOK.kIn ∨
              (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PerIOK subs) = .inl PerIOK.kOut := .inl (by simp)
          simp only [hcond, ↓reduceIte, add_zero] at hr
          have hlen : (s1.stk (.inl PerIOK.kTmpIn)).length = la.length := by change (h1 PerIOK.kTmpIn).length = _; simp [h1]
          rw [hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [s1, h1, hNil, combineFamStk, Function.update]
          · by_cases hk : k = M.tm.k₀
            · subst k; simp [s1, h1, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK PerIOK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
        have r3 : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog)
            (runFamilyProg subs ()) s2 (2 * M.timeOf a + 2) 0 S s3 := by
          have hr := runFamilyProg_spec (K := PerIOK) (Γ := perIOΓ αΓ βΓ) (σ := PerIOσ αΓ βΓ)
            subs () PerIOK.kIn PerIOK.kOut (fun _ => prog) none hNil hM hspM
          rw [hws_hNil, zero_add] at hr; exact hr.mono le_rfl le_rfl (le_max_left _ _)
        have r4 : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog)
            (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PerIOK.kTmpOut) M.outputAlphabet slSubOut) s3 (2 * lb.length + 2) 0 S s4 := by
          have hr := transferMapStackProg_spec (k₀ := .inl PerIOK.kIn) (k₁ := .inl PerIOK.kOut)
            (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl PerIOK.kTmpOut) Sum.inr_ne_inl M.outputAlphabet slSubOut s3
          have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK PerIOK subs) ≠ .inl PerIOK.kIn ∧
              (Sum.inr ⟨(), M.tm.k₁⟩ : FamK PerIOK subs) ≠ .inl PerIOK.kOut) ∨
              (Sum.inl PerIOK.kTmpOut : FamK PerIOK subs) = .inl PerIOK.kIn ∨
              (Sum.inl PerIOK.kTmpOut : FamK PerIOK subs) = .inl PerIOK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
          simp only [hcond, ↓reduceIte, add_zero] at hr
          have hlen : (s3.stk (.inr ⟨(), M.tm.k₁⟩)).length = lb.length := by
            change ((Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk) () M.tm.k₁).length = _
            simp [haltList]
          rw [hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [s3, hNil, h4, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
          · by_cases hk : k = M.tm.k₁
            · subst k; simp [combineFamStk, emptyFamStk, Function.update]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK PerIOK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
        have r5 : RunsWithin (.inl PerIOK.kIn) (.inl PerIOK.kOut) (fun _ => prog)
            (transferMapStackProg (.inl PerIOK.kTmpOut) (.inl PerIOK.kOut) _root_.id slTmpOut) s4 (2 * lb.length + 2) 0 S s5 := by
          have hr := transferMapStackProg_spec (k₀ := .inl PerIOK.kIn) (k₁ := .inl PerIOK.kOut)
            (body := fun _ => prog) (.inl PerIOK.kTmpOut) (.inl PerIOK.kOut) (by simp) _root_.id slTmpOut s4
          have hlen : (s4.stk (.inl PerIOK.kTmpOut)).length = lb.length := by change (h4 PerIOK.kTmpOut).length = _; simp [h4]
          simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · cases k <;> simp [s4, h4, hEnd, combineFamStk, Function.update]
          · simp [s4, combineFamStk, Function.update]
        rw [hs0_eq, ← hs5_eq]
        exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)
      exact (hrun.toTM2OutputsInTimeSpace (s₀ := (none, none)) (main := ())).mono (by omega) (by omega) }

/-! ## Section 3: Universal Circuit-Family BTN Adapter (`btnFam_of_circuitFamily` & `contractCircuitFamilyTM2`) -/

private abbrev EvalCoreIn := RawCircuit × (Bool × (ℕ × List Bool))
private abbrev evalCoreInEnc : EvalCoreIn → List Bool :=
  pairBitEnc rawCircuitEnc (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))

/-- Pure core tensor evaluator on a raw circuit `(C, (isRight, (v, y)))`. -/
def evalRawTensorCore (x : EvalCoreIn) : ℕ :=
  let P := x.1.1.1; let gates := x.1.2
  let isRight := x.2.1; let v := x.2.2.1; let y := x.2.2.2
  if isRight then
    let g := gates.getD v dummyRawGate
    evalRawGate P g.1 y
  else
    (if ∀ a ∈ y, ∀ b ∈ y, a = b then 1 else 0) % 2 ^ P

private noncomputable def ptmEvalTensorCore :
    PTM2 evalCoreInEnc natEnc evalRawTensorCore :=
  let peR := pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc)
  let mC := PTM2.fst rawCircuitEnc peR; let mR := PTM2.snd rawCircuitEnc peR
  let mP := (mC.comp (PTM2.fst nat2Enc rawGateListEnc)).comp (PTM2.fst natEnc natEnc)
  let mGs := mC.comp (PTM2.snd nat2Enc rawGateListEnc)
  let mIsR := mR.comp (PTM2.fst boolBitEnc (pairBitEnc natEnc boolListBitEnc))
  let mVY := mR.comp (PTM2.snd boolBitEnc (pairBitEnc natEnc boolListBitEnc))
  let mV := mVY.comp (PTM2.fst natEnc boolListBitEnc); let mY := mVY.comp (PTM2.snd natEnc boolListBitEnc)
  let mGate := (mGs.pair mV).comp (PTM2.listGetD rawGateEnc dummyRawGate)
  let mGK := mGate.comp (PTM2.fst (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mRight := (mP.pair (mGK.pair mY)).comp ⟨tmEvalGateRaw, polyTM2_evalGateRaw⟩
  let mLeft := (((mY.comp ⟨tmAllEqualBool, polyTM2_allEqualBool⟩).cond
    (PTM2.const evalCoreInEnc natEnc 1) (PTM2.const evalCoreInEnc natEnc 0)).pair mP).comp
    ⟨tmModTwoPow, polyTM2_modTwoPow⟩
  (mIsR.cond mRight mLeft).weaken (fun x => by
    unfold evalRawTensorCore
    cases x.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : ∀ a ∈ x.2.2.2, ∀ b ∈ x.2.2.2, a = b
      · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
      · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
    · rfl)

/-- Fixed polynomial-time `FinTM2` evaluating left (wire) and right (gate) tensors of any `CircuitDesc`. -/
noncomputable def tmEvalTensorCore :
    TM2Spec (pairBitEnc circuitDescEnc (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))) natEnc
      (fun x : CircuitDesc × (Bool × (ℕ × List Bool)) => evalRawTensorCore (circuitDescToRaw x.1, x.2)) :=
  { tm := ptmEvalTensorCore.spec.tm
    inputAlphabet := ptmEvalTensorCore.spec.inputAlphabet
    outputAlphabet := ptmEvalTensorCore.spec.outputAlphabet
    timeOf := fun x => ptmEvalTensorCore.spec.timeOf (circuitDescToRaw x.1, x.2)
    spaceOf := fun x => ptmEvalTensorCore.spec.spaceOf (circuitDescToRaw x.1, x.2)
    runs := fun x => ptmEvalTensorCore.spec.runs (circuitDescToRaw x.1, x.2) }

theorem polyTM2_evalTensorCore : PolyTM2 tmEvalTensorCore := by
  rcases ptmEvalTensorCore.poly with ⟨C, d, h⟩
  exact ⟨C, d, fun x => h (circuitDescToRaw x.1, x.2)⟩

attribute [irreducible] tmEvalTensorCore

private lemma evalRawTensorCore_left (D : CircuitDesc) (v : Fin (D.toConcreteBTN).nL)
    (y : Fin ((D.toConcreteBTN).incL v).length → Bool) :
    evalRawTensorCore (circuitDescToRaw D, (false, (v.val, (List.finRange _).map y))) =
      ((D.toConcreteBTN).tensorL v y).val := by
  have hiff : (∀ a ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y,
      ∀ b ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y, a = b) ↔
      (∀ i j : Fin ((D.toConcreteBTN).incL v).length, y i = y j) := by
    constructor
    · intro h i j
      exact h (y i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
              (y j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    · intro h a ha b hb
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      exact h i j
  change (if ∀ a ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y,
        ∀ b ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y, a = b then 1 else 0) % 2 ^ D.P =
      (if ∀ i j : Fin ((D.toConcreteBTN).incL v).length, y i = y j then (1 : ZMod (2 ^ D.P)) else 0).val
  by_cases hc : ∀ i j : Fin ((D.toConcreteBTN).incL v).length, y i = y j
  · have hc' := hiff.mpr hc
    rw [ite_eq_left hc', ite_eq_left hc, ← Nat.cast_one (R := ZMod (2 ^ D.P)), zmod_natCast_val_two_pow]
  · have hc' : ¬ ∀ a ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y,
        ∀ b ∈ (List.finRange ((D.toConcreteBTN).incL v).length).map y, a = b := fun h => hc (hiff.mp h)
    rw [ite_eq_right hc', ite_eq_right hc, Nat.zero_mod, ZMod.val_zero]

private lemma evalRawTensorCore_right (D : CircuitDesc) (v : Fin (D.toConcreteBTN).nR)
    (y : Fin ((D.toConcreteBTN).incR v).length → Bool) :
    evalRawTensorCore (circuitDescToRaw D, (true, (v.val, (List.finRange _).map y))) =
      ((D.toConcreteBTN).tensorR v y).val := by
  unfold evalRawTensorCore
  dsimp only [circuitDescToRaw, ↓reduceIte]
  let v' : Fin D.gates.length := v
  have hget : (D.gates.map gateSpecToRaw).getD v'.val dummyRawGate = gateSpecToRaw (D.gates.get v') := by
    have hv : v'.val < D.gates.length := v'.isLt
    simp [List.getD_eq_getElem?_getD, hv]
  have hof : (List.finRange ((D.toConcreteBTN).incR v).length).map y = List.ofFn y := by
    apply List.ext_getElem <;> simp
  change evalRawGate D.P ((D.gates.map gateSpecToRaw).getD v'.val dummyRawGate).1
      ((List.finRange ((D.toConcreteBTN).incR v).length).map y) =
      (evalGate D.P (D.gates.get v').kind (List.ofFn y)).val
  rw [hget, hof]; exact evalRawGate_eq D.P (D.gates.get v').kind (List.ofFn y)

/-- Compiled `TM2Spec` computing the `Option Bool`-encoded adjacency list `(net a).graphNatList`
of `(circFam a).normalizeFanout.toConcreteBTN`. -/
noncomputable def tmAdjFromCircuit {α : Type} {eInst : α → List Bool} {circFam : α → CircuitDesc}
    (M_circ : TM2Spec eInst circuitDescEnc circFam) :
    TM2Spec eInst Model.natListEnc (fun a => ((circFam a).normalizeFanout.toConcreteBTN).graphNatList) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.comp M_circ tmNormalizeFanout) tmGraphNatList) tmNatListBitToOption

/-- Compiled `TM2Spec` evaluating local tensors of `(circFam a).normalizeFanout.toConcreteBTN` on
`Model.encodeTensorQuery (eInst a) isRight v y`. -/
noncomputable def tmEvalTensorFromCircuit {α : Type} {eInst : α → List Bool} {circFam : α → CircuitDesc}
    (M_circ : TM2Spec eInst circuitDescEnc circFam) :
    TM2Spec (tensorQueryInEnc eInst) natEnc
      (fun q => evalRawTensorCore (circuitDescToRaw (circFam q.1).normalizeFanout, q.2)) :=
  let peR := pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc)
  let mBuild := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.fst eInst peR) (TM2Spec.comp M_circ tmNormalizeFanout))
    (TM2Spec.snd eInst peR)
  TM2Spec.comp
    (g := fun x : CircuitDesc × (Bool × (ℕ × List Bool)) => evalRawTensorCore (circuitDescToRaw x.1, x.2))
    (TM2Spec.comp (tmParseTensorQuery eInst) mBuild) tmEvalTensorCore

private lemma poly_of_poly_base {L s C d A B : ℕ} (_hs : 2 ≤ s) (hL : L + 1 ≤ A * s ^ B) :
    C * (L + 1) ^ d ≤ (C * A ^ d) * s ^ (B * d) := by
  calc C * (L + 1) ^ d ≤ C * (A * s ^ B) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hL d)
    _ = (C * A ^ d) * s ^ (B * d) := by rw [mul_pow, ← pow_mul]; ring

private lemma zmod_cast_val {m n : ℕ} (h : m = n) (x : ZMod m) :
    (cast (congrArg ZMod h) x).val = x.val := by subst h; rfl

private lemma adjStrict_poly
    {α : Type} {eInst : α → List Bool} (size : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (circFam : α → CircuitDesc) (M_circ : TM2Spec eInst circuitDescEnc circFam)
    (tC tD sC sD : ℕ)
    (hCircT : ∀ a, M_circ.timeOf a ≤ tC * (size a) ^ tD)
    (hCircS : ∀ a, M_circ.spaceOf a ≤ sC * (size a) ^ sD) :
    let adjStrict := tm2SpecToStrictIO_perInstance (tmAdjFromCircuit M_circ)
    ∃ C d, ∀ a, adjStrict.timeOf a ≤ C * (size a) ^ d ∧ adjStrict.spaceOf a ≤ C * (size a) ^ d := by
  intro adjStrict
  rcases polyTM2_normalizeFanout with ⟨C1, d1, h1⟩
  rcases polyTM2_graphNatList with ⟨C2, d2, h2⟩
  let A1 := C1 * (sC + 1) ^ d1 + 1; let B1 := sD * d1
  let A2 := C2 * A1 ^ d2 + 1; let B2 := B1 * d2
  let Dmax := max (max inLenD tD) (max sD (max B1 B2))
  let K := inLenC + tC + sC + A1 + A2 + 10
  refine ⟨2000 * K, Dmax, fun a => ?_⟩
  set S := (size a) ^ Dmax
  have hs2 := hSize a; have hs1 : 1 ≤ size a := by omega
  have hPow : ∀ d, d ≤ Dmax → (size a) ^ d ≤ S := fun d hd => Nat.pow_le_pow_right hs1 hd
  have hS1 : 1 ≤ S := one_le_pow₀ hs1
  have hCircLen : (circuitDescEnc (circFam a)).length + 1 ≤ (sC + 1) * (size a) ^ sD := by
    have h0 := tm2Spec_output_length_le_spaceOf M_circ a
    have hcs := hCircS a
    have hp : 1 ≤ (size a) ^ sD := one_le_pow₀ hs1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hNormLen : (circuitDescEnc (circFam a).normalizeFanout).length + 1 ≤ A1 * (size a) ^ B1 := by
    have ho := tm2Spec_output_length_le_spaceOf tmNormalizeFanout (circFam a)
    have hp := le_trans (h1 (circFam a)).2 (poly_of_poly_base hs2 hCircLen)
    have h1p : 1 ≤ (size a) ^ B1 := one_le_pow₀ hs1
    dsimp only [A1, B1] at h1p hp ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
  have hGrLen : (natListBitEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length + 1 ≤
      A2 * (size a) ^ B2 := by
    have ho := tm2Spec_output_length_le_spaceOf tmGraphNatList (circFam a).normalizeFanout
    have hp := le_trans (h2 (circFam a).normalizeFanout).2 (poly_of_poly_base hs2 hNormLen)
    have h1p : 1 ≤ (size a) ^ B2 := one_le_pow₀ hs1
    dsimp only [A2, B2] at h1p hp ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
  have hKS : ∀ c d, c ≤ K → d ≤ Dmax → c * (size a) ^ d ≤ K * S := fun c d hc hd =>
    Nat.mul_le_mul hc (hPow d hd)
  have hIn : (eInst a).length ≤ K * S :=
    le_trans (hInLen a) (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hCT : M_circ.timeOf a ≤ K * S :=
    le_trans (hCircT a) (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hCS : M_circ.spaceOf a ≤ K * S :=
    le_trans (hCircS a) (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hCL : (circuitDescEnc (circFam a)).length + 1 ≤ K * S :=
    le_trans hCircLen (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hNT : tmNormalizeFanout.timeOf (circFam a) ≤ K * S :=
    le_trans (le_trans (h1 _).1 (poly_of_poly_base hs2 hCircLen))
      (hKS _ _ (by dsimp only [K, A1]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNS : tmNormalizeFanout.spaceOf (circFam a) ≤ K * S :=
    le_trans (le_trans (h1 _).2 (poly_of_poly_base hs2 hCircLen))
      (hKS _ _ (by dsimp only [K, A1]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNL : (circuitDescEnc (circFam a).normalizeFanout).length + 1 ≤ K * S :=
    le_trans hNormLen (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hGT : tmGraphNatList.timeOf (circFam a).normalizeFanout ≤ K * S :=
    le_trans (le_trans (h2 _).1 (poly_of_poly_base hs2 hNormLen))
      (hKS _ _ (by dsimp only [K, A2]; omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hGS : tmGraphNatList.spaceOf (circFam a).normalizeFanout ≤ K * S :=
    le_trans (le_trans (h2 _).2 (poly_of_poly_base hs2 hNormLen))
      (hKS _ _ (by dsimp only [K, A2]; omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hGL : (natListBitEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length + 1 ≤ K * S :=
    le_trans hGrLen (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hOptL : (Model.natListEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length ≤ K * S :=
    le_trans (natListEnc_length_le_bitEnc _) (by omega)
  have hBC := tmNatListBitToOption_cost ((circFam a).normalizeFanout.toConcreteBTN).graphNatList
  have hBT : tmNatListBitToOption.timeOf ((circFam a).normalizeFanout.toConcreteBTN).graphNatList ≤ 8 * (K * S) := by omega
  have hBS : tmNatListBitToOption.spaceOf ((circFam a).normalizeFanout.toConcreteBTN).graphNatList ≤ 4 * (K * S) := by omega
  have ht12 := tm2Spec_comp_timeOf M_circ tmNormalizeFanout a
  have ht123 := tm2Spec_comp_timeOf (TM2Spec.comp M_circ tmNormalizeFanout) tmGraphNatList a
  have htAll := tm2Spec_comp_timeOf (TM2Spec.comp (TM2Spec.comp M_circ tmNormalizeFanout) tmGraphNatList) tmNatListBitToOption a
  have hs12 := tm2Spec_comp_spaceOf_le M_circ tmNormalizeFanout a
  have hs123 := tm2Spec_comp_spaceOf_le (TM2Spec.comp M_circ tmNormalizeFanout) tmGraphNatList a
  have hsAll := tm2Spec_comp_spaceOf_le (TM2Spec.comp (TM2Spec.comp M_circ tmNormalizeFanout) tmGraphNatList) tmNatListBitToOption a
  have hKS1 : 1 ≤ K * S := Nat.mul_pos (by dsimp only [K]; omega) hS1
  simp only [id_eq] at htAll hsAll
  have hTimeM : (tmAdjFromCircuit M_circ).timeOf a ≤ 500 * (K * S) := by
    dsimp only [tmAdjFromCircuit]
    rw [htAll, ht123, ht12]; omega
  have hSpaceM : (tmAdjFromCircuit M_circ).spaceOf a ≤ 500 * (K * S) := by
    dsimp only [tmAdjFromCircuit]; omega
  change 2 * (tmAdjFromCircuit M_circ).timeOf a + 4 * (eInst a).length +
      4 * (Model.natListEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length + 12 ≤ 2000 * K * S ∧
    max ((tmAdjFromCircuit M_circ).spaceOf a)
      (max (eInst a).length (Model.natListEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length) + 1 ≤
      2000 * K * S
  have hmul : 2000 * K * S = 2000 * (K * S) := by ring
  have hmax : max ((tmAdjFromCircuit M_circ).spaceOf a)
      (max (eInst a).length (Model.natListEnc ((circFam a).normalizeFanout.toConcreteBTN).graphNatList).length) ≤ 500 * (K * S) :=
    max_le hSpaceM (max_le (by omega) (by omega))
  rw [hmul]
  exact ⟨by omega, by omega⟩

private lemma tensStrict_poly
    {α : Type} {eInst : α → List Bool} (size : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (circFam : α → CircuitDesc) (M_circ : TM2Spec eInst circuitDescEnc circFam)
    (tC tD sC sD : ℕ)
    (hCircT : ∀ a, M_circ.timeOf a ≤ tC * (size a) ^ tD)
    (hCircS : ∀ a, M_circ.spaceOf a ≤ sC * (size a) ^ sD)
    (vC vD : ℕ) (hVert : ∀ a, (circFam a).nWires + (circFam a).gates.length ≤ vC * (size a) ^ vD) :
    let tensStrict := tm2SpecToStrictIO_perInstance (tmEvalTensorFromCircuit M_circ)
    ∃ C d, ∀ (a : α) (isRight : Bool) (v : ℕ) (y : List Bool),
      v < (circFam a).normalizeFanout.nWires + (circFam a).normalizeFanout.gates.length →
      y.length ≤ (circFam a).normalizeFanout.edgeCount →
      tensStrict.timeOf (a, (isRight, (v, y))) ≤ C * (size a) ^ d ∧
      tensStrict.spaceOf (a, (isRight, (v, y))) ≤ C * (size a) ^ d := by
  intro tensStrict
  rcases polyTM2_normalizeFanout with ⟨C1, d1, h1⟩
  rcases polyTM2_evalTensorCore with ⟨C3, d3, h3⟩
  let A1 := C1 * (sC + 1) ^ d1 + 1; let B1 := sD * d1
  let Dv := max vD sD; let Av := vC + 2 * (sC + 1) + 1
  let Dq := max (max inLenD Dv) B1
  let Aq := 10 * (inLenC + Av + A1 + 4)
  let Dmax := max (max Dq tD) (max sD (max B1 (Dq * d3)))
  let A3 := C3 * Aq ^ d3 + 1
  let K := inLenC + tC + sC + A1 + Aq + A3 + 10
  refine ⟨4000 * K, Dmax, fun a isRight v y hv hy => ?_⟩
  set q : TensorQuery α := (a, (isRight, (v, y)))
  set S := (size a) ^ Dmax
  have hs2 := hSize a; have hs1 : 1 ≤ size a := by omega
  have hPow : ∀ d, d ≤ Dmax → (size a) ^ d ≤ S := fun d hd => Nat.pow_le_pow_right hs1 hd
  have hS1 : 1 ≤ S := one_le_pow₀ hs1
  have hKS : ∀ c d, c ≤ K → d ≤ Dmax → c * (size a) ^ d ≤ K * S := fun c d hc hd => Nat.mul_le_mul hc (hPow d hd)
  have hCircLen : (circuitDescEnc (circFam a)).length + 1 ≤ (sC + 1) * (size a) ^ sD := by
    have h0 := tm2Spec_output_length_le_spaceOf M_circ a; have hcs := hCircS a
    have hp : 1 ≤ (size a) ^ sD := one_le_pow₀ hs1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hNormLen : (circuitDescEnc (circFam a).normalizeFanout).length + 1 ≤ A1 * (size a) ^ B1 := by
    have ho := tm2Spec_output_length_le_spaceOf tmNormalizeFanout (circFam a)
    have hp := le_trans (h1 (circFam a)).2 (poly_of_poly_base hs2 hCircLen)
    have h1p : 1 ≤ (size a) ^ B1 := one_le_pow₀ hs1
    dsimp only [A1, B1] at h1p hp ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
  have hvLe : v ≤ Av * (size a) ^ Dv := by
    have hnw := (circFam a).normalizeFanout_nWires_le
    have hgl := (circFam a).normalizeFanout_gates_length_le
    have hE : (circFam a).edgeCount ≤ (sC + 1) * (size a) ^ sD := by
      have := edgeCount_le_circuitDescEnc (circFam a); omega
    have h1v := Nat.mul_le_mul_left vC (Nat.pow_le_pow_right hs1 (le_max_left vD sD))
    have h2v := Nat.mul_le_mul_left (sC + 1) (Nat.pow_le_pow_right hs1 (le_max_right vD sD))
    have hV' := le_trans (hVert a) h1v
    have hE' := le_trans hE h2v
    have hAv : Av * (size a) ^ Dv = vC * (size a) ^ max vD sD + 2 * ((sC + 1) * (size a) ^ max vD sD) + (size a) ^ max vD sD := by
      dsimp only [Av, Dv]; ring
    omega
  have hvLen : (natEnc v).length ≤ Av * (size a) ^ Dv := le_trans (natEnc_length_le_self v) hvLe
  have hyLen : y.length ≤ A1 * (size a) ^ B1 := by
    have := edgeCount_le_circuitDescEnc (circFam a).normalizeFanout; omega
  have hbl_all : ∀ l : List Bool, (boolListBitEnc l).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b _ ih =>
      simp only [boolListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
      have h1b : (boolBitEnc b).length = 1 := rfl
      omega
  have hbl := hbl_all y
  set Sq := (size a) ^ Dq
  have h1q : (eInst a).length ≤ inLenC * Sq :=
    le_trans (hInLen a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have h2q : (natEnc v).length ≤ Av * Sq :=
    le_trans hvLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have h3q : (circuitDescEnc (circFam a).normalizeFanout).length + 1 ≤ A1 * Sq :=
    le_trans hNormLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _)))
  have h4q : y.length ≤ A1 * Sq :=
    le_trans hyLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _)))
  have h0q : 1 ≤ Sq := one_le_pow₀ hs1
  have hAq : Aq * Sq = 10 * (inLenC * Sq) + 10 * (Av * Sq) + 10 * (A1 * Sq) + 40 * Sq := by dsimp only [Aq]; ring
  have hInQ : (tensorQueryInEnc eInst q).length ≤ Aq * Sq := by
    have hlen : (tensorQueryInEnc eInst q).length = (eInst a).length + 4 + (natEnc v).length + y.length := by
      simp [tensorQueryInEnc, Model.encodeTensorQuery, natEnc, q]; omega
    omega
  have hOutQ : (tensorQueryOutEnc eInst q).length ≤ Aq * Sq := by
    have hlen : (tensorQueryOutEnc eInst q).length =
        2 * (eInst a).length + 2 + (2 * 1 + 2 + (2 * (natEnc v).length + 2 + 4 * y.length)) := by
      simp only [tensorQueryOutEnc, pairBitEnc_length, boolBitEnc, List.length_singleton, hbl, q]
    omega
  have hCoreIn : (pairBitEnc circuitDescEnc (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))
      ((circFam a).normalizeFanout, q.2)).length + 1 ≤ Aq * Sq := by
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, hbl, q]; omega
  have hCoreT : tmEvalTensorCore.timeOf ((circFam a).normalizeFanout, q.2) ≤ K * S :=
    le_trans (le_trans (h3 _).1 (poly_of_poly_base hs2 hCoreIn))
      (hKS _ _ (by dsimp only [K, A3]; omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hCoreS : tmEvalTensorCore.spaceOf ((circFam a).normalizeFanout, q.2) ≤ K * S :=
    le_trans (le_trans (h3 _).2 (poly_of_poly_base hs2 hCoreIn))
      (hKS _ _ (by dsimp only [K, A3]; omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hCoreOut : (natEnc (evalRawTensorCore (circuitDescToRaw (circFam a).normalizeFanout, q.2))).length ≤ K * S :=
    le_trans (tm2Spec_output_length_le_spaceOf tmEvalTensorCore ((circFam a).normalizeFanout, q.2)) hCoreS
  have hCT : M_circ.timeOf a ≤ K * S :=
    le_trans (hCircT a) (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hCS : M_circ.spaceOf a ≤ K * S :=
    le_trans (hCircS a) (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hCL : (circuitDescEnc (circFam a)).length + 1 ≤ K * S :=
    le_trans hCircLen (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hNT : tmNormalizeFanout.timeOf (circFam a) ≤ K * S :=
    le_trans (le_trans (h1 _).1 (poly_of_poly_base hs2 hCircLen))
      (hKS _ _ (by dsimp only [K, A1]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNS : tmNormalizeFanout.spaceOf (circFam a) ≤ K * S :=
    le_trans (le_trans (h1 _).2 (poly_of_poly_base hs2 hCircLen))
      (hKS _ _ (by dsimp only [K, A1]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNL : (circuitDescEnc (circFam a).normalizeFanout).length + 1 ≤ K * S :=
    le_trans hNormLen (hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hAqKS : Aq * Sq ≤ K * S := hKS _ _ (by dsimp only [K]; omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hInQ' : (tensorQueryInEnc eInst q).length ≤ K * S := le_trans hInQ hAqKS
  have hOutQ' : (tensorQueryOutEnc eInst q).length ≤ K * S := le_trans hOutQ hAqKS
  have hCoreIn' : (pairBitEnc circuitDescEnc (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc))
      ((circFam a).normalizeFanout, q.2)).length + 1 ≤ K * S := le_trans hCoreIn hAqKS
  have hInA : (eInst a).length ≤ K * S := by
    have : (eInst a).length ≤ (tensorQueryOutEnc eInst q).length := by simp [tensorQueryOutEnc, pairBitEnc_length, q]; omega
    exact le_trans this hOutQ'
  have hRlen : (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc) q.2).length ≤ K * S := by
    have : (pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc) q.2).length ≤ (tensorQueryOutEnc eInst q).length := by
      simp [tensorQueryOutEnc, pairBitEnc_length, q]
    exact le_trans this hOutQ'
  let peR := pairBitEnc boolBitEnc (pairBitEnc natEnc boolListBitEnc)
  let mCN := TM2Spec.comp M_circ tmNormalizeFanout
  let mLeft := TM2Spec.comp (TM2Spec.fst eInst peR) mCN
  let mBuild := TM2Spec.pair mLeft (TM2Spec.snd eInst peR)
  have htCN := tm2Spec_comp_timeOf M_circ tmNormalizeFanout a
  have htLeft := tm2Spec_comp_timeOf (TM2Spec.fst eInst peR) mCN q
  have htFst := tm2Spec_fst_timeOf eInst peR q
  have htSnd := tm2Spec_snd_timeOf eInst peR q
  have htBuild := tm2Spec_pair_timeOf mLeft (TM2Spec.snd eInst peR) q
  have ht12 := tm2Spec_comp_timeOf (tmParseTensorQuery eInst) mBuild q
  have htAll := tm2Spec_comp_timeOf (TM2Spec.comp (tmParseTensorQuery eInst) mBuild) tmEvalTensorCore q
  have htParse := tmParseTensorQuery_timeOf_le eInst q
  have hsCN := tm2Spec_comp_spaceOf_le M_circ tmNormalizeFanout a
  have hsLeft := tm2Spec_comp_spaceOf_le (TM2Spec.fst eInst peR) mCN q
  have hsFst := tm2Spec_fst_spaceOf eInst peR q
  have hsSnd := tm2Spec_snd_spaceOf eInst peR q
  have hsBuild := tm2Spec_pair_spaceOf_le mLeft (TM2Spec.snd eInst peR) q
  have hs12 := tm2Spec_comp_spaceOf_le (tmParseTensorQuery eInst) mBuild q
  have hsAll := tm2Spec_comp_spaceOf_le (TM2Spec.comp (tmParseTensorQuery eInst) mBuild) tmEvalTensorCore q
  have hsParse := tmParseTensorQuery_spaceOf_le eInst q
  have hKS1 : 1 ≤ K * S := Nat.mul_pos (by dsimp only [K]; omega) hS1
  have hq1 : q.1 = a := rfl
  simp only [id_eq] at htAll ht12 hsAll hs12
  have hTimeM : (tmEvalTensorFromCircuit M_circ).timeOf q ≤ 1500 * (K * S) := by
    change (TM2Spec.comp (TM2Spec.comp (tmParseTensorQuery eInst) mBuild) tmEvalTensorCore).timeOf q ≤ _
    rw [htAll, ht12, htBuild, htLeft, htFst, htSnd, hq1, htCN]
    simp only [peR, tensorQueryOutEnc] at hOutQ' hCoreIn' hInA hRlen ⊢; omega
  have hSpaceM : (tmEvalTensorFromCircuit M_circ).spaceOf q ≤ 1500 * (K * S) := by
    change (TM2Spec.comp (TM2Spec.comp (tmParseTensorQuery eInst) mBuild) tmEvalTensorCore).spaceOf q ≤ _
    rw [hq1] at hsLeft hsFst hsSnd hsBuild hs12 hsAll
    dsimp only [mBuild, mLeft, mCN, peR] at hsAll hs12 hsBuild hsLeft hsFst hsSnd hsCN ⊢
    simp only [tensorQueryOutEnc] at hOutQ' hCoreIn' hInA hRlen hs12 hsAll hsBuild hsLeft hsFst hsSnd hsParse ⊢
    omega
  change 2 * (tmEvalTensorFromCircuit M_circ).timeOf q + 4 * (tensorQueryInEnc eInst q).length +
      4 * (natEnc (evalRawTensorCore (circuitDescToRaw (circFam a).normalizeFanout, q.2))).length + 12 ≤ 4000 * K * S ∧
    max ((tmEvalTensorFromCircuit M_circ).spaceOf q)
      (max (tensorQueryInEnc eInst q).length
        (natEnc (evalRawTensorCore (circuitDescToRaw (circFam a).normalizeFanout, q.2))).length) + 1 ≤
      4000 * K * S
  have hmul : 4000 * K * S = 4000 * (K * S) := by ring
  have hmax : max ((tmEvalTensorFromCircuit M_circ).spaceOf q)
      (max (tensorQueryInEnc eInst q).length
        (natEnc (evalRawTensorCore (circuitDescToRaw (circFam a).normalizeFanout, q.2))).length) ≤ 1500 * (K * S) :=
    max_le hSpaceM (max_le (by omega) (by omega))
  rw [hmul]; exact ⟨by omega, by omega⟩

/-- Universal constructor building a genuine `Model.UniformPolyTimeBTNFamTM2 α eInst` from any
polynomial-time `CircuitDesc` family `M_circ : TM2Spec eInst circuitDescEnc circFam`. -/
noncomputable def btnFam_of_circuitFamily
    {α : Type} {eInst : α → List Bool} (size : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (circFam : α → CircuitDesc) (M_circ : TM2Spec eInst circuitDescEnc circFam)
    (tC tD sC sD : ℕ)
    (hCircT : ∀ a, M_circ.timeOf a ≤ tC * (size a) ^ tD)
    (hCircS : ∀ a, M_circ.spaceOf a ≤ sC * (size a) ^ sD)
    (hNonempty : ∀ a, 0 < (circFam a).nWires ∨ 0 < (circFam a).gates.length)
    (vC vD : ℕ) (hVert : ∀ a, (circFam a).nWires + (circFam a).gates.length ≤ vC * (size a) ^ vD)
    (hP_pos : ∀ a, 1 ≤ (circFam a).P) :
    Model.UniformPolyTimeBTNFamTM2 α eInst :=
  let adjStrict := tm2SpecToStrictIO_perInstance (tmAdjFromCircuit M_circ)
  let tensStrict := tm2SpecToStrictIO_perInstance (tmEvalTensorFromCircuit M_circ)
  have hAdjPoly := adjStrict_poly size hSize inLenC inLenD hInLen circFam M_circ tC tD sC sD hCircT hCircS
  have hTensPoly := tensStrict_poly size hSize inLenC inLenD hInLen circFam M_circ tC tD sC sD hCircT hCircS vC vD hVert
  let adjC := Classical.choose hAdjPoly
  let adjD := Classical.choose (Classical.choose_spec hAdjPoly)
  have hAdj := Classical.choose_spec (Classical.choose_spec hAdjPoly)
  let tensC := Classical.choose hTensPoly
  let tensD := Classical.choose (Classical.choose_spec hTensPoly)
  have hTens := Classical.choose_spec (Classical.choose_spec hTensPoly)
  { size := size
    size_ge_two := hSize
    inLenC := inLenC
    inLenD := inLenD
    inLen_le := hInLen
    P := fun a => (circFam a).normalizeFanout.P
    P_pos := fun a => by rw [(circFam a).normalizeFanout_P]; exact hP_pos a
    net := fun a => (circFam a).normalizeFanout.toConcreteBTN
    net_nonempty := fun a => (circFam a).normalizeFanout_nonempty (hNonempty a)
    vC := vC + 2 * (sC + 1)
    vD := max vD sD
    vCount_le := fun a => by
      change (circFam a).normalizeFanout.nWires + (circFam a).normalizeFanout.gates.length ≤ _
      have hnw := (circFam a).normalizeFanout_nWires_le
      have hgl := (circFam a).normalizeFanout_gates_length_le
      have hs1 : 1 ≤ size a := by have := hSize a; omega
      have hEdge : (circFam a).edgeCount ≤ (sC + 1) * (size a) ^ sD := by
        have h1 := edgeCount_le_circuitDescEnc (circFam a)
        have h2 := tm2Spec_output_length_le_spaceOf M_circ a
        have h3 := hCircS a
        have h4 : 1 ≤ (size a) ^ sD := one_le_pow₀ hs1
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h1 := Nat.mul_le_mul_left vC (Nat.pow_le_pow_right hs1 (le_max_left vD sD))
      have h2 := Nat.mul_le_mul_left (sC + 1) (Nat.pow_le_pow_right hs1 (le_max_right vD sD))
      have hV := hVert a
      have hring : (vC + 2 * (sC + 1)) * (size a) ^ max vD sD =
          vC * (size a) ^ max vD sD + 2 * ((sC + 1) * (size a) ^ max vD sD) := by ring
      omega
    adjMachine := adjStrict.machine
    adjIO := adjStrict.io
    adjTimeC := adjC
    adjTimeD := adjD
    adjSpaceC := adjC
    adjSpaceD := adjD
    adjRuns := fun a => (adjStrict.runs a).mono (hAdj a).1 (hAdj a).2
    tensorMachine := tensStrict.machine
    tensorIO := tensStrict.io
    tensorTimeC := tensC
    tensorTimeD := tensD
    tensorSpaceC := tensC
    tensorSpaceD := tensD
    tensorRunsL := fun a v y => by
      have hv : v.val < (circFam a).normalizeFanout.nWires + (circFam a).normalizeFanout.gates.length := by
        have := v.isLt; change v.val < (circFam a).normalizeFanout.nWires at this; omega
      have hy : ((List.finRange ((circFam a).normalizeFanout.toConcreteBTN.incL v).length).map y).length ≤
          (circFam a).normalizeFanout.edgeCount := by
        rw [List.length_map, List.length_finRange, ← (circFam a).normalizeFanout.edgeCount_toConcreteBTN]
        unfold Model.ConcreteBTN.incL Model.ConcreteBTN.edgeCount
        exact le_trans (List.length_filter_le _ _) (by simp [List.length_finRange])
      have hr := (tensStrict.runs (a, (false, (v.val, (List.finRange _).map y)))).mono
        (hTens a false v.val _ hv hy).1 (hTens a false v.val _ hv hy).2
      rw [evalRawTensorCore_left] at hr; exact hr
    tensorRunsR := fun a v y => by
      have hv : v.val < (circFam a).normalizeFanout.nWires + (circFam a).normalizeFanout.gates.length := by
        have := v.isLt; change v.val < (circFam a).normalizeFanout.gates.length at this; omega
      have hy : ((List.finRange ((circFam a).normalizeFanout.toConcreteBTN.incR v).length).map y).length ≤
          (circFam a).normalizeFanout.edgeCount := by
        rw [List.length_map, List.length_finRange, ← (circFam a).normalizeFanout.edgeCount_toConcreteBTN]
        unfold Model.ConcreteBTN.incR Model.ConcreteBTN.edgeCount
        exact le_trans (List.length_filter_le _ _) (by simp [List.length_finRange])
      have hr := (tensStrict.runs (a, (true, (v.val, (List.finRange _).map y)))).mono
        (hTens a true v.val _ hv hy).1 (hTens a true v.val _ hv hy).2
      rw [evalRawTensorCore_right] at hr; exact hr }

/-- **Universal Circuit-Family BTN Oracle Adapter (`contractCircuitFamilyTM2`)**:
Given ANY covered (`AllWiresUsed`), nonempty, polynomial-vertex, linear-edge, linear-precision
`CircuitDesc` family computed by a polynomial-time `TM2Spec eInst circuitDescEnc circFam`,
invokes `hBTN : Model.BTNOracleTM2` and lifts the resulting `TM2IODiscipline` machine via
`TM2Spec.of_perInstanceOutputs` into a genuine
`TM2Spec eInst natEnc (fun a => (circFam a).evalWireSum.val)` running in subexponential bit time
`A_t * (size a)^d_t * 2^(c_t * size a / √(log (size a)))` and `poly(size a)` working space. -/
theorem contractCircuitFamilyTM2
    (hBTN : Model.BTNOracleTM2)
    {α : Type} {eInst : α → List Bool} (size : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (circFam : α → CircuitDesc) (M_circ : TM2Spec eInst circuitDescEnc circFam)
    (tC tD sC sD : ℕ)
    (hCircT : ∀ a, M_circ.timeOf a ≤ tC * (size a) ^ tD)
    (hCircS : ∀ a, M_circ.spaceOf a ≤ sC * (size a) ^ sD)
    (hCov : ∀ a, (circFam a).AllWiresUsed)
    (hNonempty : ∀ a, 0 < (circFam a).nWires ∨ 0 < (circFam a).gates.length)
    (vC vD : ℕ) (hVert : ∀ a, (circFam a).nWires + (circFam a).gates.length ≤ vC * (size a) ^ vD)
    (hP_pos : ∀ a, 1 ≤ (circFam a).P)
    (C : ℝ) (hC : 0 < C)
    (hEdge : ∀ a, ((circFam a).normalizeFanout.edgeCount : ℝ) ≤ C * (size a : ℝ))
    (hDeg : ∀ a, ((circFam a).normalizeFanout.toConcreteBTN).maxDegree ≤ ⌈((size a : ℝ) ^ (9 / 10 : ℝ))⌉₊)
    (hP_lin : ∀ a, ((circFam a).P : ℝ) ≤ C * (size a : ℝ)) :
    ∃ (M : TM2Spec eInst natEnc (fun a => (circFam a).evalWireSum.val))
      (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      Model.TM2IODiscipline M.tm ∧
      ∀ a : α,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
        M.spaceOf a ≤ A_s * (size a) ^ d_s := by
  let F := btnFam_of_circuitFamily size hSize inLenC inLenD hInLen circFam M_circ tC tD sC sD
    hCircT hCircS hNonempty vC vD hVert hP_pos
  have hF_edge : ∀ a, ((F.net a).edgeCount : ℝ) ≤ C * (F.size a : ℝ) := fun a => by
    change (((circFam a).normalizeFanout.toConcreteBTN).edgeCount : ℝ) ≤ C * (size a : ℝ)
    rw [(circFam a).normalizeFanout.edgeCount_toConcreteBTN]; exact hEdge a
  have hF_deg : ∀ a, (F.net a).maxDegree ≤ ⌈((F.size a : ℝ) ^ (9 / 10 : ℝ))⌉₊ := hDeg
  have hF_P : ∀ a, (F.P a : ℝ) ≤ C * (F.size a : ℝ) := fun a => by
    change ((circFam a).normalizeFanout.P : ℝ) ≤ C * (size a : ℝ)
    rw [(circFam a).normalizeFanout_P]; exact hP_lin a
  obtain ⟨M_ora, c_t, A_t, d_t, A_s, d_s, hc_pos, hIO, hRuns⟩ := hBTN α eInst F C hC hF_edge hF_deg hF_P
  let T : α → ℕ := fun a => Classical.choose (hRuns a)
  let S : α → ℕ := fun a => Classical.choose (Classical.choose_spec (hRuns a))
  have hTS : ∀ a,
      Nonempty (TM2OutputsInTimeSpace M_ora.tm
        ((eInst a).map M_ora.inputAlphabet.invFun)
        (some ((natEnc (circFam a).evalWireSum.val).map M_ora.outputAlphabet.invFun))
        (T a) (S a)) ∧
      (T a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
      S a ≤ A_s * (size a) ^ d_s := fun a => by
    have hsp := Classical.choose_spec (Classical.choose_spec (hRuns a))
    have hval : (F.net a).contraction.val = (circFam a).evalWireSum.val := by
      change ((circFam a).normalizeFanout.toConcreteBTN).contraction.val = (circFam a).evalWireSum.val
      rw [(circFam a).normalizeFanout_contraction (hCov a)]
      have hcast := zmod_cast_val (congrArg (fun k => 2 ^ k) (circFam a).normalizeFanout_P.symm)
        ((circFam a).toConcreteBTN).contraction
      rw [hcast, (circFam a).contraction_eq_wire_sum (hCov a)]
    rcases hsp with ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [← hval]; exact h1
  let M : TM2Spec eInst natEnc (fun a => (circFam a).evalWireSum.val) :=
    TM2Spec.of_perInstanceOutputs M_ora hIO T S (fun a => (hTS a).1)
  -- Bound `M.spaceOf a = S a + (eInst a).length + (natEnc (circFam a).evalWireSum.val).length`.
  let C_nat := ⌈C⌉₊ + 1
  let d_s' := max (max d_s inLenD) 1
  let A_s' := A_s + inLenC + C_nat + 1
  refine ⟨M, c_t, A_t, d_t, A_s', d_s', hc_pos, hIO, fun a => ⟨(hTS a).2.1, ?_⟩⟩
  change S a + (eInst a).length + (natEnc (circFam a).evalWireSum.val).length ≤ A_s' * (size a) ^ d_s'
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hOutLen : (natEnc (circFam a).evalWireSum.val).length ≤ (circFam a).P := by
    have : NeZero (2 ^ (circFam a).P) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
    have hlt : (circFam a).evalWireSum.val < 2 ^ (circFam a).P := ZMod.val_lt _
    by_cases h0 : (circFam a).evalWireSum.val = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog : Nat.log 2 (circFam a).evalWireSum.val < (circFam a).P :=
        (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt
      have hlen := natLog2_eq_natEnc_length_sub_one (circFam a).evalWireSum.val
      omega
  have hPle : (circFam a).P ≤ C_nat * size a := by
    have h1 := hP_lin a
    have h2 : C ≤ (C_nat : ℝ) := by
      have := Nat.le_ceil C; dsimp only [C_nat]; push_cast; linarith
    have h3 : ((circFam a).P : ℝ) ≤ ((C_nat * size a : ℕ) : ℝ) := by
      push_cast; nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) (size a)]
    exact Nat.cast_le.mp h3
  have hp1 : (size a) ^ d_s ≤ (size a) ^ d_s' := Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hp2 : (size a) ^ inLenD ≤ (size a) ^ d_s' := Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hp3 : size a ≤ (size a) ^ d_s' := by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_right (max d_s inLenD) 1)
  have hS := (hTS a).2.2
  have hIn := hInLen a
  dsimp only [A_s']
  nlinarith only [hS, hIn, hOutLen, hPle, hp1, hp2, hp3]

end PrimeDirichletTM2.TM2.BTNEngine
