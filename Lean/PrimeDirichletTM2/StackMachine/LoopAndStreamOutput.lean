import PrimeDirichletTM2.StackMachine.Composition

/-!
# Iterative `TM2Spec.loop` & Zero-Buffer `TM2Spec.streamOut` Combinators

Completes the closed `TM2Spec` combinator algebra with:
1. `TM2Spec.loop`: well-founded iterative loop (`step : α → α ⊕ β`) reusing a single working stack
   across all iterations (`time = ∑ step_times`, `totalSpace = max step_spaces`).
2. `TM2Spec.streamOut`: top-level streaming machine (`step : S → (S × List outΓ) ⊕ List outΓ`)
   that appends each emitted chunk **directly onto the output stack `k₁`**, achieving peak host
   working space `max_j (step_space_j + |chunk_j|)` — **completely independent of the total
   accumulated output length on `k₁`**!
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### Loop Termination Trace (`LoopTrace`) -/

/-- Exact trace witnessing termination of `step : α → α ⊕ β` starting from `a` in `k + 1` steps,
ending at `final : β`, with accumulated time and peak space bounds. -/
inductive LoopTrace {α β : Type} (step : α → α ⊕ β) (T S : α → ℕ) :
    α → β → ℕ → ℕ → Prop
  | done {a : α} {b : β} (h : step a = .inr b) :
      LoopTrace step T S a b (T a) (S a)
  | more {a a' : α} {b : β} {t s : ℕ}
      (h : step a = .inl a')
      (rest : LoopTrace step T S a' b t s) :
      LoopTrace step T S a b (T a + t) (max (S a) s)

/-! ### Combinator 3: Tight-Space Iterative Loop (`TM2Spec.loop`) -/

private inductive LoopK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype LoopK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def loopΓ : LoopK → Type := fun _ => Bool

/-- Host register for `TM2Spec.loop`: `(optSym, continueFlag)`. -/
private abbrev Loopσ := Option Bool × Bool

private def loopSl : Slot Loopσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- **Tight-Space Iterative Loop (`TM2Spec.loop`):**
Given `M : TM2Spec ea (sumBitEnc ea eb) step` and a `LoopTrace` witnessing termination from every
`a : α` to `final a : β` with accumulated step-cost `totalT a` and peak step-space `peakS a`,
constructs a `TM2Spec ea eb final` that reuses a single working stack across all iterations! -/
noncomputable def TM2Spec.loop
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step)
    (totalT peakS : α → ℕ)
    (htrace : ∀ a,
      LoopTrace step
        (fun x => 2 * M.timeOf x + 4 * (ea x).length + 4 * (match step x with
          | .inl x' => (ea x').length | .inr b => (eb b).length) + 12)
        (fun x => max (M.spaceOf x) (max (ea x).length (match step x with
          | .inl x' => (ea x').length | .inr b => (eb b).length)))
        a (final a) (totalT a) (peakS a)) :
    TM2Spec ea eb final := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  letI : Inhabited (FamΓ loopΓ subs (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ loopΓ subs (.inl .kOut)) := ⟨false⟩
  letI : Inhabited (FamΓ loopΓ subs (.inr ⟨(), M.tm.k₀⟩)) := ⟨M.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ Loopσ subs) (FamΓ loopΓ subs (.inl .kIn)) :=
    loopSl.liftFamEquiv (Equiv.refl Bool)
  let slTmp : Slot (Famσ Loopσ subs) (FamΓ loopΓ subs (.inl .kTmp)) :=
    loopSl.liftFamEquiv (Equiv.refl Bool)
  let slOutSub : Slot (Famσ Loopσ subs) (FamΓ loopΓ subs (.inr ⟨(), M.tm.k₁⟩)) :=
    loopSl.liftFamEquiv M.outputAlphabet
  -- Pop tag bit from M.tm.k₁: `false` => continue (`flag = true`), `true` => stop (`flag = false`)
  let popTagAct : Action (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    .pop (.inr ⟨(), M.tm.k₁⟩)
      (fun v o =>
        let isCont : Bool :=
          match o with
          | some x => !(M.outputAlphabet x)
          | none => false
        ((none, isCont), v.2))
      .done
  let setContAct : Action (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    .load (fun v => ((none, true), v.2)) .done
  let prog : Prog Unit (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    -- Load initial input `kIn -> kTmp -> M.k₀`, set continue flag = true
    .seq (transferMapStackProg (.inl LoopK.kIn) (.inl LoopK.kTmp) _root_.id slIn)
    (.seq (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
    (.seq (.act setContAct)
    (.seq
      (.loop (fun v => v.1.2)
        -- Run M, pop tag bit into flag; if continue, feed M.k₁ -> kTmp -> M.k₀
        (.seq (runFamilyProg subs ())
        (.seq (.act popTagAct)
        (.cond (fun v => v.1.2)
          (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
                (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp))
          (.act .done)))))
      -- Loop exited with flag = false and final output on M.k₁: move M.k₁ -> kTmp -> kOut!
      (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
            (transferMapStackProg (.inl LoopK.kTmp) (.inl LoopK.kOut) _root_.id slTmp)))))
  refine TM2Spec.of_stackProg
    (K := FamK LoopK subs) (Γ := FamΓ loopΓ subs) (σ := Famσ Loopσ subs) (P := Unit)
    ea eb final (.inl .kIn) (.inl .kOut) ((none, false), none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨⟨runFamilyProg_noPush subs () LoopK.kIn,
        ⟨trivial,
        ⟨⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          transferMapStackProg_noPush _ _ _ (by simp) _ _⟩,
         trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
       transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨⟨runFamilyProg_noPop subs () LoopK.kOut,
        ⟨⟨Sum.inr_ne_inl, trivial⟩,
        ⟨⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
          transferMapStackProg_noPop _ _ _ (by simp) _ _⟩,
         trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
       transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩⟩)
    (fun a => 4 * (ea a).length + totalT a + 4 * (eb (final a)).length + 12)
    0
    (fun a => max (peakS a) (max (ea a).length (eb (final a)).length))
    (fun a => ?_)
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let hNil : ∀ k : LoopK, List (loopΓ k) := fun _ => []
  have hfilt : (Finset.univ.filter (fun k : LoopK => k ≠ LoopK.kIn ∧ k ≠ LoopK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws_hNil : ∀ v : Loopσ,
      storeWorkSpace LoopK.kIn LoopK.kOut (⟨v, hNil⟩ : Store loopΓ Loopσ) = 0 := by
    intro v; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]; rfl
  -- Main loop induction directly on `LoopTrace`!
  let loopProg : Prog Unit (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    .loop (fun v => v.1.2)
      (.seq (runFamilyProg subs ())
      (.seq (.act popTagAct)
      (.cond (fun v => v.1.2)
        (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
              (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp))
        (.act .done))))
  have hloop_main : ∀ {x : α} {b : β} {t s : ℕ},
      LoopTrace step
        (fun z => 2 * M.timeOf z + 4 * (ea z).length + 4 * (match step z with
          | .inl z' => (ea z').length | .inr b' => (eb b').length) + 12)
        (fun z => max (M.spaceOf z) (max (ea z).length (match step z with
          | .inl z' => (ea z').length | .inr b' => (eb b').length)))
        x b t s →
      RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog) loopProg
        ⟨((none, true), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (initList M.tm ((ea x).map M.inputAlphabet.invFun)).stk)⟩
        (t + 1) 0 s
        ⟨((none, false), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm ((eb b).map M.outputAlphabet.invFun)).stk)⟩ := by
    intro x b t s htr
    induction htr with
    | @done x b hstep =>
      set encIn := (ea x).map M.inputAlphabet.invFun
      set encOutFull := (sumBitEnc ea eb (step x)).map M.outputAlphabet.invFun
      set encOutTail := (eb b).map M.outputAlphabet.invFun
      rcases M.runs x with ⟨hM, hspM⟩
      have hfull_eq : encOutFull = M.outputAlphabet.invFun true :: encOutTail := by
        simp [encOutFull, encOutTail, hstep, sumBitEnc]
      set Sx : ℕ := max (M.spaceOf x) (max (ea x).length (match step x with
        | .inl x' => (ea x').length | .inr b' => (eb b').length))
      -- 1. run M
      have rM : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (runFamilyProg subs ())
          ⟨((none, true), none), combineFamStk subs hNil
            (Function.update (emptyFamStk subs) () (initList M.tm encIn).stk)⟩
          (2 * M.timeOf x + 2) 0 Sx
          ⟨((none, true), none), combineFamStk subs hNil
            (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩ := by
        have hr := runFamilyProg_spec (K := LoopK) (Γ := loopΓ) (σ := Loopσ)
          subs () LoopK.kIn LoopK.kOut (fun _ => prog) (none, true) hNil hM hspM
        rw [hws_hNil, zero_add] at hr
        exact hr.mono le_rfl le_rfl (le_max_left _ _)
      -- 2. popTagAct pops `true` -> flag becomes `false`, tail is `encOutTail`
      let sAfterM : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, true), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩
      let sAfterPop : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, false), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutTail).stk)⟩
      have hpop_eq : popTagAct.run sAfterM = sAfterPop := by
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [sAfterM, combineFamStk, haltList, hfull_eq, Equiv.invFun_as_coe]
        · funext j; rcases j with k | ⟨⟨⟩, k⟩
          · simp [sAfterM, combineFamStk, Function.update]
          · by_cases hk : k = M.tm.k₁
            · subst k
              simp [sAfterM, combineFamStk, haltList, hfull_eq, Function.update]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [sAfterM, combineFamStk, haltList, Function.update, hk, hne]
      have hws_afterM : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) sAfterM ≤ Sx := rM.end_le_space
      have hws_afterPop : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) sAfterPop ≤ Sx := by
        rw [← hpop_eq]
        exact le_trans (storeWorkSpace_pop_le sAfterM _ (.inr ⟨(), M.tm.k₁⟩)) hws_afterM
      have rPop : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (.act popTagAct) sAfterM 1 0 Sx sAfterPop := by
        rw [← hpop_eq]
        exact RunsWithin.act_le popTagAct sAfterM hws_afterM (by rw [hpop_eq]; exact hws_afterPop)
      -- 3. cond takes false branch (.act .done)
      have rCond : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (.cond (fun v => v.1.2)
            (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
                  (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp))
            (.act .done))
          sAfterPop 2 0 Sx sAfterPop :=
        (RunsWithin.cond_false rfl (RunsWithin.act_le .done sAfterPop hws_afterPop hws_afterPop)).mono
          le_rfl le_rfl le_rfl
      -- 4. loop exits on flag = false
      have rExit : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          loopProg sAfterPop 1 0 Sx sAfterPop :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws_afterPop
      have rBody := rM.seq (rPop.seq rCond)
      exact (RunsWithin.loop_true rfl rBody rExit).mono (by omega) (by simp) (by simp)
    | @more x x' b t' s' hstep rest ih =>
      set encIn := (ea x).map M.inputAlphabet.invFun
      set encOutFull := (sumBitEnc ea eb (step x)).map M.outputAlphabet.invFun
      set encNextOut := (ea x').map M.outputAlphabet.invFun
      set encNextIn := (ea x').map M.inputAlphabet.invFun
      rcases M.runs x with ⟨hM, hspM⟩
      have hfull_eq : encOutFull = M.outputAlphabet.invFun false :: encNextOut := by
        simp [encOutFull, encNextOut, hstep, sumBitEnc]
      set Sx : ℕ := max (M.spaceOf x) (max (ea x).length (match step x with
        | .inl z' => (ea z').length | .inr b' => (eb b').length))
      -- 1. run M
      have rM : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (runFamilyProg subs ())
          ⟨((none, true), none), combineFamStk subs hNil
            (Function.update (emptyFamStk subs) () (initList M.tm encIn).stk)⟩
          (2 * M.timeOf x + 2) 0 Sx
          ⟨((none, true), none), combineFamStk subs hNil
            (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩ := by
        have hr := runFamilyProg_spec (K := LoopK) (Γ := loopΓ) (σ := Loopσ)
          subs () LoopK.kIn LoopK.kOut (fun _ => prog) (none, true) hNil hM hspM
        rw [hws_hNil, zero_add] at hr
        exact hr.mono le_rfl le_rfl (le_max_left _ _)
      -- 2. popTagAct pops `false` -> flag stays `true`, tail is `encNextOut`
      let sAfterM : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, true), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩
      let sAfterPop : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, true), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm encNextOut).stk)⟩
      have hpop_eq : popTagAct.run sAfterM = sAfterPop := by
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [sAfterM, combineFamStk, haltList, hfull_eq, Equiv.invFun_as_coe]
        · funext j; rcases j with k | ⟨⟨⟩, k⟩
          · simp [sAfterM, combineFamStk, Function.update]
          · by_cases hk : k = M.tm.k₁
            · subst k
              simp [sAfterM, combineFamStk, haltList, hfull_eq, Function.update]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [sAfterM, combineFamStk, haltList, Function.update, hk, hne]
      have hws_afterM : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) sAfterM ≤ Sx := rM.end_le_space
      have hws_afterPop : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) sAfterPop ≤ Sx := by
        rw [← hpop_eq]
        exact le_trans (storeWorkSpace_pop_le sAfterM _ (.inr ⟨(), M.tm.k₁⟩)) hws_afterM
      have rPop : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (.act popTagAct) sAfterM 1 0 Sx sAfterPop := by
        rw [← hpop_eq]
        exact RunsWithin.act_le popTagAct sAfterM hws_afterM (by rw [hpop_eq]; exact hws_afterPop)
      -- 3. cond takes true branch: M.k₁ -> kTmp -> M.k₀
      let hTmpNext : ∀ k : LoopK, List (loopΓ k) := fun k => match k with | .kTmp => (ea x').reverse | _ => []
      let sMid : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, true), none), combineFamStk subs hTmpNext (emptyFamStk subs)⟩
      let sNext : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
        ⟨((none, true), none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (initList M.tm encNextIn).stk)⟩
      have rT1 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
          sAfterPop (2 * (ea x').length + 2) 0 Sx sMid := by
        have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
          (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) Sum.inr_ne_inl M.outputAlphabet slOutSub sAfterPop
        have hlen : (sAfterPop.stk (.inr ⟨(), M.tm.k₁⟩)).length = (ea x').length := by
          change ((Function.update (emptyFamStk subs) () (haltList M.tm encNextOut).stk) () M.tm.k₁).length = _
          simp [haltList, encNextOut]
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK LoopK subs) ≠ .inl LoopK.kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK LoopK subs) ≠ .inl LoopK.kOut) ∨
            (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kIn ∨
            (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws_afterPop) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sAfterPop, hNil, hTmpNext, combineFamStk, haltList, encNextOut,
            Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [sAfterPop, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have hws_sMid : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) sMid ≤ Sx := rT1.end_le_space
      have rT2 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
          sMid (2 * (ea x').length + 2) 0 Sx sNext := by
        have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
          (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr M.inputAlphabet.invFun slTmp sMid
        have hlen : (sMid.stk (.inl LoopK.kTmp)).length = (ea x').length := by
          change (hTmpNext LoopK.kTmp).length = _; simp [hTmpNext]
        have hcond : ((Sum.inl LoopK.kTmp : FamK LoopK subs) ≠ .inl LoopK.kIn ∧
            (Sum.inl LoopK.kTmp : FamK LoopK subs) ≠ .inl LoopK.kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK LoopK subs) = .inl LoopK.kIn ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK LoopK subs) = .inl LoopK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws_sMid) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sMid, hTmpNext, hNil, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k
            simp [sMid, hTmpNext, combineFamStk, emptyFamStk, initList, encNextIn, Function.update,
              List.map_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [sMid, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      have rCond := RunsWithin.cond_true (f := fun v => v.1.2) (q := .act .done) rfl (rT1.seq rT2)
      have rBody := rM.seq (rPop.seq rCond)
      have rAll := RunsWithin.loop_true rfl rBody ih
      refine rAll.mono ?_ (by simp) (by simp [Sx])
      rw [hstep]; dsimp only; omega
  -- Assemble prologue + loop + epilogue!
  set la := ea a
  set lb := eb (final a)
  set S : ℕ := max (peakS a) (max la.length lb.length)
  let h0 : ∀ k : LoopK, List (loopΓ k) := fun k => match k with | .kIn => la | _ => []
  let h1t : ∀ k : LoopK, List (loopΓ k) := fun k => match k with | .kTmp => la.reverse | _ => []
  let h2t : ∀ k : LoopK, List (loopΓ k) := fun k => match k with | .kTmp => lb.reverse | _ => []
  let hOut : ∀ k : LoopK, List (loopΓ k) := fun k => match k with | .kOut => lb | _ => []
  let s0 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs h0 (emptyFamStk subs)⟩
  let s1 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs h1t (emptyFamStk subs)⟩
  let s2 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs hNil
      (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
  let s3 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, true), none), combineFamStk subs hNil
      (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
  let s4 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs hNil
      (Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk)⟩
  let s5 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs h2t (emptyFamStk subs)⟩
  let s6 : Store (FamΓ loopΓ subs) (Famσ Loopσ subs) :=
    ⟨((none, false), none), combineFamStk subs hOut (emptyFamStk subs)⟩
  have hs0_eq : initStore (K := FamK LoopK subs) (Γ := FamΓ loopΓ subs)
      (.inl LoopK.kIn) (((none, false), none) : Famσ Loopσ subs)
      (la.map (Equiv.refl Bool : Bool ≃ FamΓ loopΓ subs (.inl LoopK.kIn))) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h0, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have hs6_eq : s6 = haltStore (K := FamK LoopK subs) (Γ := FamΓ loopΓ subs)
      (.inl LoopK.kOut) (((none, false), none) : Famσ Loopσ subs)
      (lb.map (Equiv.refl Bool : Bool ≃ FamΓ loopΓ subs (.inl LoopK.kOut))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [hOut, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  -- Prologue: kIn -> kTmp -> M.k₀ -> setContAct
  have rP1 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl LoopK.kIn) (.inl LoopK.kTmp) _root_.id slIn)
      s0 (2 * la.length + 2) 0 S s1 := by
    have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
      (.inl LoopK.kIn) (.inl LoopK.kTmp) (by simp) _root_.id slIn s0
    have hws : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty]
      unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]; rfl
    have hlen : (s0.stk (.inl LoopK.kIn)).length = la.length := rfl
    have hcond : ¬ (((Sum.inl LoopK.kIn : FamK LoopK subs) ≠ .inl LoopK.kIn ∧
        (Sum.inl LoopK.kIn : FamK LoopK subs) ≠ .inl LoopK.kOut) ∨
        (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kIn ∨
        (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kOut) := by simp
    simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s0, h0, h1t, combineFamStk, Function.update]
    · simp [s0, combineFamStk, Function.update]
  have rP2 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
      s1 (2 * la.length + 2) 0 S s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
      (.inl LoopK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr M.inputAlphabet.invFun slTmp s1
    have hws : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s1 ≤ S := rP1.end_le_space
    have hlen : (s1.stk (.inl LoopK.kTmp)).length = la.length := by
      change (h1t LoopK.kTmp).length = _; simp [h1t]
    have hcond : ((Sum.inl LoopK.kTmp : FamK LoopK subs) ≠ .inl LoopK.kIn ∧
        (Sum.inl LoopK.kTmp : FamK LoopK subs) ≠ .inl LoopK.kOut) ∨
        (Sum.inr ⟨(), M.tm.k₀⟩ : FamK LoopK subs) = .inl LoopK.kIn ∨
        (Sum.inr ⟨(), M.tm.k₀⟩ : FamK LoopK subs) = .inl LoopK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s1, h1t, hNil, combineFamStk, Function.update]
    · by_cases hk : k = M.tm.k₀
      · subst k
        simp [s1, h1t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
      · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
          intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  have rP3 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      (.act setContAct) s2 1 0 S s3 :=
    RunsWithin.act_le setContAct s2 rP2.end_le_space (by
      change storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s3 ≤ S
      have : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s3 =
          storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s2 := rfl
      rw [this]; exact rP2.end_le_space)
  -- Main loop
  have rLoop : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      loopProg s3 (totalT a + 1) 0 S s4 :=
    (hloop_main (htrace a)).mono le_rfl le_rfl (le_max_left _ _)
  -- Epilogue: M.k₁ -> kTmp -> kOut
  have rE1 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) M.outputAlphabet slOutSub)
      s4 (2 * lb.length + 2) 0 S s5 := by
    have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
      (.inr ⟨(), M.tm.k₁⟩) (.inl LoopK.kTmp) Sum.inr_ne_inl M.outputAlphabet slOutSub s4
    have hws : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s4 ≤ S := rLoop.end_le_space
    have hlen : (s4.stk (.inr ⟨(), M.tm.k₁⟩)).length = lb.length := by
      change ((Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk) () M.tm.k₁).length = _
      simp [haltList]
    have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK LoopK subs) ≠ .inl LoopK.kIn ∧
        (Sum.inr ⟨(), M.tm.k₁⟩ : FamK LoopK subs) ≠ .inl LoopK.kOut) ∨
        (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kIn ∨
        (Sum.inl LoopK.kTmp : FamK LoopK subs) = .inl LoopK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s4, hNil, h2t, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
    · by_cases hk : k = M.tm.k₁
      · subst k; simp [combineFamStk, emptyFamStk, Function.update]
      · have hne : (Sum.inr ⟨(), k⟩ : FamK LoopK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
          intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        simp [s4, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  have rE2 : RunsWithin (.inl LoopK.kIn) (.inl LoopK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl LoopK.kTmp) (.inl LoopK.kOut) _root_.id slTmp)
      s5 (2 * lb.length + 2) 0 S s6 := by
    have hr := transferMapStackProg_spec (k₀ := .inl LoopK.kIn) (k₁ := .inl LoopK.kOut) (body := fun _ => prog)
      (.inl LoopK.kTmp) (.inl LoopK.kOut) (by simp) _root_.id slTmp s5
    have hws : storeWorkSpace (.inl LoopK.kIn) (.inl LoopK.kOut) s5 ≤ S := rE1.end_le_space
    have hlen : (s5.stk (.inl LoopK.kTmp)).length = lb.length := by
      change (h2t LoopK.kTmp).length = _; simp [h2t]
    simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s5, h2t, hOut, combineFamStk, Function.update]
    · simp [s5, combineFamStk, Function.update]
  rw [hs0_eq, ← hs6_eq]
  have rAll := rP1.seq (rP2.seq (rP3.seq (rLoop.seq (rE1.seq rE2))))
  exact rAll.mono (by omega) (by simp) (by simp)

/-! ### Combinator 4: Zero-Buffer Streaming Output (`TM2Spec.streamOut`) -/

/-- Encoding for one streaming step's output over `Bool ⊕ outΓ`:
- `.inl (st', chunk)` encodes `chunk.reverse` as `Sum.inr`, followed by `Sum.inl false`,
  followed by `es st'` as `Sum.inl`.
- `.inr finalChunk` encodes `finalChunk.reverse` as `Sum.inr`, followed by `Sum.inl true`.
Popping `Sum.inr` symbols directly onto the host output stack `kOut` prepends `chunk` in exact
forward order with ZERO working-space buffering! -/
def streamStepEnc {S outΓ : Type} (es : S → List Bool) :
    (S × List outΓ) ⊕ List outΓ → List (Bool ⊕ outΓ)
  | .inl (st', chunk) => chunk.reverse.map Sum.inr ++ [Sum.inl false] ++ (es st').map Sum.inl
  | .inr finalChunk => finalChunk.reverse.map Sum.inr ++ [Sum.inl true]

/-- Trace witnessing termination of a streaming loop `step : S → (S × List outΓ) ⊕ List outΓ`.
Each step prepends its emitted chunk onto the accumulated output stack `kOut`, so
`more` produces `outRest ++ chunk` (emit segments from last to first to obtain forward order). -/
inductive StreamTrace {S outΓ : Type} (step : S → (S × List outΓ) ⊕ List outΓ)
    (T Sp : S → ℕ) : S → List outΓ → ℕ → ℕ → Prop
  | done {st : S} {chunk : List outΓ} (h : step st = .inr chunk) :
      StreamTrace step T Sp st chunk (T st) (Sp st)
  | more {st st' : S} {chunk outRest : List outΓ} {t sp : ℕ}
      (h : step st = .inl (st', chunk))
      (rest : StreamTrace step T Sp st' outRest t sp) :
      StreamTrace step T Sp st (outRest ++ chunk) (T st + t) (max (Sp st) sp)

private inductive StreamK | kIn | kInTmp | kTmp | kOut deriving DecidableEq
private instance : Fintype StreamK where
  elems := {.kIn, .kInTmp, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def streamΓ (αΓ outΓ : Type) : StreamK → Type
  | .kIn => αΓ
  | .kInTmp => αΓ
  | .kTmp => Bool
  | .kOut => outΓ

/-- Host register for `TM2Spec.streamOut`: `(optSym, continueFlag, streamingChunkFlag)`. -/
private abbrev Streamσ (αΓ outΓ : Type) := Option (αΓ ⊕ Bool ⊕ outΓ) × Bool × Bool

private def streamSlIn {αΓ outΓ : Type} : Slot (Streamσ αΓ outΓ) αΓ where
  get v := match v.1 with | some (.inl x) => some x | _ => none
  set v o := (o.map .inl, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def streamSlBool {αΓ outΓ : Type} : Slot (Streamσ αΓ outΓ) Bool where
  get v := match v.1 with | some (.inr (.inl b)) => some b | _ => none
  set v o := (o.map (fun b => .inr (.inl b)), v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def streamSlStepOut {αΓ outΓ : Type} : Slot (Streamσ αΓ outΓ) (Bool ⊕ outΓ) where
  get v := match v.1 with | some (.inr x) => some x | _ => none
  set v o := (o.map .inr, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- **Zero-Buffer Streaming Output Combinator (`TM2Spec.streamOut`):**
Runs `M_init : TM2Spec ea es init` on input `a : α`, then iteratively executes
`M_step : TM2Spec es (streamStepEnc es) step`, streaming every emitted `List outΓ` chunk directly
onto the host output stack `kOut` without ever buffering accumulated output in working space!
Yields a genuine Mathlib `TM2ComputableInTimeSpace` whose peak working space is bounded purely by
`max (M_init.spaceOf a) (peakS (init a))` — completely independent of total output length on `kOut`! -/
noncomputable def TM2Spec.streamOut
    {α S αΓ outΓ : Type} [Fintype αΓ] [Fintype outΓ] [Inhabited αΓ] [Inhabited outΓ]
    {ea : α → List αΓ} {es : S → List Bool}
    {init : α → S} {step : S → (S × List outΓ) ⊕ List outΓ}
    (totalOut : α → List outΓ)
    (M_init : TM2Spec ea es init)
    (M_step : TM2Spec es (streamStepEnc es) step)
    (stepTotalT stepPeakS : S → ℕ)
    (htrace : ∀ a,
      StreamTrace step
        (fun st => 2 * M_step.timeOf st +
          2 * (match step st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match step st with | .inl (st', _) => (es st').length | .inr _ => 0) + 16)
        (fun st => max (M_step.spaceOf st)
          (match step st with | .inl (st', _) => (es st').length | .inr _ => 0))
        (init a) (totalOut a) (stepTotalT (init a)) (stepPeakS (init a)))
    (time space : ℕ → ℕ)
    (hTime : ∀ a,
      2 * M_init.timeOf a + 4 * (ea a).length + 4 * (es (init a)).length +
        stepTotalT (init a) + 16 ≤ time (ea a).length)
    (hSpace : ∀ a,
      max (M_init.spaceOf a) (max (stepPeakS (init a)) (max (ea a).length (es (init a)).length)) + 1 ≤
        space (ea a).length) :
    TM2ComputableInTimeSpace ea _root_.id totalOut := by
  let subs : Bool → FinTM2 := fun b => if b then M_step.tm else M_init.tm
  letI : Inhabited (FamΓ (streamΓ αΓ outΓ) subs (.inl .kInTmp)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (streamΓ αΓ outΓ) subs (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ (streamΓ αΓ outΓ) subs (.inl .kOut)) := ⟨(default : outΓ)⟩
  letI : Inhabited (FamΓ (streamΓ αΓ outΓ) subs (.inr ⟨false, M_init.tm.k₀⟩)) :=
    ⟨M_init.inputAlphabet.symm default⟩
  letI : Inhabited (FamΓ (streamΓ αΓ outΓ) subs (.inr ⟨true, M_step.tm.k₀⟩)) :=
    ⟨M_step.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ (Streamσ αΓ outΓ) subs) (FamΓ (streamΓ αΓ outΓ) subs (.inl .kIn)) :=
    streamSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slInTmp : Slot (Famσ (Streamσ αΓ outΓ) subs) (FamΓ (streamΓ αΓ outΓ) subs (.inl .kInTmp)) :=
    streamSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slTmp : Slot (Famσ (Streamσ αΓ outΓ) subs) (FamΓ (streamΓ αΓ outΓ) subs (.inl .kTmp)) :=
    streamSlBool.liftFamEquiv (Equiv.refl Bool)
  let slInitOut : Slot (Famσ (Streamσ αΓ outΓ) subs) (FamΓ (streamΓ αΓ outΓ) subs (.inr ⟨false, M_init.tm.k₁⟩)) :=
    streamSlBool.liftFamEquiv M_init.outputAlphabet
  let slStepOut : Slot (Famσ (Streamσ αΓ outΓ) subs) (FamΓ (streamΓ αΓ outΓ) subs (.inr ⟨true, M_step.tm.k₁⟩)) :=
    streamSlStepOut.liftFamEquiv M_step.outputAlphabet
  let setFlagsInit : Action (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .load (fun v => ((none, true, false), v.2)) .done
  let setChunkFlag : Action (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .load (fun v => ((none, v.1.2.1, true), v.2)) .done
  -- Single-step chunk streamer: pops from M_step.k₁; if `Sum.inr y`, pushes `y` onto `kOut`;
  -- if `Sum.inl doneFlag`, stops chunk loop and sets `continueFlag := !doneFlag`.
  let popChunkAct : Action (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .pop (.inr ⟨true, M_step.tm.k₁⟩)
      (fun v o =>
        match o.map M_step.outputAlphabet with
        | some (.inr y) => ((some (.inr (.inr y)), v.1.2.1, true), v.2)
        | some (.inl doneFlag) => ((none, !doneFlag, false), v.2)
        | none => ((none, false, false), v.2))
      (.branch (fun v => v.1.2.2)
        (.push (.inl StreamK.kOut)
          (fun v => match v.1.1 with | some (.inr (.inr y)) => y | _ => default)
          (.load (fun v => ((none, v.1.2.1, true), v.2)) .done))
        .done)
  let extractBit : M_step.tm.Γ M_step.tm.k₁ → Bool := fun x =>
    match M_step.outputAlphabet x with | .inl b => b | .inr _ => false
  let chunkLoop : Prog Unit (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .seq (.act setChunkFlag) (.loop (fun v => v.1.2.2) (.act popChunkAct))
  let mainLoop : Prog Unit (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .loop (fun v => v.1.2.1)
      (.seq (runFamilyProg subs true)
      (.seq chunkLoop
      (.cond (fun v => v.1.2.1)
        (.seq (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StreamK.kTmp) extractBit slStepOut)
              (transferMapStackProg (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp))
        (.act .done))))
  let prog : Prog Unit (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
    .seq (transferMapStackProg (.inl StreamK.kIn) (.inl StreamK.kInTmp) _root_.id slIn)
    (.seq (transferMapStackProg (.inl StreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) M_init.inputAlphabet.invFun slInTmp)
    (.seq (runFamilyProg subs false)
    (.seq (transferMapStackProg (.inr ⟨false, M_init.tm.k₁⟩) (.inl StreamK.kTmp) M_init.outputAlphabet slInitOut)
    (.seq (transferMapStackProg (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
    (.seq (.act setFlagsInit) mainLoop)))))
  letI : Fintype (FamΓ (streamΓ αΓ outΓ) subs (.inl .kIn)) := inferInstanceAs (Fintype αΓ)
  refine {
    tm := toFinTM2 (K := FamK StreamK subs) (Γ := FamΓ (streamΓ αΓ outΓ) subs)
      (σ := Famσ (Streamσ αΓ outΓ) subs) (P := Unit)
      (.inl .kIn) (.inl .kOut) ((none, false, false), none) (fun _ => prog) ()
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl outΓ
    time := time
    space := space
    outputsFun := fun a => ?_
  }
  have hrun : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog) prog
      (initStore (.inl StreamK.kIn) ((none, false, false), none) ((ea a).map (Equiv.refl αΓ)))
      (2 * M_init.timeOf a + 4 * (ea a).length + 4 * (es (init a)).length + stepTotalT (init a) + 14) 0
      (max (M_init.spaceOf a) (max (stepPeakS (init a)) (max (ea a).length (es (init a)).length)))
      (haltStore (.inl StreamK.kOut) ((none, false, false), none) ((totalOut a).map (Equiv.refl outΓ))) := by
    let _ := M_init.tm.kDecidableEq
    let _ := M_init.tm.kFin
    let _ := M_step.tm.kDecidableEq
    let _ := M_step.tm.kFin
    have hfilt : (Finset.univ.filter (fun k : StreamK => k ≠ StreamK.kIn ∧ k ≠ StreamK.kOut)) =
        {.kInTmp, .kTmp} := by ext k; cases k <;> simp
    let hOutOnly : List outΓ → ∀ k : StreamK, List (streamΓ αΓ outΓ k) := fun acc k =>
      match k with | .kOut => acc | _ => []
    have hws_hOutOnly : ∀ (acc : List outΓ) (v : Streamσ αΓ outΓ),
        storeWorkSpace StreamK.kIn StreamK.kOut (⟨v, hOutOnly acc⟩ : Store (streamΓ αΓ outΓ) (Streamσ αΓ outΓ)) = 0 := by
      intro acc v; unfold storeWorkSpace
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
    -- Inner chunk-streaming lemma: pops `ys.reverse.map Sum.inr ++ [Sum.inl doneFlag] ++ tail`
    -- from `M_step.k₁`, prepending `ys` onto `kOut` (`acc -> ys ++ acc`) in `2 * ys.length + 4` steps!
    have hchunk_loop : ∀ (doneFlag : Bool) (tail : List (M_step.tm.Γ M_step.tm.k₁))
        (ys acc : List outΓ) (B : ℕ),
        (ys.length + 1 + tail.length ≤ B) →
        RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.2.2) (.act popChunkAct))
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((ys.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
          (2 * ys.length + 3) 0 B
          ⟨((none, !doneFlag, false), none), combineFamStk subs (hOutOnly (ys.reverse ++ acc))
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tail).stk)⟩ := by
      intro doneFlag tail ys
      induction ys with
      | nil =>
        intro acc B hB
        let stIn : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail)).stk)⟩
        let stOut : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, !doneFlag, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tail).stk)⟩
        have hpop : popChunkAct.run stIn = stOut := by
          have hstk_val : stIn.stk (.inr ⟨true, M_step.tm.k₁⟩) =
              M_step.outputAlphabet.invFun (.inl doneFlag) :: tail := by
            simp [stIn, combineFamStk, haltList]
          dsimp only [popChunkAct, Action.run]
          rw [hstk_val]
          simp only [List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
            Equiv.apply_symm_apply, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨b, k⟩
          · simp [stIn, combineFamStk, Function.update]
          · cases b with
            | false => simp [stIn, combineFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, haltList, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
        have htot_halt : ∀ l : List (M_step.tm.Γ M_step.tm.k₁),
            totalSubSpace M_step.tm (haltList M_step.tm l).stk = l.length := by
          intro l; unfold totalSubSpace haltList
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
          have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
              (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hz, add_zero]; simp
        have hwsIn : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) stIn ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]; simp only [List.length_cons]; omega
        have hwsOut : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) stOut ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]; omega
        have r1 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.act popChunkAct) stIn 1 0 B stOut := by
          rw [← hpop]
          exact RunsWithin.act_le popChunkAct stIn hwsIn (by rw [hpop]; exact hwsOut)
        have r2 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.loop (fun v => v.1.2.2) (.act popChunkAct)) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
        exact (RunsWithin.loop_true (f := fun v => v.1.2.2) rfl r1 r2).mono
          (by simp : 1 + 1 + 1 ≤ 2 * ([] : List outΓ).length + 3)
          (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons y ys ih =>
        intro acc B hB
        let stIn : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((M_step.outputAlphabet.invFun (.inr y) ::
                ys.map (fun z => M_step.outputAlphabet.invFun (.inr z))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
        let stNext : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly (y :: acc))
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((ys.map (fun z => M_step.outputAlphabet.invFun (.inr z))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
        have hpop : popChunkAct.run stIn = stNext := by
          have hstk_val : stIn.stk (.inr ⟨true, M_step.tm.k₁⟩) =
              M_step.outputAlphabet.invFun (.inr y) ::
                (ys.map (fun z => M_step.outputAlphabet.invFun (.inr z)) ++
                  (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail)) := by
            simp [stIn, combineFamStk, haltList]
          dsimp only [popChunkAct, Action.run]
          rw [hstk_val]
          simp only [List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
            Equiv.apply_symm_apply, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [stIn, hOutOnly, combineFamStk, Function.update]
          · cases b with
            | false => simp [stIn, combineFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, haltList, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
        have htot_halt : ∀ l : List (M_step.tm.Γ M_step.tm.k₁),
            totalSubSpace M_step.tm (haltList M_step.tm l).stk = l.length := by
          intro l; unfold totalSubSpace haltList
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
          have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
              (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hz, add_zero]; simp
        have hwsIn : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) stIn ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_map] at hB ⊢; omega
        have hwsNext : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) stNext ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]
          simp only [List.length_append, List.length_map, List.length_cons] at hB ⊢; omega
        have r1 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.act popChunkAct) stIn 1 0 B stNext := by
          rw [← hpop]
          exact RunsWithin.act_le popChunkAct stIn hwsIn (by rw [hpop]; exact hwsNext)
        have rRest := ih (y :: acc) B (by simp only [List.length_cons] at hB; omega)
        have hrev : ys.reverse ++ (y :: acc) = (y :: ys).reverse ++ acc := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at rRest
        exact (RunsWithin.loop_true rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    -- Main outer loop induction on `StreamTrace`!
    have hmain_loop : ∀ {st : S} {out : List outΓ} {t sp : ℕ},
        StreamTrace step
          (fun z => 2 * M_step.timeOf z +
            2 * (match step z with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
            4 * (match step z with | .inl (z', _) => (es z').length | .inr _ => 0) + 16)
          (fun z => max (M_step.spaceOf z)
            (match step z with | .inl (z', _) => (es z').length | .inr _ => 0))
          st out t sp →
        ∀ (acc : List outΓ),
          RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog) mainLoop
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm ((es st).map M_step.inputAlphabet.invFun)).stk)⟩
            (t + 1) 0 sp
            ⟨((none, false, false), none), combineFamStk subs (hOutOnly (out ++ acc)) (emptyFamStk subs)⟩ := by
      intro st out t sp htr
      induction htr with
      | @done st ch hstep =>
        intro acc
        set encIn := (es st).map M_step.inputAlphabet.invFun
        set encOut := (streamStepEnc es (step st)).map M_step.outputAlphabet.invFun
        rcases M_step.runs st with ⟨hM, hspM⟩
        set Sst : ℕ := max (M_step.spaceOf st) (match step st with | .inl (st', _) => (es st').length | .inr _ => 0)
        have rM : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (runFamilyProg subs true)
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm encIn).stk)⟩
            (2 * M_step.timeOf st + 2) 0 Sst
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩ := by
          have hr := runFamilyProg_spec (K := StreamK) (Γ := streamΓ αΓ outΓ) (σ := Streamσ αΓ outΓ)
            subs true StreamK.kIn StreamK.kOut (fun _ => prog) (none, true, false) (hOutOnly acc) hM hspM
          rw [hws_hOutOnly, zero_add] at hr
          exact hr.mono le_rfl le_rfl (le_max_left _ _)
        -- Notice `encOut = ch.reverse.map (M_step.outputAlphabet.invFun ∘ .inr) ++ [M_step.outputAlphabet.invFun (.inl true)]`
        have hencOut : encOut = (ch.reverse.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
            [M_step.outputAlphabet.invFun (.inl true)] := by
          simp [encOut, hstep, streamStepEnc, List.map_append, List.map_map, Function.comp_def]
        have hlen_le : ch.reverse.length + 1 + 0 ≤ Sst := by
          have hhalt_sp := hspM hM.steps le_rfl (haltList M_step.tm encOut) hM.evals_in_steps
          have htot_halt : totalSubSpace M_step.tm (haltList M_step.tm encOut).stk = encOut.length := by
            unfold totalSubSpace haltList
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
            have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
                (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                  (fun h => by rw [h]; exact encOut) (fun _ => [])).length = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hz, add_zero]; simp
          rw [htot_halt, hencOut] at hhalt_sp
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hhalt_sp
          dsimp only [Sst]; omega
        -- setChunkFlag + chunkLoop
        let sAfterM : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        let sFlag : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        have hwsM : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) sAfterM ≤ Sst := rM.end_le_space
        have rFlag : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.act setChunkFlag) sAfterM 1 0 Sst sFlag :=
          RunsWithin.act_le setChunkFlag sAfterM hwsM hwsM
        have rChunk := hchunk_loop true [] ch.reverse acc Sst hlen_le
        rw [← hencOut, List.reverse_reverse] at rChunk
        have hhalt_nil : Function.update (emptyFamStk subs) true (haltList M_step.tm []).stk = emptyFamStk subs := by
          funext b k
          cases b with
          | false => simp [Function.update, emptyFamStk]
          | true =>
            simp only [Function.update_self, haltList, emptyFamStk]
            by_cases hk : k = M_step.tm.k₁
            · subst k; simp
            · simp [hk]
        rw [hhalt_nil] at rChunk
        let sDone : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, false, false), none), combineFamStk subs (hOutOnly (ch ++ acc)) (emptyFamStk subs)⟩
        have hwsDone : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) sDone ≤ Sst := rChunk.end_le_space
        have rCond : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.cond (fun v => v.1.2.1)
              (.seq (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StreamK.kTmp) extractBit slStepOut)
                    (transferMapStackProg (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp))
              (.act .done))
            sDone 2 0 Sst sDone :=
          RunsWithin.cond_false rfl (RunsWithin.act_le .done sDone hwsDone hwsDone)
        have rExit : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            mainLoop sDone 1 0 Sst sDone :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsDone
        have rBody := rM.seq ((rFlag.seq rChunk).seq rCond)
        refine (RunsWithin.loop_true rfl rBody rExit).mono ?_ (by simp) (by simp)
        rw [hstep]; simp only [List.length_reverse]; omega
      | @more st st' ch outRest t' sp' hstep rest ih =>
        intro acc
        set encIn := (es st).map M_step.inputAlphabet.invFun
        set encOut := (streamStepEnc es (step st)).map M_step.outputAlphabet.invFun
        set tailBits : List (M_step.tm.Γ M_step.tm.k₁) :=
          (es st').map (fun b => M_step.outputAlphabet.invFun (.inl b))
        rcases M_step.runs st with ⟨hM, hspM⟩
        set Sst : ℕ := max (M_step.spaceOf st) (match step st with | .inl (z', _) => (es z').length | .inr _ => 0)
        have rM : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (runFamilyProg subs true)
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm encIn).stk)⟩
            (2 * M_step.timeOf st + 2) 0 Sst
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩ := by
          have hr := runFamilyProg_spec (K := StreamK) (Γ := streamΓ αΓ outΓ) (σ := Streamσ αΓ outΓ)
            subs true StreamK.kIn StreamK.kOut (fun _ => prog) (none, true, false) (hOutOnly acc) hM hspM
          rw [hws_hOutOnly, zero_add] at hr
          exact hr.mono le_rfl le_rfl (le_max_left _ _)
        have hencOut : encOut = (ch.reverse.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
            (M_step.outputAlphabet.invFun (.inl false) :: tailBits) := by
          simp [encOut, tailBits, hstep, streamStepEnc, List.map_append, List.map_map, Function.comp_def]
        have hlen_le : ch.reverse.length + 1 + tailBits.length ≤ Sst := by
          have hhalt_sp := hspM hM.steps le_rfl (haltList M_step.tm encOut) hM.evals_in_steps
          have htot_halt : totalSubSpace M_step.tm (haltList M_step.tm encOut).stk = encOut.length := by
            unfold totalSubSpace haltList
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
            have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
                (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                  (fun h => by rw [h]; exact encOut) (fun _ => [])).length = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hz, add_zero]; simp
          rw [htot_halt, hencOut] at hhalt_sp
          simp only [List.length_append, List.length_map, List.length_cons] at hhalt_sp
          dsimp only [Sst]; omega
        let sAfterM : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        let sFlag : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        have hwsM : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) sAfterM ≤ Sst := rM.end_le_space
        have rFlag : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (.act setChunkFlag) sAfterM 1 0 Sst sFlag :=
          RunsWithin.act_le setChunkFlag sAfterM hwsM hwsM
        have rChunk := hchunk_loop false tailBits ch.reverse acc Sst hlen_le
        rw [← hencOut, List.reverse_reverse] at rChunk
        -- Now `M_step.k₁` holds `tailBits`, `kOut` holds `ch ++ acc`, `continueFlag = true`!
        let sAfterChunk : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly (ch ++ acc))
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tailBits).stk)⟩
        let hTmpOut : ∀ k : StreamK, List (streamΓ αΓ outΓ k) := fun k =>
          match k with | .kTmp => (es st').reverse | .kOut => ch ++ acc | _ => []
        let sMid : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs hTmpOut (emptyFamStk subs)⟩
        let sNext : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly (ch ++ acc))
            (Function.update (emptyFamStk subs) true
              (initList M_step.tm ((es st').map M_step.inputAlphabet.invFun)).stk)⟩
        have rT1 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StreamK.kTmp) extractBit slStepOut)
            sAfterChunk (2 * (es st').length + 2) 0 Sst sMid := by
          have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
            (.inr ⟨true, M_step.tm.k₁⟩) (.inl StreamK.kTmp) Sum.inr_ne_inl extractBit slStepOut sAfterChunk
          have hlen : (sAfterChunk.stk (.inr ⟨true, M_step.tm.k₁⟩)).length = (es st').length := by
            change ((Function.update (emptyFamStk subs) true (haltList M_step.tm tailBits).stk) true M_step.tm.k₁).length = _
            simp [haltList, tailBits]
          have hcond : ((Sum.inr ⟨true, M_step.tm.k₁⟩ : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
              (Sum.inr ⟨true, M_step.tm.k₁⟩ : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
              (Sum.inl StreamK.kTmp : FamK StreamK subs) = .inl StreamK.kIn ∨
              (Sum.inl StreamK.kTmp : FamK StreamK subs) = .inl StreamK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
          simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl rChunk.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [sAfterChunk, hOutOnly, hTmpOut, combineFamStk, haltList, tailBits,
              extractBit, Function.update, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
          · cases b with
            | false => simp [sAfterChunk, combineFamStk, emptyFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, emptyFamStk, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [sAfterChunk, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
        have rT2 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
            (transferMapStackProg (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
            sMid (2 * (es st').length + 2) 0 Sst sNext := by
          have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
            (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) Sum.inl_ne_inr M_step.inputAlphabet.invFun slTmp sMid
          have hlen : (sMid.stk (.inl StreamK.kTmp)).length = (es st').length := by
            change (hTmpOut StreamK.kTmp).length = _; simp [hTmpOut]
          have hcond : ((Sum.inl StreamK.kTmp : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
              (Sum.inl StreamK.kTmp : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
              (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kIn ∨
              (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kOut := .inl (by simp)
          simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl rT1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [sMid, hTmpOut, hOutOnly, combineFamStk, Function.update]
          · cases b with
            | false => simp [sMid, combineFamStk, emptyFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₀
              · subst k
                simp [sMid, hTmpOut, combineFamStk, emptyFamStk, initList, Function.update,
                  List.map_reverse]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StreamK subs) ≠ .inr ⟨true, M_step.tm.k₀⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [sMid, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
        have rCond := RunsWithin.cond_true (f := fun v => v.1.2.1) (q := .act .done) rfl (rT1.seq rT2)
        have rBody := rM.seq ((rFlag.seq rChunk).seq rCond)
        have rRest := ih (ch ++ acc)
        have happ : outRest ++ (ch ++ acc) = (outRest ++ ch) ++ acc := (List.append_assoc _ _ _).symm
        rw [happ] at rRest
        refine (RunsWithin.loop_true rfl rBody rRest).mono ?_ (by simp) (by simp [Sst])
        rw [hstep]; simp only [List.length_reverse]; omega
    -- Assemble M_init prologue + mainLoop!
    set la := ea a
    set ls := es (init a)
    set Sbd : ℕ := max (M_init.spaceOf a) (max (stepPeakS (init a)) (max la.length ls.length))
    rcases M_init.runs a with ⟨hInit, hspInit⟩
    let h0 : ∀ k : StreamK, List (streamΓ αΓ outΓ k) := fun k => match k with | .kIn => la | _ => []
    let h1t : ∀ k : StreamK, List (streamΓ αΓ outΓ k) := fun k => match k with | .kInTmp => la.reverse | _ => []
    let h2t : ∀ k : StreamK, List (streamΓ αΓ outΓ k) := fun k => match k with | .kTmp => ls.reverse | _ => []
    let s0 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h0 (emptyFamStk subs)⟩
    let s1 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h1t (emptyFamStk subs)⟩
    let s2 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) false (initList M_init.tm (la.map M_init.inputAlphabet.invFun)).stk)⟩
    let s3 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) false (haltList M_init.tm (ls.map M_init.outputAlphabet.invFun)).stk)⟩
    let s4 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h2t (emptyFamStk subs)⟩
    let s5 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) true (initList M_step.tm (ls.map M_step.inputAlphabet.invFun)).stk)⟩
    let s6 : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, true, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) true (initList M_step.tm (ls.map M_step.inputAlphabet.invFun)).stk)⟩
    let sEnd : Store (FamΓ (streamΓ αΓ outΓ) subs) (Famσ (Streamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly (totalOut a)) (emptyFamStk subs)⟩
    have hs0_eq : initStore (K := FamK StreamK subs) (Γ := FamΓ (streamΓ αΓ outΓ) subs)
        (.inl StreamK.kIn) (((none, false, false), none) : Famσ (Streamσ αΓ outΓ) subs)
        (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (streamΓ αΓ outΓ) subs (.inl StreamK.kIn))) = s0 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [h0, combineFamStk]
      · simp [combineFamStk, emptyFamStk]
    have hsEnd_eq : sEnd = haltStore (K := FamK StreamK subs) (Γ := FamΓ (streamΓ αΓ outΓ) subs)
        (.inl StreamK.kOut) (((none, false, false), none) : Famσ (Streamσ αΓ outΓ) subs)
        ((totalOut a).map (Equiv.refl outΓ : outΓ ≃ FamΓ (streamΓ αΓ outΓ) subs (.inl StreamK.kOut))) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [hOutOnly, combineFamStk]
      · simp [combineFamStk, emptyFamStk]
    have r1 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StreamK.kIn) (.inl StreamK.kInTmp) _root_.id slIn)
        s0 (2 * la.length + 2) 0 Sbd s1 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
        (.inl StreamK.kIn) (.inl StreamK.kInTmp) (by simp) _root_.id slIn s0
      have hws : storeWorkSpace (.inl StreamK.kIn) (.inl StreamK.kOut) s0 = 0 := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty]
        unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
      have hlen : (s0.stk (.inl StreamK.kIn)).length = la.length := rfl
      have hcond : ¬ (((Sum.inl StreamK.kIn : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
          (Sum.inl StreamK.kIn : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
          (Sum.inl StreamK.kInTmp : FamK StreamK subs) = .inl StreamK.kIn ∨
          (Sum.inl StreamK.kInTmp : FamK StreamK subs) = .inl StreamK.kOut) := by simp
      simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s0, h0, h1t, combineFamStk, Function.update]
      · simp [s0, combineFamStk, Function.update]
    have r2 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) M_init.inputAlphabet.invFun slInTmp)
        s1 (2 * la.length + 2) 0 Sbd s2 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
        (.inl StreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) Sum.inl_ne_inr M_init.inputAlphabet.invFun slInTmp s1
      have hlen : (s1.stk (.inl StreamK.kInTmp)).length = la.length := by
        change (h1t StreamK.kInTmp).length = _; simp [h1t]
      have hcond : ((Sum.inl StreamK.kInTmp : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
          (Sum.inl StreamK.kInTmp : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
          (Sum.inr ⟨false, M_init.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kIn ∨
          (Sum.inr ⟨false, M_init.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kOut := .inl (by simp)
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s1, h1t, hOutOnly, combineFamStk, Function.update]
      · cases b with
        | true => simp [s1, combineFamStk, emptyFamStk, Function.update]
        | false =>
          by_cases hk : k = M_init.tm.k₀
          · subst k
            simp [s1, h1t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨false, k⟩ : FamK StreamK subs) ≠ .inr ⟨false, M_init.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
    have r3 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (runFamilyProg subs false) s2 (2 * M_init.timeOf a + 2) 0 Sbd s3 := by
      have hr := runFamilyProg_spec (K := StreamK) (Γ := streamΓ αΓ outΓ) (σ := Streamσ αΓ outΓ)
        subs false StreamK.kIn StreamK.kOut (fun _ => prog) (none, false, false) (hOutOnly []) hInit hspInit
      rw [hws_hOutOnly, zero_add] at hr
      exact hr.mono le_rfl le_rfl (le_max_left _ _)
    have r4 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inr ⟨false, M_init.tm.k₁⟩) (.inl StreamK.kTmp) M_init.outputAlphabet slInitOut)
        s3 (2 * ls.length + 2) 0 Sbd s4 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
        (.inr ⟨false, M_init.tm.k₁⟩) (.inl StreamK.kTmp) Sum.inr_ne_inl M_init.outputAlphabet slInitOut s3
      have hlen : (s3.stk (.inr ⟨false, M_init.tm.k₁⟩)).length = ls.length := by
        change ((Function.update (emptyFamStk subs) false (haltList M_init.tm (ls.map M_init.outputAlphabet.invFun)).stk) false M_init.tm.k₁).length = _
        simp [haltList]
      have hcond : ((Sum.inr ⟨false, M_init.tm.k₁⟩ : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
          (Sum.inr ⟨false, M_init.tm.k₁⟩ : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
          (Sum.inl StreamK.kTmp : FamK StreamK subs) = .inl StreamK.kIn ∨
          (Sum.inl StreamK.kTmp : FamK StreamK subs) = .inl StreamK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s3, hOutOnly, h2t, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
      · cases b with
        | true => simp [s3, combineFamStk, emptyFamStk, Function.update]
        | false =>
          by_cases hk : k = M_init.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨false, k⟩ : FamK StreamK subs) ≠ .inr ⟨false, M_init.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
    have r5 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
        s4 (2 * ls.length + 2) 0 Sbd s5 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StreamK.kIn) (k₁ := .inl StreamK.kOut) (body := fun _ => prog)
        (.inl StreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) Sum.inl_ne_inr M_step.inputAlphabet.invFun slTmp s4
      have hlen : (s4.stk (.inl StreamK.kTmp)).length = ls.length := by
        change (h2t StreamK.kTmp).length = _; simp [h2t]
      have hcond : ((Sum.inl StreamK.kTmp : FamK StreamK subs) ≠ .inl StreamK.kIn ∧
          (Sum.inl StreamK.kTmp : FamK StreamK subs) ≠ .inl StreamK.kOut) ∨
          (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kIn ∨
          (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StreamK subs) = .inl StreamK.kOut := .inl (by simp)
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s4, h2t, hOutOnly, combineFamStk, Function.update]
      · cases b with
        | false => simp [s4, combineFamStk, emptyFamStk, Function.update]
        | true =>
          by_cases hk : k = M_step.tm.k₀
          · subst k
            simp [s4, h2t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨true, k⟩ : FamK StreamK subs) ≠ .inr ⟨true, M_step.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s4, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
    have r6 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        (.act setFlagsInit) s5 1 0 Sbd s6 :=
      RunsWithin.act_le setFlagsInit s5 r5.end_le_space r5.end_le_space
    have r7 : RunsWithin (.inl StreamK.kIn) (.inl StreamK.kOut) (fun _ => prog)
        mainLoop s6 (stepTotalT (init a) + 1) 0 Sbd sEnd := by
      have hm := (hmain_loop (htrace a) []).mono le_rfl le_rfl (by omega : stepPeakS (init a) ≤ Sbd)
      simpa only [List.append_nil] using hm
    rw [hs0_eq, ← hsEnd_eq]
    exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).mono (by omega) (by simp) (by simp)
  exact (hrun.toTM2OutputsInTimeSpace (s₀ := ((none, false, false), none)) (main := ())).mono
    (by have := hTime a; omega) (by have := hSpace a; omega)

end PrimeDirichletTM2.TM2
