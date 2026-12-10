import PrimeDirichletTM2.Model.InputOutputDiscipline
import PrimeDirichletTM2.StackMachine.LoopAndStreamOutput

/-!
# Strict Input and Output Discipline and the All-Stacks Space Wrapper

Provides the bridges from the internal `TM2Spec` layer to the strict input and output discipline of
`PrimeDirichletTM2.Model.InputOutputDiscipline`:

1. **Syntactic Lifting of the Input and Output Discipline (`toFinTM2_ioDiscipline`)**:
   Extends `MachineFamilyEmbedding.lean`'s `noPush` / `noPop` checkers with `writeOnly` (no `pop` and no `peek`)
   and lifts them through `StackProg.toFinTM2` directly to `Model.TM2IODiscipline`.
2. **Wrappers with the Strict Input and Output Discipline for Theorems 1 and 2**:
   - `tm2SpecToStrictIOComputable`: wraps any `TM2Spec` into a `TM2ComputableInTimeSpace` with the strict
     input and output discipline
     carrying both `Model.TM2IODiscipline` and an all-stacks `totalSubSpace` peak bound.
   - `streamOutStrictIO_to_natList`: zero-buffer streaming machine with the strict input and
     output discipline for Theorem 1 carrying
     `Model.TM2IODiscipline` directly on the streaming `FinTM2`.
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2

namespace PrimeDirichletTM2.TM2.Main

open StackProg

/-! ## Section 1: Syntactic `writeOnly` & `Model.TM2IODiscipline` Lifting -/

/-- Structural `writeOnly` checker on `StackProg.Action`: neither `pop k` nor `peek k`. -/
def Action.writeOnly {K : Type} {Γ : K → Type} {σ : Type} (k : K) : Action Γ σ → Prop
  | .done => True
  | .push _ _ a => Action.writeOnly k a
  | .peek k' _ a => k' ≠ k ∧ Action.writeOnly k a
  | .pop k' _ a => k' ≠ k ∧ Action.writeOnly k a
  | .load _ a => Action.writeOnly k a
  | .branch _ a b => Action.writeOnly k a ∧ Action.writeOnly k b

/-- Structural `writeOnly` checker on `StackProg.Prog`: neither `pop k` nor `peek k`. -/
def Prog.writeOnly {K : Type} {Γ : K → Type} {σ P : Type} (k : K) : Prog P Γ σ → Prop
  | .act a => Action.writeOnly k a
  | .seq p q => Prog.writeOnly k p ∧ Prog.writeOnly k q
  | .cond _ p q => Prog.writeOnly k p ∧ Prog.writeOnly k q
  | .loop _ p => Prog.writeOnly k p
  | .call _ => True

lemma specStmtNoPush_to_tm2 {K : Type} {Γ : K → Type} {Λ σ : Type}
    {k : K} {q : TM2.Stmt Γ Λ σ} (h : Model.stmtNoPush k q) :
    PrimeDirichletTM2.TM2.stmtNoPush k q := by
  induction q with
  | push _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | peek _ _ _ ih => exact ih h
  | pop _ _ _ ih => exact ih h
  | load _ _ ih => exact ih h
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | goto _ => trivial
  | halt => trivial

lemma specStmtWriteOnly_to_noPop {K : Type} {Γ : K → Type} {Λ σ : Type}
    {k : K} {q : TM2.Stmt Γ Λ σ} (h : Model.stmtWriteOnly k q) :
    PrimeDirichletTM2.TM2.stmtNoPop k q := by
  induction q with
  | push _ _ _ ih => exact ih h
  | peek _ _ _ ih => exact ih h.2
  | pop _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | load _ _ ih => exact ih h
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | goto _ => trivial
  | halt => trivial

lemma Action.lift_specNoPush {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : a.noPush k)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : Model.stmtNoPush (some k) exit) :
    Model.stmtNoPush (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | peek _ _ a ih => exact ih ha
  | pop _ _ a ih => exact ih ha
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma Action.lift_specWriteOnly {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : Action.writeOnly k a)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : Model.stmtWriteOnly (some k) exit) :
    Model.stmtWriteOnly (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push _ _ a ih => exact ih ha
  | peek k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | pop k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma Prog.compile_specNoPush {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : p.noPush k) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    Model.stmtNoPush (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact Action.lift_specNoPush k a hp _ trivial
  | seq p q ihp ihq =>
    rcases l with l | l
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | cond _ p q ihp ihq =>
    rcases l with ⟨⟩ | (l | l)
    · exact ⟨trivial, trivial⟩
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | loop _ p ihp =>
    rcases l with ⟨⟩ | l
    · exact ⟨trivial, trivial⟩
    · exact ihp hp _ _ l
  | call _ => exact ⟨by simp, trivial⟩

lemma Prog.compile_specWriteOnly {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : Prog.writeOnly k p) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    Model.stmtWriteOnly (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact Action.lift_specWriteOnly k a hp _ trivial
  | seq p q ihp ihq =>
    rcases l with l | l
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | cond _ p q ihp ihq =>
    rcases l with ⟨⟩ | (l | l)
    · exact ⟨trivial, trivial⟩
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | loop _ p ihp =>
    rcases l with ⟨⟩ | l
    · exact ⟨trivial, trivial⟩
    · exact ihp hp _ _ l
  | call _ => exact trivial

lemma toFinTM2_ioDiscipline {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    (k₀ k₁ : K) [Fintype (Γ k₀)] (s₀ : σ) (body : P → Prog P Γ σ) (main : P)
    (hne : k₀ ≠ k₁)
    (hnoPush : ∀ g, (body g).noPush k₀)
    (hwriteOnly : ∀ g, Prog.writeOnly k₁ (body g)) :
    Model.TM2IODiscipline (toFinTM2 k₀ k₁ s₀ body main) := by
  refine ⟨fun h => hne (Option.some.inj h), ?_, ?_⟩
  · intro l
    rcases l with _ | _ | ⟨g, lg⟩
    · exact ⟨by simp, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact Prog.compile_specNoPush body k₀ (body g) (hnoPush g) _ _ lg
  · intro l
    rcases l with _ | _ | ⟨g, lg⟩
    · exact trivial
    · exact ⟨by simp, ⟨trivial, trivial⟩⟩
    · exact Prog.compile_specWriteOnly body k₁ (body g) (hwriteOnly g) _ _ lg

lemma transferMapStackProg_writeOnly {K : Type} {Γ : K → Type} {σ P : Type}
    (src dst k : K) [Inhabited (Γ dst)] (hne : src ≠ k) (f : Γ src → Γ dst) (sl : Slot σ (Γ src)) :
    Prog.writeOnly k (transferMapStackProg (P := P) src dst f sl) :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

lemma famStmtToAction_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ : Type}
    (subs : I → FinTM2) (i : I) (k : K) (q : TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ) :
    Action.writeOnly (.inl k) (famStmtToAction (Γ := Γ) (σ := σ) subs i q) := by
  induction q with
  | push _ _ _ ih => exact ih
  | peek _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | pop _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | goto _ => trivial
  | halt => trivial

lemma famDispatchList_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ : Type}
    (subs : I → FinTM2) (i : I) (k : K) (ls : List (subs i).Λ) :
    Action.writeOnly (.inl k) (famDispatchList (Γ := Γ) (σ := σ) subs i ls) := by
  induction ls with
  | nil => trivial
  | cons _ _ ih => exact ⟨famStmtToAction_writeOnly subs i k _, ih⟩

lemma runFamilyProg_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ P : Type}
    (subs : I → FinTM2) (i : I) (k : K) :
    Prog.writeOnly (.inl k) (runFamilyProg (Γ := Γ) (σ := σ) (P := P) subs i) := by
  exact ⟨trivial, famDispatchList_writeOnly subs i k _⟩

/-! ## Section 2: Strict Input and Output Discipline & All-Stacks Total-Space Wrapper for `TM2Spec` (Theorem 2) -/

private inductive StrictIOK | kIn | kTmpIn | kTmpOut | kOut deriving DecidableEq
private instance : Fintype StrictIOK where
  elems := {.kIn, .kTmpIn, .kTmpOut, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def strictIOΓ (αΓ βΓ : Type) : StrictIOK → Type
  | .kIn => αΓ
  | .kTmpIn => αΓ
  | .kTmpOut => βΓ
  | .kOut => βΓ

private abbrev StrictIOσ (αΓ βΓ : Type) := Option (αΓ ⊕ βΓ)

private def strictIOSlIn {αΓ βΓ : Type} : Slot (StrictIOσ αΓ βΓ) αΓ where
  get | some (.inl x) => some x | _ => none
  set _ | some x => some (.inl x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def strictIOSlOut {αΓ βΓ : Type} : Slot (StrictIOσ αΓ βΓ) βΓ where
  get | some (.inr x) => some x | _ => none
  set _ | some x => some (.inr x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- Wraps any `M : TM2Spec ea eb f` in an explicit host `FinTM2` with the strict input and
output discipline, satisfying:
1. `Model.TM2IODiscipline M'.tm` (`k₀ ≠ k₁`, read/pop-only `k₀`, write-only `k₁`), and
2. peak **all-stacks** total space `(∑ k, (c.stk k).length) ≤ M'.space (ea a).length` at every step! -/
noncomputable def tm2SpecToStrictIOComputable
    {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f)
    (time space : ℕ → ℕ)
    (hTime : ∀ a,
      2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12 ≤ time (ea a).length)
    (hSpace : ∀ a,
      max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1 +
        (ea a).length + (eb (f a)).length ≤ space (ea a).length) :
    Σ M' : TM2ComputableInTimeSpace ea eb f,
      PLift (Model.TM2IODiscipline M'.tm ∧
        ∀ a, ∀ i ≤ (M'.outputsFun a).steps, ∀ c : M'.tm.Cfg,
          (flip Bind.bind M'.tm.step)^[i]
            (some (initList M'.tm (List.map M'.inputAlphabet.invFun (ea a)))) = some c →
          (letI := M'.tm.kFin; ∑ k : M'.tm.K, (c.stk k).length) ≤ M'.space (ea a).length) := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpIn)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm default⟩
  let slIn : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kIn)) :=
    strictIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slTmpIn : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpIn)) :=
    strictIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slSubOut : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    strictIOSlOut.liftFamEquiv M.outputAlphabet
  let slTmpOut : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpOut)) :=
    strictIOSlOut.liftFamEquiv (Equiv.refl βΓ)
  let prog : Prog Unit (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
    .seq (transferMapStackProg (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) _root_.id slIn)
    (.seq (transferMapStackProg (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn)
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) M.outputAlphabet slSubOut)
          (transferMapStackProg (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) _root_.id slTmpOut))))
  letI : Fintype (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kIn)) := inferInstanceAs (Fintype αΓ)
  let tmHost : FinTM2 :=
    toFinTM2 (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
      (σ := Famσ (StrictIOσ αΓ βΓ) subs) (P := Unit)
      (.inl .kIn) (.inl .kOut) (none, none) (fun _ => prog) ()
  have hIO : Model.TM2IODiscipline tmHost := by
    refine toFinTM2_ioDiscipline (.inl StrictIOK.kIn) (.inl StrictIOK.kOut)
      (none, none) (fun _ => prog) () (by simp) ?_ ?_
    · intro _
      exact
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () StrictIOK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩
    · intro _
      exact
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨runFamilyProg_writeOnly subs () StrictIOK.kOut,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
         transferMapStackProg_writeOnly _ _ _ (by simp) _ _⟩⟩⟩⟩
  have hrunOut : ∀ a : α,
      TM2OutputsInTimeSpace tmHost ((ea a).map (Equiv.refl αΓ).invFun)
        (some ((eb (f a)).map (Equiv.refl βΓ).invFun))
        (2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12)
        (max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1) := by
    intro a
    have hrun : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog) prog
        (initStore (.inl StrictIOK.kIn) (none, none) ((ea a).map (Equiv.refl αΓ)))
        (2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 10) 0
        (max (M.spaceOf a) (max (ea a).length (eb (f a)).length))
        (haltStore (.inl StrictIOK.kOut) (none, none) ((eb (f a)).map (Equiv.refl βΓ))) := by
      let _ := M.tm.kDecidableEq
      let _ := M.tm.kFin
      set la : List αΓ := ea a
      set lb : List βΓ := eb (f a)
      set S : ℕ := max (M.spaceOf a) (max la.length lb.length)
      rcases M.runs a with ⟨hM, hspM⟩
      have hfilt : (Finset.univ.filter (fun k : StrictIOK => k ≠ StrictIOK.kIn ∧ k ≠ StrictIOK.kOut)) =
          {.kTmpIn, .kTmpOut} := by ext k; cases k <;> simp
      let h0 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kIn => la | _ => []
      let h1 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kTmpIn => la.reverse | _ => []
      let hNil : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun _ => []
      let h4 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kTmpOut => lb.reverse | _ => []
      let hEnd : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kOut => lb | _ => []
      let s0 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h0 (emptyFamStk subs)⟩
      let s1 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h1 (emptyFamStk subs)⟩
      let s2 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
      let s3 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk)⟩
      let s4 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h4 (emptyFamStk subs)⟩
      let s5 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hEnd (emptyFamStk subs)⟩
      have hs0_eq : initStore (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
          (.inl StrictIOK.kIn) ((none, none) : Famσ (StrictIOσ αΓ βΓ) subs)
          (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (strictIOΓ αΓ βΓ) subs (.inl StrictIOK.kIn))) = s0 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [h0, combineFamStk]
        · simp [combineFamStk, emptyFamStk]
      have hs5_eq : s5 = haltStore (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
          (.inl StrictIOK.kOut) ((none, none) : Famσ (StrictIOσ αΓ βΓ) subs)
          (lb.map (Equiv.refl βΓ : βΓ ≃ FamΓ (strictIOΓ αΓ βΓ) subs (.inl StrictIOK.kOut))) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [hEnd, combineFamStk]
        · simp [combineFamStk, emptyFamStk]
      have hws_hNil : storeWorkSpace StrictIOK.kIn StrictIOK.kOut
          (⟨none, hNil⟩ : Store (strictIOΓ αΓ βΓ) (StrictIOσ αΓ βΓ)) = 0 := by
        unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
      have r1 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) _root_.id slIn)
          s0 (2 * la.length + 2) 0 S s1 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) (by simp) _root_.id slIn s0
        have hws : storeWorkSpace (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) s0 = 0 := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty]
          unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
        have hlen : (s0.stk (.inl StrictIOK.kIn)).length = la.length := rfl
        have hcond : ¬ (((Sum.inl StrictIOK.kIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inl StrictIOK.kIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) = .inl StrictIOK.kOut) := by simp
        simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s0, h0, h1, combineFamStk, Function.update]
        · simp [s0, combineFamStk, Function.update]
      have r2 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn)
          s1 (2 * la.length + 2) 0 S s2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
          M.inputAlphabet.invFun slTmpIn s1
        have hlen : (s1.stk (.inl StrictIOK.kTmpIn)).length = la.length := by
          change (h1 StrictIOK.kTmpIn).length = _; simp [h1]
        have hcond : ((Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK StrictIOK subs) = .inl StrictIOK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s1, h1, hNil, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k
            simp [s1, h1, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK StrictIOK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      have r3 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) s2 (2 * M.timeOf a + 2) 0 S s3 := by
        have hr := runFamilyProg_spec (K := StrictIOK) (Γ := strictIOΓ αΓ βΓ) (σ := StrictIOσ αΓ βΓ)
          subs () StrictIOK.kIn StrictIOK.kOut (fun _ => prog) none hNil hM hspM
        rw [hws_hNil, zero_add] at hr
        exact hr.mono le_rfl le_rfl (le_max_left _ _)
      have r4 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) M.outputAlphabet slSubOut)
          s3 (2 * lb.length + 2) 0 S s4 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) Sum.inr_ne_inl
          M.outputAlphabet slSubOut s3
        have hlen : (s3.stk (.inr ⟨(), M.tm.k₁⟩)).length = lb.length := by
          change ((Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk) () M.tm.k₁).length = _
          simp [haltList]
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inl StrictIOK.kTmpOut : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inl StrictIOK.kTmpOut : FamK StrictIOK subs) = .inl StrictIOK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s3, hNil, h4, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK StrictIOK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have r5 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) _root_.id slTmpOut)
          s4 (2 * lb.length + 2) 0 S s5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) (by simp) _root_.id slTmpOut s4
        have hlen : (s4.stk (.inl StrictIOK.kTmpOut)).length = lb.length := by
          change (h4 StrictIOK.kTmpOut).length = _; simp [h4]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s4, h4, hEnd, combineFamStk, Function.update]
        · simp [s4, combineFamStk, Function.update]
      rw [hs0_eq, ← hs5_eq]
      exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)
    exact (hrun.toTM2OutputsInTimeSpace (s₀ := (none, none)) (main := ())).mono
      (by omega) (by omega)
  let M' : TM2ComputableInTimeSpace ea eb f := {
    tm := tmHost
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl βΓ
    time := time
    space := space
    outputsFun := fun a =>
      (hrunOut a).mono (hTime a) (le_trans (by omega) (hSpace a))
  }
  refine ⟨M', ⟨⟨hIO, fun a i hi c hc => ?_⟩⟩⟩
  have htot := totalSubSpace_le_of_io_monotone tmHost
    (fun l => specStmtNoPush_to_tm2 (hIO.2.1 l))
    (fun l => specStmtWriteOnly_to_noPop (hIO.2.2 l))
    (hrunOut a) i hi c hc
  simp only [List.length_map] at htot
  exact le_trans htot (hSpace a)


end PrimeDirichletTM2.TM2.Main
