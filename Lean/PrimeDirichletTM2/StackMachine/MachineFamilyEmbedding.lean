import PrimeDirichletTM2.StackMachine.MultiplierSubroutine

/-!
# Multi-Submachine `FinTM2` Embedding & Exact Space Preservation

Extends `MachineEmbedding.lean` with two compositional tools for building the later machines modularly:
1. **Automatic `totalSubSpace` bound from `workSpaceCfg` (`totalSubSpace_le_of_io_monotone`):**
   If a `FinTM2` never pushes onto its input stack `k₀` and never pops from its output stack `k₁`,
   then at every step along a halting trace from `l` to `l'`,
   `totalSubSpace tm c.stk ≤ workSpaceCfg tm c + l.length + l'.length`.
   Provided with structural checkers `Action.noPush`, `Action.noPop`, `Prog.noPush`, `Prog.noPop`
   that lift automatically to `toFinTM2`.
2. **Tight-space indexed family embedding (`runFamilyProg` / `runFamilyProg_spec`):**
   Given ANY finite indexed family of submachines `subs : I → FinTM2`, embeds ALL of them into a
   single host `StackProg` over stacks `K ⊕ (Σ i : I, (subs i).K)` and control register
   `σ × Option (Σ i : I, Option (subs i).Λ × (subs i).σ)`.
   Calling `runFamilyProg subs i` executes `subs i` in `2 * T + 2` steps, depth `0`, and peak
   working space `hostWS + otherSubsWS + S_sub` (preserving the submachine's exact `totalSubSpace`
   bound `S_sub`, NOT the crude `T * maxPushCount` bound!).
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### `stmtNoPush` / `stmtNoPop` → Automatic `totalSubSpace` Bound -/

/-- Predicate asserting a `TM2.Stmt` contains no `.push k` instruction. -/
def stmtNoPush {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) : TM2.Stmt Γ Λ σ → Prop
  | .push k' _ q => k' ≠ k ∧ stmtNoPush k q
  | .peek _ _ q => stmtNoPush k q
  | .pop _ _ q => stmtNoPush k q
  | .load _ q => stmtNoPush k q
  | .branch _ q₁ q₂ => stmtNoPush k q₁ ∧ stmtNoPush k q₂
  | .goto _ => True
  | .halt => True

/-- Predicate asserting a `TM2.Stmt` contains no `.pop k` instruction. -/
def stmtNoPop {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) : TM2.Stmt Γ Λ σ → Prop
  | .push _ _ q => stmtNoPop k q
  | .peek _ _ q => stmtNoPop k q
  | .pop k' _ q => k' ≠ k ∧ stmtNoPop k q
  | .load _ q => stmtNoPop k q
  | .branch _ q₁ q₂ => stmtNoPop k q₁ ∧ stmtNoPop k q₂
  | .goto _ => True
  | .halt => True

lemma stepAux_len_le_of_noPush {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : TM2.Stmt Γ Λ σ) (hq : stmtNoPush k q) (v : σ) (stk : ∀ j, List (Γ j)) :
    ((TM2.stepAux q v stk).stk k).length ≤ (stk k).length := by
  induction q generalizing v stk with
  | push k' f q ih =>
    rcases hq with ⟨hne, hq⟩
    simp only [TM2.stepAux]
    have h1 := ih hq v (Function.update stk k' (f v :: stk k'))
    rw [Function.update_of_ne (Ne.symm hne)] at h1
    exact h1
  | peek k' f q ih => exact ih hq (f v (stk k').head?) stk
  | pop k' f q ih =>
    simp only [TM2.stepAux]
    have h1 := ih hq (f v (stk k').head?) (Function.update stk k' (stk k').tail)
    by_cases h : k = k'
    · subst h; simp only [Function.update_self] at h1; exact le_trans h1 (by simp)
    · rw [Function.update_of_ne h] at h1; exact h1
  | load f q ih => exact ih hq (f v) stk
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ hq.2 v stk
    · exact ih₁ hq.1 v stk
  | goto _ => exact le_rfl
  | halt => exact le_rfl

lemma stepAux_len_ge_of_noPop {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : TM2.Stmt Γ Λ σ) (hq : stmtNoPop k q) (v : σ) (stk : ∀ j, List (Γ j)) :
    (stk k).length ≤ ((TM2.stepAux q v stk).stk k).length := by
  induction q generalizing v stk with
  | push k' f q ih =>
    simp only [TM2.stepAux]
    have h1 := ih hq v (Function.update stk k' (f v :: stk k'))
    by_cases h : k = k'
    · subst h; simp only [Function.update_self, List.length_cons] at h1; omega
    · rw [Function.update_of_ne h] at h1; exact h1
  | peek k' f q ih => exact ih hq (f v (stk k').head?) stk
  | pop k' f q ih =>
    rcases hq with ⟨hne, hq⟩
    simp only [TM2.stepAux]
    have h1 := ih hq (f v (stk k').head?) (Function.update stk k' (stk k').tail)
    rw [Function.update_of_ne (Ne.symm hne)] at h1
    exact h1
  | load f q ih => exact ih hq (f v) stk
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ hq.2 v stk
    · exact ih₁ hq.1 v stk
  | goto _ => exact le_rfl
  | halt => exact le_rfl

lemma totalSubSpace_le_workSpace_add_io (tm : FinTM2) (c : tm.Cfg) :
    totalSubSpace tm c.stk ≤
      workSpaceCfg tm c + (c.stk tm.k₀).length + (c.stk tm.k₁).length := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  unfold totalSubSpace workSpaceCfg
  have hsub : (Finset.univ : Finset tm.K) ⊆
      (Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁)) ∪ ({tm.k₀, tm.k₁} : Finset tm.K) := by
    intro k _
    by_cases h0 : k = tm.k₀
    · simp [h0]
    · by_cases h1 : k = tm.k₁
      · simp [h1]
      · simp [h0, h1]
  have h1 : ∑ k : tm.K, (c.stk k).length ≤
      ∑ k ∈ (Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁)) ∪ {tm.k₀, tm.k₁},
        (c.stk k).length :=
    Finset.sum_le_sum_of_subset hsub
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁))
      ({tm.k₀, tm.k₁} : Finset tm.K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk2
    rcases hk2 with rfl | rfl
    · exact hk1.1 rfl
    · exact hk1.2 rfl
  have h2 : ∑ k ∈ (Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁)) ∪ {tm.k₀, tm.k₁},
        (c.stk k).length =
      (∑ k ∈ Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁), (c.stk k).length) +
      ∑ k ∈ ({tm.k₀, tm.k₁} : Finset tm.K), (c.stk k).length :=
    Finset.sum_union hdisj
  have h3 : ∑ k ∈ ({tm.k₀, tm.k₁} : Finset tm.K), (c.stk k).length ≤
      (c.stk tm.k₀).length + (c.stk tm.k₁).length := by
    by_cases h : tm.k₀ = tm.k₁
    · rw [h]; simp
    · rw [Finset.sum_pair h]
  omega

/-- If `tm : FinTM2` never pushes onto `tm.k₀` and never pops from `tm.k₁`, then at every step `i`
along a halting run from `l` to `l'`, `totalSubSpace tm c.stk ≤ workSpaceCfg tm c + l.length + l'.length`. -/
theorem totalSubSpace_le_of_io_monotone (tm : FinTM2)
    (hnoPush : ∀ l : tm.Λ, stmtNoPush tm.k₀ (tm.m l))
    (hnoPop : ∀ l : tm.Λ, stmtNoPop tm.k₁ (tm.m l))
    {l : List (tm.Γ tm.k₀)} {l' : List (tm.Γ tm.k₁)} {t s : ℕ}
    (hout : TM2OutputsInTimeSpace tm l (some l') t s) :
    ∀ i ≤ hout.steps, ∀ c : tm.Cfg,
      (flip bind tm.step)^[i] (some (initList tm l)) = some c →
      totalSubSpace tm c.stk ≤ s + l.length + l'.length := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  have hk0_le : ∀ j, ∀ c : tm.Cfg,
      (flip bind tm.step)^[j] (some (initList tm l)) = some c →
      (c.stk tm.k₀).length ≤ l.length := by
    intro j
    induction j with
    | zero =>
      intro c hc
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hc
      subst hc; simp [initList]
    | succ j ih =>
      intro c hc
      rw [Function.iterate_succ_apply'] at hc
      cases hprev : (flip bind tm.step)^[j] (some (initList tm l)) with
      | none => rw [hprev] at hc; cases hc
      | some c₀ =>
        rw [hprev] at hc
        have hstep : tm.step c₀ = some c := hc
        have hprev_le := ih c₀ hprev
        rcases c₀ with ⟨cl, cv, cstk⟩
        cases cl with
        | none => cases hstep
        | some lbl =>
          have hceq : TM2.stepAux (tm.m lbl) cv cstk = c := Option.some.inj hstep
          subst hceq
          exact le_trans (stepAux_len_le_of_noPush tm.k₀ (tm.m lbl) (hnoPush lbl) cv cstk) hprev_le
  have hk1_le : ∀ d, ∀ c cend : tm.Cfg,
      (flip bind tm.step)^[d] (some c) = some cend →
      (c.stk tm.k₁).length ≤ (cend.stk tm.k₁).length := by
    intro d
    induction d with
    | zero =>
      intro c cend h
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; exact le_rfl
    | succ d ih =>
      intro c cend h
      rw [Function.iterate_succ_apply] at h
      cases hst : tm.step c with
      | none =>
        have hnone : ∀ n, (flip bind tm.step)^[n] none = none := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn]; rfl
        change (flip bind tm.step)^[d] (tm.step c) = some cend at h
        rw [hst, hnone] at h; cases h
      | some c₁ =>
        change (flip bind tm.step)^[d] (tm.step c) = some cend at h
        rw [hst] at h
        have h1 := ih c₁ cend h
        rcases c with ⟨cl, cv, cstk⟩
        cases cl with
        | none => cases hst
        | some lbl =>
          have hceq : TM2.stepAux (tm.m lbl) cv cstk = c₁ := Option.some.inj hst
          subst hceq
          exact le_trans (stepAux_len_ge_of_noPop tm.k₁ (tm.m lbl) (hnoPop lbl) cv cstk) h1
  intro i hi c hc
  have hws : workSpaceCfg tm c ≤ s := hout.space_le i hi c hc
  have h0 : (c.stk tm.k₀).length ≤ l.length := hk0_le i c hc
  have h1 : (c.stk tm.k₁).length ≤ l'.length := by
    have heval : (flip bind tm.step)^[hout.steps] (some (initList tm l)) = some (haltList tm l') := by
      simpa [Option.map] using hout.evals_in_steps
    have hsplit : hout.steps = (hout.steps - i) + i := by omega
    rw [hsplit, Function.iterate_add_apply, hc] at heval
    have hge := hk1_le (hout.steps - i) c (haltList tm l') heval
    simpa [haltList] using hge
  have htot := totalSubSpace_le_workSpace_add_io tm c
  omega

/-- Structural `noPush` checker on `StackProg.Action`. -/
def _root_.PrimeDirichletTM2.TM2.StackProg.Action.noPush {K : Type} {Γ : K → Type} {σ : Type} (k : K) : Action Γ σ → Prop
  | .done => True
  | .push k' _ a => k' ≠ k ∧ a.noPush k
  | .peek _ _ a => a.noPush k
  | .pop _ _ a => a.noPush k
  | .load _ a => a.noPush k
  | .branch _ a b => a.noPush k ∧ b.noPush k

/-- Structural `noPop` checker on `StackProg.Action`. -/
def _root_.PrimeDirichletTM2.TM2.StackProg.Action.noPop {K : Type} {Γ : K → Type} {σ : Type} (k : K) : Action Γ σ → Prop
  | .done => True
  | .push _ _ a => a.noPop k
  | .peek _ _ a => a.noPop k
  | .pop k' _ a => k' ≠ k ∧ a.noPop k
  | .load _ a => a.noPop k
  | .branch _ a b => a.noPop k ∧ b.noPop k

/-- Structural `noPush` checker on `StackProg.Prog`. -/
def _root_.PrimeDirichletTM2.TM2.StackProg.Prog.noPush {K : Type} {Γ : K → Type} {σ P : Type} (k : K) : Prog P Γ σ → Prop
  | .act a => a.noPush k
  | .seq p q => p.noPush k ∧ q.noPush k
  | .cond _ p q => p.noPush k ∧ q.noPush k
  | .loop _ p => p.noPush k
  | .call _ => True

/-- Structural `noPop` checker on `StackProg.Prog`. -/
def _root_.PrimeDirichletTM2.TM2.StackProg.Prog.noPop {K : Type} {Γ : K → Type} {σ P : Type} (k : K) : Prog P Γ σ → Prop
  | .act a => a.noPop k
  | .seq p q => p.noPop k ∧ q.noPop k
  | .cond _ p q => p.noPop k ∧ q.noPop k
  | .loop _ p => p.noPop k
  | .call _ => True

lemma _root_.PrimeDirichletTM2.TM2.StackProg.Action.lift_noPush {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : a.noPush k)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : stmtNoPush (some k) exit) :
    stmtNoPush (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | peek _ _ a ih => exact ih ha
  | pop _ _ a ih => exact ih ha
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma _root_.PrimeDirichletTM2.TM2.StackProg.Action.lift_noPop {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : a.noPop k)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : stmtNoPop (some k) exit) :
    stmtNoPop (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push _ _ a ih => exact ih ha
  | peek _ _ a ih => exact ih ha
  | pop k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma _root_.PrimeDirichletTM2.TM2.StackProg.Prog.compile_noPush {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : p.noPush k) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    stmtNoPush (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact a.lift_noPush k hp _ trivial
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
  | call g =>
    exact ⟨by simp, trivial⟩

lemma _root_.PrimeDirichletTM2.TM2.StackProg.Prog.compile_noPop {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : p.noPop k) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    stmtNoPop (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact a.lift_noPop k hp _ trivial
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
  | call g =>
    exact trivial

lemma toFinTM2_noPush {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    (k₀ k₁ : K) [Fintype (Γ k₀)] (s₀ : σ) (body : P → Prog P Γ σ) (main : P)
    (hbody : ∀ g, (body g).noPush k₀) :
    ∀ l : (toFinTM2 k₀ k₁ s₀ body main).Λ,
      stmtNoPush (toFinTM2 k₀ k₁ s₀ body main).k₀ ((toFinTM2 k₀ k₁ s₀ body main).m l) := by
  intro l
  rcases l with _ | _ | ⟨g, lg⟩
  · exact ⟨by simp, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact (body g).compile_noPush body k₀ (hbody g) _ _ lg

lemma toFinTM2_noPop {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    (k₀ k₁ : K) [Fintype (Γ k₀)] (s₀ : σ) (body : P → Prog P Γ σ) (main : P)
    (hbody : ∀ g, (body g).noPop k₁) :
    ∀ l : (toFinTM2 k₀ k₁ s₀ body main).Λ,
      stmtNoPop (toFinTM2 k₀ k₁ s₀ body main).k₁ ((toFinTM2 k₀ k₁ s₀ body main).m l) := by
  intro l
  rcases l with _ | _ | ⟨g, lg⟩
  · exact trivial
  · exact ⟨by simp, ⟨trivial, trivial⟩⟩
  · exact (body g).compile_noPop body k₁ (hbody g) _ _ lg

/-! ### Indexed Family Embedding (`subs : I → FinTM2`) with Tight Space Preservation -/

section FamilyEmbed

variable {I : Type} [DecidableEq I] [Fintype I]
variable {K : Type} {Γ : K → Type} {σ P : Type}

/-- Combined stack index type for host `K` plus a finite indexed family of submachines `subs`. -/
abbrev FamK (K : Type) (subs : I → FinTM2) : Type :=
  K ⊕ Σ i : I, (subs i).K

/-- Combined stack alphabet family. -/
@[reducible] def FamΓ (Γ : K → Type) (subs : I → FinTM2) : FamK K subs → Type
  | .inl k => Γ k
  | .inr ⟨i, k⟩ => (subs i).Γ k

/-- Combined control register: host register plus one active submachine state slot. -/
abbrev Famσ (σ : Type) (subs : I → FinTM2) : Type :=
  σ × Option (Σ i : I, Option (subs i).Λ × (subs i).σ)

instance instDecidableEqFamK [DecidableEq K] (subs : I → FinTM2) : DecidableEq (FamK K subs) := by
  haveI : ∀ i : I, DecidableEq (subs i).K := fun i => (subs i).kDecidableEq
  infer_instance

instance instFintypeFamK [Fintype K] (subs : I → FinTM2) : Fintype (FamK K subs) := by
  haveI : ∀ i : I, Fintype (subs i).K := fun i => (subs i).kFin
  infer_instance

instance instFintypeFamσ [Fintype σ] (subs : I → FinTM2) : Fintype (Famσ σ subs) := by
  haveI : ∀ i : I, Fintype (subs i).Λ := fun i => (subs i).ΛFin
  haveI : ∀ i : I, Fintype (subs i).σ := fun i => (subs i).σFin
  infer_instance

/-- Combine host stacks and indexed family submachine stacks. -/
def combineFamStk (subs : I → FinTM2)
    (h : ∀ k : K, List (Γ k))
    (u : ∀ i : I, ∀ k : (subs i).K, List ((subs i).Γ k)) :
    ∀ k : FamK K subs, List (FamΓ Γ subs k)
  | .inl k => h k
  | .inr ⟨i, k⟩ => u i k

/-- All submachine stacks in the family are empty (`[]`). -/
def emptyFamStk (subs : I → FinTM2) :
    ∀ i : I, ∀ k : (subs i).K, List ((subs i).Γ k) :=
  fun _ _ => []

/-- Total symbols across all stacks of all submachines in `subs`. -/
def totalFamSpace (subs : I → FinTM2)
    (u : ∀ i : I, ∀ k : (subs i).K, List ((subs i).Γ k)) : ℕ :=
  ∑ i : I, totalSubSpace (subs i) (u i)

omit [DecidableEq I] in
lemma totalFamSpace_empty (subs : I → FinTM2) : totalFamSpace subs (emptyFamStk subs) = 0 := by
  unfold totalFamSpace emptyFamStk
  refine Finset.sum_eq_zero ?_
  intro i _
  exact totalSubSpace_empty (subs i)

lemma totalFamSpace_update_empty (subs : I → FinTM2) (i : I)
    (ui : ∀ k : (subs i).K, List ((subs i).Γ k)) :
    totalFamSpace subs (Function.update (emptyFamStk subs) i ui) = totalSubSpace (subs i) ui := by
  unfold totalFamSpace
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero :
      ∑ j ∈ Finset.univ.erase i,
        totalSubSpace (subs j) (Function.update (emptyFamStk subs) i ui j) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact totalSubSpace_empty (subs j)
  rw [hzero, add_zero, Function.update_self]

/-- Working space of a combined family store equals host working space plus `totalFamSpace`. -/
lemma storeWorkSpace_combineFam [DecidableEq K] [Fintype K] (subs : I → FinTM2)
    (k₀ k₁ : K) (v : Famσ σ subs)
    (h : ∀ k : K, List (Γ k))
    (u : ∀ i : I, ∀ k : (subs i).K, List ((subs i).Γ k)) :
    storeWorkSpace (K := FamK K subs) (Γ := FamΓ Γ subs) (.inl k₀) (.inl k₁)
      ⟨v, combineFamStk subs h u⟩ =
      storeWorkSpace k₀ k₁ (⟨v.1, h⟩ : Store Γ σ) + totalFamSpace subs u := by
  let _ : ∀ i : I, DecidableEq (subs i).K := fun i => (subs i).kDecidableEq
  let _ : ∀ i : I, Fintype (subs i).K := fun i => (subs i).kFin
  unfold storeWorkSpace totalFamSpace totalSubSpace
  dsimp only
  have hpart :
      (Finset.univ.filter (fun j : FamK K subs => j ≠ .inl k₀ ∧ j ≠ .inl k₁)) =
        ((Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset (Σ i : I, (subs i).K)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext j
    rcases j with k | ⟨i, k⟩ <;> simp
  have hdisj :
      Disjoint
        ((Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset (Σ i : I, (subs i).K)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx2 with ⟨b, _, hb⟩
    exact Sum.inl_ne_inr hb.symm
  rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  congr 1
  simp only [Function.Embedding.coeFn_mk, combineFamStk]
  exact Fintype.sum_sigma (fun x : Σ i : I, (subs i).K => (u x.1 x.2).length)

/-- Extract the active state `(Option (subs i).Λ × (subs i).σ)` when submachine `i` is active. -/
def activeSubState (subs : I → FinTM2) (i : I) (v : Famσ σ subs) :
    Option (subs i).Λ × (subs i).σ :=
  match v.2 with
  | some ⟨j, st⟩ => if h : j = i then h ▸ st else (none, (subs i).initialState)
  | none => (none, (subs i).initialState)

/-- Compile a `TM2.Stmt` of `subs i` into a single `Action` of the family host machine. -/
def famStmtToAction (subs : I → FinTM2) (i : I) :
    TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ → Action (FamΓ Γ subs) (Famσ σ subs)
  | .push k f q =>
      .push (.inr ⟨i, k⟩) (fun v => f (activeSubState subs i v).2) (famStmtToAction subs i q)
  | .peek k f q =>
      .peek (.inr ⟨i, k⟩)
        (fun v o =>
          let st := activeSubState subs i v
          (v.1, some ⟨i, st.1, f st.2 o⟩))
        (famStmtToAction subs i q)
  | .pop k f q =>
      .pop (.inr ⟨i, k⟩)
        (fun v o =>
          let st := activeSubState subs i v
          (v.1, some ⟨i, st.1, f st.2 o⟩))
        (famStmtToAction subs i q)
  | .load f q =>
      .load
        (fun v =>
          let st := activeSubState subs i v
          (v.1, some ⟨i, st.1, f st.2⟩))
        (famStmtToAction subs i q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (activeSubState subs i v).2)
        (famStmtToAction subs i q₁) (famStmtToAction subs i q₂)
  | .goto f =>
      .load
        (fun v =>
          let st := activeSubState subs i v
          (v.1, some ⟨i, some (f st.2), st.2⟩))
        .done
  | .halt =>
      .load (fun v => (v.1, none)) .done

omit [Fintype I] in
lemma famStmtToAction_noPush (subs : I → FinTM2) (i : I) (k : K)
    (q : TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ) :
    (famStmtToAction (Γ := Γ) (σ := σ) subs i q).noPush (.inl k) := by
  induction q with
  | push _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | peek _ _ _ ih => exact ih
  | pop _ _ _ ih => exact ih
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | goto _ => trivial
  | halt => trivial

omit [Fintype I] in
lemma famStmtToAction_noPop (subs : I → FinTM2) (i : I) (k : K)
    (q : TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ) :
    (famStmtToAction (Γ := Γ) (σ := σ) subs i q).noPop (.inl k) := by
  induction q with
  | push _ _ _ ih => exact ih
  | peek _ _ _ ih => exact ih
  | pop _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | goto _ => trivial
  | halt => trivial

omit [Fintype I] in
private lemma combineFamStk_update_inr [DecidableEq K] (subs : I → FinTM2)
    (h : ∀ k : K, List (Γ k))
    (u : ∀ j : I, ∀ k : (subs j).K, List ((subs j).Γ k))
    (i : I) (k : (subs i).K) (l : List ((subs i).Γ k)) :
    letI := (subs i).kDecidableEq
    Function.update (combineFamStk subs h u) (.inr ⟨i, k⟩) l =
      combineFamStk subs h (Function.update u i (Function.update (u i) k l)) := by
  let _ := (subs i).kDecidableEq
  funext j
  rcases j with j | ⟨i', k'⟩
  · rfl
  · by_cases hi : i' = i
    · subst hi
      by_cases hk : k' = k
      · subst hk; simp [Function.update, combineFamStk]
      · have hne : (Sum.inr ⟨i', k'⟩ : FamK K subs) ≠ .inr ⟨i', k⟩ := by
          intro heq
          have := Sigma.mk.inj_iff.mp (Sum.inr.inj heq)
          exact hk (eq_of_heq this.2)
        simp [Function.update, combineFamStk, hk, hne]
    · have hne : (Sum.inr ⟨i', k'⟩ : FamK K subs) ≠ .inr ⟨i, k⟩ := by
        intro heq
        exact hi (congrArg Sigma.fst (Sum.inr.inj heq))
      simp [Function.update, combineFamStk, hi, hne]

omit [Fintype I] in
lemma famStmtToAction_run [DecidableEq K] (subs : I → FinTM2) (i : I)
    (q : TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ) (hv : σ)
    (hl : Option (subs i).Λ) (sv : (subs i).σ)
    (hstk : ∀ k : K, List (Γ k))
    (ustk : ∀ j : I, ∀ k : (subs j).K, List ((subs j).Γ k)) :
    letI := (subs i).kDecidableEq
    (famStmtToAction (Γ := Γ) (σ := σ) subs i q).run
        ⟨(hv, some ⟨i, hl, sv⟩), combineFamStk subs hstk ustk⟩ =
      let c := TM2.stepAux q sv (ustk i)
      ⟨(hv, match c.l with | some l' => some ⟨i, some l', c.var⟩ | none => none),
        combineFamStk subs hstk (Function.update ustk i c.stk)⟩ := by
  let _ := (subs i).kDecidableEq
  induction q generalizing hl sv ustk with
  | push k f q ih =>
    simp only [famStmtToAction, Action.run, activeSubState, ↓reduceDIte, combineFamStk, TM2.stepAux]
    have h1 := ih hl sv (Function.update ustk i (Function.update (ustk i) k (f sv :: ustk i k)))
    simp only [Function.update_idem, Function.update_self] at h1
    rw [← h1]
    congr 2
    exact combineFamStk_update_inr subs hstk ustk i k (f sv :: ustk i k)
  | peek k f q ih =>
    simp only [famStmtToAction, Action.run, activeSubState, ↓reduceDIte, combineFamStk, TM2.stepAux]
    exact ih hl (f sv (ustk i k).head?) ustk
  | pop k f q ih =>
    simp only [famStmtToAction, Action.run, activeSubState, ↓reduceDIte, combineFamStk, TM2.stepAux]
    have h1 := ih hl (f sv (ustk i k).head?) (Function.update ustk i (Function.update (ustk i) k (ustk i k).tail))
    simp only [Function.update_idem, Function.update_self] at h1
    rw [← h1]
    congr 2
    exact combineFamStk_update_inr subs hstk ustk i k (ustk i k).tail
  | load f q ih =>
    simp only [famStmtToAction, Action.run, activeSubState, ↓reduceDIte, TM2.stepAux]
    exact ih hl (f sv) ustk
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [famStmtToAction, Action.run, activeSubState, ↓reduceDIte, TM2.stepAux]
    cases f sv <;> simp [ih₁, ih₂]
  | goto f =>
    simp [famStmtToAction, Action.run, activeSubState, TM2.stepAux]
  | halt =>
    simp [famStmtToAction, Action.run, TM2.stepAux]

/-- Dispatch action over labels of `subs i`. -/
noncomputable def famDispatchList (subs : I → FinTM2) (i : I) :
    List (subs i).Λ → Action (FamΓ Γ subs) (Famσ σ subs)
  | [] => .done
  | l :: ls =>
      letI := Classical.decEq (subs i).Λ
      .branch (fun v => decide ((activeSubState subs i v).1 = some l))
        (famStmtToAction subs i ((subs i).m l))
        (famDispatchList subs i ls)

omit [Fintype I] in
lemma famDispatchList_noPush (subs : I → FinTM2) (i : I) (k : K) (ls : List (subs i).Λ) :
    (famDispatchList (Γ := Γ) (σ := σ) subs i ls).noPush (.inl k) := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨famStmtToAction_noPush subs i k _, ih⟩

omit [Fintype I] in
lemma famDispatchList_noPop (subs : I → FinTM2) (i : I) (k : K) (ls : List (subs i).Λ) :
    (famDispatchList (Γ := Γ) (σ := σ) subs i ls).noPop (.inl k) := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨famStmtToAction_noPop subs i k _, ih⟩

omit [Fintype I] in
lemma famDispatchList_run [DecidableEq K] (subs : I → FinTM2) (i : I) (ls : List (subs i).Λ)
    (hv : σ) (l : (subs i).Λ) (hl : l ∈ ls) (sv : (subs i).σ)
    (hstk : ∀ k : K, List (Γ k))
    (ustk : ∀ j : I, ∀ k : (subs j).K, List ((subs j).Γ k)) :
    letI := (subs i).kDecidableEq
    (famDispatchList (Γ := Γ) (σ := σ) subs i ls).run
        ⟨(hv, some ⟨i, some l, sv⟩), combineFamStk subs hstk ustk⟩ =
      let c := TM2.stepAux ((subs i).m l) sv (ustk i)
      ⟨(hv, match c.l with | some l' => some ⟨i, some l', c.var⟩ | none => none),
        combineFamStk subs hstk (Function.update ustk i c.stk)⟩ := by
  let _ := (subs i).kDecidableEq
  induction ls with
  | nil => cases hl
  | cons a as ih =>
    simp only [famDispatchList, Action.run, activeSubState, ↓reduceDIte]
    let _ := Classical.decEq (subs i).Λ
    by_cases h : (some l : Option (subs i).Λ) = some a
    · have hla : l = a := Option.some.inj h
      subst hla
      simp only [↓reduceDIte, decide_true, ↓reduceIte]
      exact famStmtToAction_run subs i ((subs i).m l) hv (some l) sv hstk ustk
    · have hmem : l ∈ as := by
        rcases List.mem_cons.mp hl with rfl | hm
        · exact (h rfl).elim
        · exact hm
      simp only [↓reduceDIte, decide_eq_false h]
      exact ih hmem

/-- Single-step action simulating `subs i`. -/
noncomputable def famDispatchAction (subs : I → FinTM2) (i : I) :
    Action (FamΓ Γ subs) (Famσ σ subs) :=
  letI := (subs i).ΛFin
  famDispatchList subs i Finset.univ.toList

/-- Run submachine `subs i` to halting inside the family host machine. -/
noncomputable def runFamilyProg (subs : I → FinTM2) (i : I) :
    Prog P (FamΓ Γ subs) (Famσ σ subs) :=
  .seq
    (.act (.load (fun v => (v.1, some ⟨i, some (subs i).main, (subs i).initialState⟩)) .done))
    (.loop (fun v => v.2.isSome) (.act (famDispatchAction subs i)))

omit [Fintype I] in
lemma runFamilyProg_noPush (subs : I → FinTM2) (i : I) (k : K) :
    (runFamilyProg (Γ := Γ) (σ := σ) (P := P) subs i).noPush (.inl k) := by
  refine ⟨trivial, ?_⟩
  exact famDispatchList_noPush subs i k _

omit [Fintype I] in
lemma runFamilyProg_noPop (subs : I → FinTM2) (i : I) (k : K) :
    (runFamilyProg (Γ := Γ) (σ := σ) (P := P) subs i).noPop (.inl k) := by
  refine ⟨trivial, ?_⟩
  exact famDispatchList_noPop subs i k _

private lemma fam_iter_bind_none (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- **Tight-Space Multi-Submachine Embedding Theorem (`runFamilyProg_spec`):**
If `subs i` halts on `l` with `l'` in `≤ T` steps AND every intermediate configuration `c` has
`totalSubSpace (subs i) c.stk ≤ S_sub`, then running `runFamilyProg subs i` with all other
submachines `j ≠ i` empty reaches `(haltList (subs i) l').stk` in `2 * T + 2` steps, call depth
`0`, and peak working space **`hostWS + S_sub`** (exact space preservation!!), leaving all host
stacks `Sum.inl k`, all other submachines `j ≠ i`, and host register `hv` completely untouched! -/
theorem runFamilyProg_spec [DecidableEq K] [Fintype K]
    (subs : I → FinTM2) (i : I) (k₀ k₁ : K)
    (body : P → Prog P (FamΓ Γ subs) (Famσ σ subs))
    (hv : σ) (hstk : ∀ k : K, List (Γ k))
    {l : List ((subs i).Γ (subs i).k₀)} {l' : List ((subs i).Γ (subs i).k₁)}
    {T S_sub : ℕ}
    (hout : TM2OutputsInTime (subs i) l (some l') T)
    (hspace : ∀ j ≤ hout.steps, ∀ c : (subs i).Cfg,
      (flip bind (subs i).step)^[j] (some (initList (subs i) l)) = some c →
      totalSubSpace (subs i) c.stk ≤ S_sub) :
    RunsWithin (.inl k₀) (.inl k₁) body (runFamilyProg subs i)
      ⟨(hv, none), combineFamStk subs hstk
        (Function.update (emptyFamStk subs) i (initList (subs i) l).stk)⟩
      (2 * T + 2) 0
      (storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ) + S_sub)
      ⟨(hv, none), combineFamStk subs hstk
        (Function.update (emptyFamStk subs) i (haltList (subs i) l').stk)⟩ := by
  let _ := (subs i).kDecidableEq
  let _ := (subs i).kFin
  let _ := (subs i).ΛFin
  set hostWS : ℕ := storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ)
  set S : ℕ := hostWS + S_sub
  set steps : ℕ := hout.steps
  have hsteps_le : steps ≤ T := hout.steps_le_m
  have heval : (flip bind (subs i).step)^[steps] (some (initList (subs i) l)) =
      some (haltList (subs i) l') := by
    simpa [Option.map] using hout.evals_in_steps
  have hsp0 : totalSubSpace (subs i) (initList (subs i) l).stk ≤ S_sub :=
    hspace 0 (Nat.zero_le _) (initList (subs i) l) rfl
  let s₀ : Store (FamΓ Γ subs) (Famσ σ subs) :=
    ⟨(hv, none), combineFamStk subs hstk
      (Function.update (emptyFamStk subs) i (initList (subs i) l).stk)⟩
  let s₁ : Store (FamΓ Γ subs) (Famσ σ subs) :=
    ⟨(hv, some ⟨i, some (subs i).main, (subs i).initialState⟩), combineFamStk subs hstk
      (Function.update (emptyFamStk subs) i (initList (subs i) l).stk)⟩
  have hws_s0 : storeWorkSpace (.inl k₀) (.inl k₁) s₀ ≤ S := by
    rw [storeWorkSpace_combineFam, totalFamSpace_update_empty]; dsimp only [hostWS, S]; omega
  have hws_s1 : storeWorkSpace (.inl k₀) (.inl k₁) s₁ ≤ S := by
    rw [storeWorkSpace_combineFam, totalFamSpace_update_empty]; dsimp only [hostWS, S]; omega
  have h1 : RunsWithin (.inl k₀) (.inl k₁) body
      (.act (.load (fun v => (v.1, some ⟨i, some (subs i).main, (subs i).initialState⟩)) .done))
      s₀ 1 0 S s₁ :=
    RunsWithin.act_le _ s₀ hws_s0 hws_s1
  have hloop_ind : ∀ k, ∀ j ≤ steps, k = steps - j →
      ∀ c : (subs i).Cfg,
        (flip bind (subs i).step)^[j] (some (initList (subs i) l)) = some c →
        RunsWithin (.inl k₀) (.inl k₁) body
          (.loop (fun v => v.2.isSome) (.act (famDispatchAction subs i)))
          ⟨(hv, match c.l with | some lbl => some ⟨i, some lbl, c.var⟩ | none => none),
            combineFamStk subs hstk (Function.update (emptyFamStk subs) i c.stk)⟩
          (2 * k + 1) 0 S
          ⟨(hv, none), combineFamStk subs hstk
            (Function.update (emptyFamStk subs) i (haltList (subs i) l').stk)⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hj hk c hc
      have hjeq : j = steps := by omega
      subst hjeq
      rw [heval, Option.some.injEq] at hc
      subst hc
      have hsp := hspace steps le_rfl (haltList (subs i) l') heval
      have hws : storeWorkSpace (.inl k₀) (.inl k₁)
          (⟨(hv, none), combineFamStk subs hstk
            (Function.update (emptyFamStk subs) i (haltList (subs i) l').stk)⟩ :
            Store (FamΓ Γ subs) (Famσ σ subs)) ≤ S := by
        rw [storeWorkSpace_combineFam, totalFamSpace_update_empty]; dsimp only [hostWS, S]; omega
      exact (RunsWithin.loop_false (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
        (f := fun v => v.2.isSome) (p := .act (famDispatchAction subs i))
        (s := ⟨(hv, none), combineFamStk subs hstk
          (Function.update (emptyFamStk subs) i (haltList (subs i) l').stk)⟩) rfl).mono
        le_rfl le_rfl hws
    | succ k ih =>
      intro j hj hk c hc
      have hjlt : j + 1 ≤ steps := by omega
      rcases c with ⟨cl, cv, cstk⟩
      cases cl with
      | none =>
        have hnone : (flip bind (subs i).step)^[steps] (some (initList (subs i) l)) = none := by
          have hsplit : steps = (steps - (j + 1)) + (j + 1) := by omega
          rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply', hc]
          change (flip bind (subs i).step)^[steps - (j + 1)] ((subs i).step ⟨none, cv, cstk⟩) = none
          have hst : (subs i).step ⟨none, cv, cstk⟩ = none := rfl
          rw [hst, fam_iter_bind_none]
        rw [hnone] at heval; cases heval
      | some lbl =>
        set c' : (subs i).Cfg := TM2.stepAux ((subs i).m lbl) cv cstk
        have hst : (subs i).step ⟨some lbl, cv, cstk⟩ = some c' := rfl
        have hc' : (flip bind (subs i).step)^[j + 1] (some (initList (subs i) l)) = some c' := by
          rw [Function.iterate_succ_apply', hc]; exact hst
        have hsp_c : totalSubSpace (subs i) cstk ≤ S_sub :=
          hspace j hj ⟨some lbl, cv, cstk⟩ hc
        have hsp_c' : totalSubSpace (subs i) c'.stk ≤ S_sub :=
          hspace (j + 1) hjlt c' hc'
        have hws_c : storeWorkSpace (.inl k₀) (.inl k₁)
            (⟨(hv, some ⟨i, some lbl, cv⟩), combineFamStk subs hstk
              (Function.update (emptyFamStk subs) i cstk)⟩ :
              Store (FamΓ Γ subs) (Famσ σ subs)) ≤ S := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty]; dsimp only [hostWS, S]; omega
        have hws_c' : storeWorkSpace (.inl k₀) (.inl k₁)
            (⟨(hv, match c'.l with | some l' => some ⟨i, some l', c'.var⟩ | none => none),
              combineFamStk subs hstk (Function.update (emptyFamStk subs) i c'.stk)⟩ :
              Store (FamΓ Γ subs) (Famσ σ subs)) ≤ S := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty]; dsimp only [hostWS, S]; omega
        have hrun_step : RunsWithin (.inl k₀) (.inl k₁) body (.act (famDispatchAction subs i))
            ⟨(hv, some ⟨i, some lbl, cv⟩), combineFamStk subs hstk
              (Function.update (emptyFamStk subs) i cstk)⟩ 1 0 S
            ⟨(hv, match c'.l with | some l' => some ⟨i, some l', c'.var⟩ | none => none),
              combineFamStk subs hstk (Function.update (emptyFamStk subs) i c'.stk)⟩ := by
          have hmem : lbl ∈ (Finset.univ : Finset (subs i).Λ).toList := by simp
          have heq := famDispatchList_run (Γ := Γ) (σ := σ) subs i Finset.univ.toList hv lbl hmem cv
            hstk (Function.update (emptyFamStk subs) i cstk)
          simp only [Function.update_self, Function.update_idem] at heq
          change RunsWithin _ _ _ (.act (famDispatchList subs i Finset.univ.toList)) _ _ _ _ _
          simpa [heq] using RunsWithin.act_le (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
            (famDispatchList subs i Finset.univ.toList)
            ⟨(hv, some ⟨i, some lbl, cv⟩), combineFamStk subs hstk
              (Function.update (emptyFamStk subs) i cstk)⟩
            hws_c (by rw [heq]; exact hws_c')
        have hrun_rest := ih (j + 1) hjlt (by omega) c' hc'
        have hf : (hv, (some ⟨i, some lbl, cv⟩ : Option (Σ i : I, Option (subs i).Λ × (subs i).σ))).2.isSome = true := rfl
        exact (RunsWithin.loop_true hf hrun_step hrun_rest).mono (by omega) (by simp) (by simp)
  have hloop := hloop_ind steps 0 (Nat.zero_le _) (by omega) (initList (subs i) l) rfl
  exact (h1.seq hloop).mono (by omega) (by simp) (by simp)

end FamilyEmbed

end PrimeDirichletTM2.TM2
