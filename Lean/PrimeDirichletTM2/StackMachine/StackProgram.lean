import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PrimeDirichletTM2.Model.TimeAndWorkSpace

/-!
# Structured Stack Programs with Exact Time and Peak Working-Space Semantics

Provides a structured imperative language (`Action`, `Prog`) over a finite family of stacks
`K` with alphabets `Γ : K → Type` and finite internal register state `σ`, supporting:
- straight-line single-step actions (`Action`: `push`, `peek`, `pop`, `load`, `branch`),
- sequential composition (`seq`), conditionals (`cond`), `while` loops (`loop`), and
  (possibly recursive) procedure calls (`call`).

The big-step semantics `ExecTS` simultaneously certifies:
1. exact step count `t`,
2. maximum call-stack depth `d`, and
3. peak working-stack symbol count `sp` across every intermediate store.

`Prog.toFinTM2` compiles any procedure table `body : P → Prog P Γ σ` to a single Mathlib
`Turing.FinTM2` machine (with one additional return stack `none : Option K`), and
`ExecTS.toTM2OutputsInTimeSpace` translates any `ExecTS` derivation into a genuine
`PrimeDirichletTM2.Model.TM2OutputsInTimeSpace` certificate (and hence `Turing.TM2OutputsInTime`).
-/

open Turing StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2.StackProg

variable {K : Type} {Γ : K → Type} {σ : Type}

/-- Program store: finite local register `var` and finite family of stacks `stk` (head = top). -/
@[ext]
structure Store (Γ : K → Type) (σ : Type) where
  var : σ
  stk : ∀ k, List (Γ k)

/-- Straight-line stack operations executed in a single `FinTM2` step. -/
inductive Action (Γ : K → Type) (σ : Type) where
  | done
  | push (k : K) (value : σ → Γ k) (next : Action Γ σ)
  | peek (k : K) (update : σ → Option (Γ k) → σ) (next : Action Γ σ)
  | pop (k : K) (update : σ → Option (Γ k) → σ) (next : Action Γ σ)
  | load (update : σ → σ) (next : Action Γ σ)
  | branch (test : σ → Bool) (yes no : Action Γ σ)

namespace Action

variable [DecidableEq K]

/-- Semantics of a straight-line action on a `Store`. -/
def run : Action Γ σ → Store Γ σ → Store Γ σ
  | .done, s => s
  | .push k f a, s => run a ⟨s.var, Function.update s.stk k (f s.var :: s.stk k)⟩
  | .peek k f a, s => run a ⟨f s.var (s.stk k).head?, s.stk⟩
  | .pop k f a, s => run a ⟨f s.var (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | .load f a, s => run a ⟨f s.var, s.stk⟩
  | .branch f a b, s => if f s.var then run a s else run b s

end Action

/-- Structured stack programs calling procedures indexed by `P`. -/
inductive Prog (P : Type) (Γ : K → Type) (σ : Type) where
  | act (a : Action Γ σ)
  | seq (p q : Prog P Γ σ)
  | cond (test : σ → Bool) (p q : Prog P Γ σ)
  | loop (test : σ → Bool) (body : Prog P Γ σ)
  | call (f : P)

/-- Total symbol count across all working stacks (excluding `k₀` and `k₁`) of a `Store`. -/
def storeWorkSpace [DecidableEq K] [Fintype K] (k₀ k₁ : K) (s : Store Γ σ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁), (s.stk k).length

/-- Big-step semantics tracking exact steps `t`, max call-stack depth `d`, and peak store working
space `sp` across every visited configuration (including the start and end stores). -/
inductive ExecTS [DecidableEq K] [Fintype K] {P : Type} (k₀ k₁ : K) (body : P → Prog P Γ σ) :
    Prog P Γ σ → Store Γ σ → ℕ → ℕ → ℕ → Store Γ σ → Prop
  | act (a : Action Γ σ) (s : Store Γ σ) :
      ExecTS k₀ k₁ body (.act a) s 1 0
        (max (storeWorkSpace k₀ k₁ s) (storeWorkSpace k₀ k₁ (a.run s))) (a.run s)
  | seq {p q s t u m n d₁ d₂ sp₁ sp₂} :
      ExecTS k₀ k₁ body p s m d₁ sp₁ t →
      ExecTS k₀ k₁ body q t n d₂ sp₂ u →
      ExecTS k₀ k₁ body (.seq p q) s (m + n) (max d₁ d₂) (max sp₁ sp₂) u
  | cond_true {f p q s t n d sp} :
      f s.var = true →
      ExecTS k₀ k₁ body p s n d sp t →
      ExecTS k₀ k₁ body (.cond f p q) s (n + 1) d (max (storeWorkSpace k₀ k₁ s) sp) t
  | cond_false {f p q s t n d sp} :
      f s.var = false →
      ExecTS k₀ k₁ body q s n d sp t →
      ExecTS k₀ k₁ body (.cond f p q) s (n + 1) d (max (storeWorkSpace k₀ k₁ s) sp) t
  | loop_false {f p s} :
      f s.var = false →
      ExecTS k₀ k₁ body (.loop f p) s 1 0 (storeWorkSpace k₀ k₁ s) s
  | loop_true {f p s t u m n d₁ d₂ sp₁ sp₂} :
      f s.var = true →
      ExecTS k₀ k₁ body p s m d₁ sp₁ t →
      ExecTS k₀ k₁ body (.loop f p) t n d₂ sp₂ u →
      ExecTS k₀ k₁ body (.loop f p) s (m + n + 1) (max d₁ d₂)
        (max (storeWorkSpace k₀ k₁ s) (max sp₁ sp₂)) u
  | call {f s t n d sp} :
      ExecTS k₀ k₁ body (body f) s n d sp t →
      ExecTS k₀ k₁ body (.call f) s (n + 2) (d + 1)
        (max (storeWorkSpace k₀ k₁ s) (max sp (storeWorkSpace k₀ k₁ t))) t

namespace ExecTS

variable [DecidableEq K] [Fintype K] {P : Type} {k₀ k₁ : K} {body : P → Prog P Γ σ}

lemma start_le_space {p s t d sp u} (h : ExecTS k₀ k₁ body p s t d sp u) :
    storeWorkSpace k₀ k₁ s ≤ sp := by
  induction h with
  | act => exact le_max_left _ _
  | seq _ _ ih₁ _ => exact le_trans ih₁ (le_max_left _ _)
  | cond_true => exact le_max_left _ _
  | cond_false => exact le_max_left _ _
  | loop_false => exact le_refl _
  | loop_true => exact le_max_left _ _
  | call => exact le_max_left _ _

lemma end_le_space {p s t d sp u} (h : ExecTS k₀ k₁ body p s t d sp u) :
    storeWorkSpace k₀ k₁ u ≤ sp := by
  induction h with
  | act => exact le_max_right _ _
  | seq _ _ _ ih₂ => exact le_trans ih₂ (le_max_right _ _)
  | cond_true _ _ ih => exact le_trans ih (le_max_right _ _)
  | cond_false _ _ ih => exact le_trans ih (le_max_right _ _)
  | loop_false => exact le_refl _
  | loop_true _ _ _ _ ih₂ => exact le_trans ih₂ (le_trans (le_max_right _ _) (le_max_right _ _))
  | call => exact le_trans (le_max_right _ _) (le_max_right _ _)

end ExecTS

/-! ### Compilation to Mathlib's `Turing.FinTM2` -/

namespace Prog

variable {P : Type}

/-- Control points inside a `Prog`; each becomes one `FinTM2` label. -/
def Labels : Prog P Γ σ → Type
  | .act _ => Unit
  | .seq p q => Labels p ⊕ Labels q
  | .cond _ p q => Unit ⊕ (Labels p ⊕ Labels q)
  | .loop _ p => Unit ⊕ Labels p
  | .call _ => Unit

instance instFintypeLabels : (p : Prog P Γ σ) → Fintype p.Labels
  | .act _ => inferInstanceAs (Fintype Unit)
  | .seq p q =>
      letI := instFintypeLabels p; letI := instFintypeLabels q
      inferInstanceAs (Fintype (p.Labels ⊕ q.Labels))
  | .cond _ p q =>
      letI := instFintypeLabels p; letI := instFintypeLabels q
      inferInstanceAs (Fintype (Unit ⊕ (p.Labels ⊕ q.Labels)))
  | .loop _ p =>
      letI := instFintypeLabels p
      inferInstanceAs (Fintype (Unit ⊕ p.Labels))
  | .call _ => inferInstanceAs (Fintype Unit)

/-- Entry control point of a program. -/
def start : (p : Prog P Γ σ) → p.Labels
  | .act _ => ()
  | .seq p _ => .inl p.start
  | .cond _ _ _ => .inl ()
  | .loop _ _ => .inl ()
  | .call _ => ()

end Prog

variable {P : Type}

/-- Machine labels: `entry`, shared `ret`, and each control point of every procedure body. -/
inductive Lbl (body : P → Prog P Γ σ) where
  | entry
  | ret
  | node (f : P) (l : (body f).Labels)

namespace Lbl

def equivSum (body : P → Prog P Γ σ) :
    Lbl body ≃ Unit ⊕ (Unit ⊕ (f : P) × (body f).Labels) where
  toFun
    | .entry => .inl ()
    | .ret => .inr (.inl ())
    | .node f l => .inr (.inr ⟨f, l⟩)
  invFun
    | .inl () => .entry
    | .inr (.inl ()) => .ret
    | .inr (.inr ⟨f, l⟩) => .node f l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨f, l⟩ <;> rfl

instance [Fintype P] (body : P → Prog P Γ σ) : Fintype (Lbl body) :=
  Fintype.ofEquiv _ (equivSum body).symm

end Lbl

/-- Machine stack indices: `none` is the return stack; `some k` is program stack `k`. -/
abbrev MK (K : Type) := Option K

/-- Machine stack alphabets: the return stack holds `Option (Lbl body)` (`none` = halt). -/
abbrev MΓ (body : P → Prog P Γ σ) : MK K → Type
  | none => Option (Lbl body)
  | some k => Γ k

/-- Machine register state: program register `σ` plus one auxiliary continuation slot. -/
abbrev Mσ (body : P → Prog P Γ σ) := σ × Option (Option (Lbl body))

/-- Lift a straight-line `Action` into a `TM2.Stmt` ending with `exit`. -/
def Action.lift {body : P → Prog P Γ σ} {Λ : Type}
    (exit : TM2.Stmt (MΓ body) Λ (Mσ body)) :
    Action Γ σ → TM2.Stmt (MΓ body) Λ (Mσ body)
  | .done => exit
  | .push k f a => .push (some k) (fun v => f v.1) (a.lift exit)
  | .peek k f a => .peek (some k) (fun v x => (f v.1 x, v.2)) (a.lift exit)
  | .pop k f a => .pop (some k) (fun v x => (f v.1 x, v.2)) (a.lift exit)
  | .load f a => .load (fun v => (f v.1, v.2)) (a.lift exit)
  | .branch f a b => .branch (fun v => f v.1) (a.lift exit) (b.lift exit)

/-- Compile a `Prog` into statements for each of its labels, jumping to `exit` on completion. -/
def Prog.compile (body : P → Prog P Γ σ) :
    (p : Prog P Γ σ) → (p.Labels → Lbl body) → Lbl body →
    p.Labels → TM2.Stmt (MΓ body) (Lbl body) (Mσ body)
  | .act a, _, exit, () => a.lift (.goto (fun _ => exit))
  | .seq p q, emb, _exit, .inl l =>
      p.compile body (fun x => emb (.inl x)) (emb (.inr q.start)) l
  | .seq _ q, emb, exit, .inr l =>
      q.compile body (fun x => emb (.inr x)) exit l
  | .cond test p q, emb, _exit, .inl () =>
      .branch (fun v => test v.1)
        (.goto (fun _ => emb (.inr (.inl p.start))))
        (.goto (fun _ => emb (.inr (.inr q.start))))
  | .cond _ p _, emb, exit, .inr (.inl l) =>
      p.compile body (fun x => emb (.inr (.inl x))) exit l
  | .cond _ _ q, emb, exit, .inr (.inr l) =>
      q.compile body (fun x => emb (.inr (.inr x))) exit l
  | .loop test p, emb, exit, .inl () =>
      .branch (fun v => test v.1)
        (.goto (fun _ => emb (.inr p.start)))
        (.goto (fun _ => exit))
  | .loop _ p, emb, _exit, .inr l =>
      p.compile body (fun x => emb (.inr x)) (emb (.inl ())) l
  | .call g, _, exit, () =>
      .push none (fun _ => some exit) (.goto (fun _ => .node g (body g).start))

/-- Machine transition table: `ret` pops the continuation and clears auxiliary state before
halting (so `haltList` has `var = (s₀, none)`). -/
def machineTable (body : P → Prog P Γ σ) (main : P) :
    Lbl body → TM2.Stmt (MΓ body) (Lbl body) (Mσ body)
  | .entry => .push none (fun _ => none) (.goto (fun _ => .node main (body main).start))
  | .ret =>
      .pop none (fun v x => (v.1, x))
        (.branch (fun v => match v.2 with | some (some _) => true | _ => false)
          (.goto (fun v => match v.2 with | some (some l) => l | _ => .entry))
          (.load (fun v => (v.1, none)) .halt))
  | .node f l => (body f).compile body (Lbl.node f) .ret l

/-- Compile a procedure table `body` with entry `main` into a Mathlib `Turing.FinTM2`. -/
abbrev toFinTM2 [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    (k₀ k₁ : K) [Fintype (Γ k₀)] (s₀ : σ)
    (body : P → Prog P Γ σ) (main : P) : FinTM2 where
  K := MK K
  k₀ := some k₀
  k₁ := some k₁
  Γ := MΓ body
  Λ := Lbl body
  main := .entry
  σ := Mσ body
  initialState := (s₀, none)
  m := machineTable body main

/-! ### Exact Step and Peak Working-Space Simulation -/

section Sim

variable [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
variable {k₀ k₁ : K} [Fintype (Γ k₀)] {s₀ : σ} {body : P → Prog P Γ σ} {main : P}

/-- Combine program stacks `S` and return stack `R` into machine stacks. -/
def mstk (S : ∀ k, List (Γ k)) (R : List (Option (Lbl body))) : ∀ k : MK K, List (MΓ body k)
  | none => R
  | some k => S k

/-- Machine configuration from label `l`, store `s`, auxiliary register `x`, return stack `R`. -/
def mkCfg (l : Option (Lbl body)) (s : Store Γ σ) (x : Option (Option (Lbl body)))
    (R : List (Option (Lbl body))) : (toFinTM2 k₀ k₁ s₀ body main).Cfg :=
  ⟨l, (s.var, x), mstk s.stk R⟩

omit [Fintype K] [Fintype P] [Fintype σ] in
private lemma mstk_update_some (S : ∀ k, List (Γ k)) (R : List (Option (Lbl body))) (k : K)
    (l : List (MΓ body (some k))) :
    Function.update (mstk (body := body) S R) (some k) l = mstk (Function.update S k l) R := by
  funext j
  rcases j with _ | j
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mstk]
    · have h' : (some j : MK K) ≠ some k := fun e => h (Option.some.inj e)
      rw [Function.update_of_ne h']
      exact (Function.update_of_ne h l S).symm

omit [Fintype K] [Fintype P] [Fintype σ] in
private lemma mstk_update_none (S : ∀ k, List (Γ k)) (R R' : List (Option (Lbl body))) :
    Function.update (mstk (body := body) S R) none R' = mstk S R' := by
  funext j
  rcases j with _ | j <;> rfl

/-- Machine working space equals program store working space plus return-stack length! -/
theorem workSpaceCfg_mkCfg (l : Option (Lbl body)) (s : Store Γ σ)
    (x : Option (Option (Lbl body))) (R : List (Option (Lbl body))) :
    workSpaceCfg (toFinTM2 k₀ k₁ s₀ body main) (mkCfg l s x R) =
      storeWorkSpace k₀ k₁ s + R.length := by
  unfold workSpaceCfg storeWorkSpace toFinTM2 mkCfg
  dsimp only
  have hpart :
      (Finset.univ.filter (fun k : MK K => k ≠ some k₀ ∧ k ≠ some k₁)) =
        insert (none : MK K)
          ((Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
            ⟨Option.some, Option.some_injective K⟩) := by
    ext j
    rcases j with _ | j <;> simp
  have hnotmem : (none : MK K) ∉
      (Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
        ⟨Option.some, Option.some_injective K⟩ := by
    simp
  rw [hpart, Finset.sum_insert hnotmem, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, mstk]
  omega

omit [Fintype K] [Fintype P] [Fintype σ] in
private lemma lift_stepAux (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body))
    (a : Action Γ σ) (s : Store Γ σ) (x : Option (Option (Lbl body)))
    (R : List (Option (Lbl body))) :
    TM2.stepAux (a.lift exit) (s.var, x) (mstk s.stk R) =
      TM2.stepAux exit ((a.run s).var, x) (mstk (a.run s).stk R) := by
  induction a generalizing s with
  | done => rfl
  | push k f a ih =>
    simpa [Action.lift, Action.run, TM2.stepAux, mstk, mstk_update_some] using
      ih ⟨s.var, Function.update s.stk k (f s.var :: s.stk k)⟩
  | peek k f a ih =>
    simpa [Action.lift, Action.run, TM2.stepAux, mstk] using
      ih ⟨f s.var (s.stk k).head?, s.stk⟩
  | pop k f a ih =>
    simpa [Action.lift, Action.run, TM2.stepAux, mstk, mstk_update_some] using
      ih ⟨f s.var (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | load f a ih =>
    simpa [Action.lift, Action.run, TM2.stepAux] using
      ih ⟨f s.var, s.stk⟩
  | branch f a b iha ihb =>
    simp only [Action.lift, Action.run, TM2.stepAux]
    cases h : f s.var <;> simp [iha, ihb]

/-- Trace simulation invariant: stepping `tm` from `c₁` reaches `c₂` in `t` steps, and every
intermediate configuration `i ≤ t` has working space at most `bound`. -/
structure Trace (tm : FinTM2) (c₁ c₂ : tm.Cfg) (t bound : ℕ) : Prop where
  evals : (flip bind tm.step)^[t] (some c₁) = some c₂
  space_le : ∀ i ≤ t, ∀ c, (flip bind tm.step)^[i] (some c₁) = some c → workSpaceCfg tm c ≤ bound

private lemma Trace.refl {tm : FinTM2} {c : tm.Cfg} {b : ℕ} (hb : workSpaceCfg tm c ≤ b) :
    Trace tm c c 0 b :=
  ⟨rfl, fun i hi c' hc' => by
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hc'
    subst hc'; exact hb⟩

private lemma Trace.step1 {tm : FinTM2} {c₁ c₂ : tm.Cfg} {b : ℕ}
    (hstep : tm.step c₁ = some c₂)
    (hb₁ : workSpaceCfg tm c₁ ≤ b) (hb₂ : workSpaceCfg tm c₂ ≤ b) :
    Trace tm c₁ c₂ 1 b :=
  ⟨by change tm.step c₁ = some c₂; exact hstep, fun i hi c hc => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp only [Function.iterate_zero_apply, Option.some.injEq] at hc; subst hc; exact hb₁
    · change tm.step c₁ = some c at hc
      rw [hstep] at hc
      exact Option.some.inj hc ▸ hb₂⟩

private lemma Trace.trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {t₁ t₂ b₁ b₂ : ℕ}
    (h₁ : Trace tm c₁ c₂ t₁ b₁) (h₂ : Trace tm c₂ c₃ t₂ b₂) :
    Trace tm c₁ c₃ (t₁ + t₂) (max b₁ b₂) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h₁.evals, h₂.evals]
  · intro i hi c hc
    by_cases hilt : i ≤ t₁
    · exact le_trans (h₁.space_le i hilt c hc) (le_max_left _ _)
    · have hj : i - t₁ ≤ t₂ := by omega
      have heq : i = (i - t₁) + t₁ := by omega
      rw [heq, Function.iterate_add_apply, h₁.evals] at hc
      exact le_trans (h₂.space_le (i - t₁) hj c hc) (le_max_right _ _)

private lemma Trace.mono_space {tm : FinTM2} {c₁ c₂ : tm.Cfg} {t b₁ b₂ : ℕ}
    (h : Trace tm c₁ c₂ t b₁) (hb : b₁ ≤ b₂) : Trace tm c₁ c₂ t b₂ :=
  ⟨h.evals, fun i hi c hc => le_trans (h.space_le i hi c hc) hb⟩

/-- Structural simulation of any compiled subprogram `p` embedded at `emb` with continuation `exit`. -/
private theorem compile_trace :
    ∀ {p : Prog P Γ σ} {s : Store Γ σ} {t d sp : ℕ} {u : Store Γ σ},
      ExecTS k₀ k₁ body p s t d sp u →
      ∀ (emb : p.Labels → Lbl body) (exit : Lbl body),
        (∀ l, machineTable body main (emb l) = p.compile body emb exit l) →
        ∀ (x : Option (Option (Lbl body))) (R : List (Option (Lbl body))),
        ∃ x',
          Trace (toFinTM2 k₀ k₁ s₀ body main)
            (mkCfg (some (emb p.start)) s x R)
            (mkCfg (some exit) u x' R)
            t (sp + R.length + d) := by
  intro p s t d sp u hex
  induction hex with
  | act a s =>
    intro emb exit hcomp x R
    refine ⟨x, Trace.step1 ?_ ?_ ?_⟩
    · simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, Prog.start, hcomp (), Prog.compile,
        lift_stepAux, TM2.stepAux]; rfl
    · rw [workSpaceCfg_mkCfg]; have := le_max_left (storeWorkSpace k₀ k₁ s) (storeWorkSpace k₀ k₁ (a.run s)); omega
    · rw [workSpaceCfg_mkCfg]; have := le_max_right (storeWorkSpace k₀ k₁ s) (storeWorkSpace k₀ k₁ (a.run s)); omega
  | @seq p q s t u m n d₁ d₂ sp₁ sp₂ _ _ ih₁ ih₂ =>
    intro emb exit hcomp x R
    rcases ih₁ (fun l => emb (.inl l)) (emb (.inr q.start)) (fun l => hcomp (.inl l)) x R with ⟨x₁, tr₁⟩
    rcases ih₂ (fun l => emb (.inr l)) exit (fun l => hcomp (.inr l)) x₁ R with ⟨x₂, tr₂⟩
    refine ⟨x₂, (tr₁.trans tr₂).mono_space ?_⟩
    omega
  | @cond_true f p q s t n d sp hf _ ih =>
    intro emb exit hcomp x R
    have hstep : (toFinTM2 k₀ k₁ s₀ body main).step (mkCfg (some (emb (.inl ()))) s x R) =
        some (mkCfg (some (emb (.inr (.inl p.start)))) s x R) := by
      simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, hcomp (.inl ()), Prog.compile,
        TM2.stepAux, hf]; rfl
    have tr₀ : Trace (toFinTM2 k₀ k₁ s₀ body main)
        (mkCfg (some (emb (.inl ()))) s x R)
        (mkCfg (some (emb (.inr (.inl p.start)))) s x R) 1 (storeWorkSpace k₀ k₁ s + R.length) :=
      Trace.step1 hstep (by rw [workSpaceCfg_mkCfg]) (by rw [workSpaceCfg_mkCfg])
    rcases ih (fun l => emb (.inr (.inl l))) exit (fun l => hcomp (.inr (.inl l))) x R with ⟨x', tr₁⟩
    refine ⟨x', ?_⟩
    have htr := (tr₀.trans tr₁).mono_space (by omega :
      max (storeWorkSpace k₀ k₁ s + R.length) (sp + R.length + d) ≤
        max (storeWorkSpace k₀ k₁ s) sp + R.length + d)
    have htime : 1 + n = n + 1 := Nat.add_comm 1 n
    simpa [Prog.start, htime] using htr
  | @cond_false f p q s t n d sp hf _ ih =>
    intro emb exit hcomp x R
    have hstep : (toFinTM2 k₀ k₁ s₀ body main).step (mkCfg (some (emb (.inl ()))) s x R) =
        some (mkCfg (some (emb (.inr (.inr q.start)))) s x R) := by
      simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, hcomp (.inl ()), Prog.compile,
        TM2.stepAux, hf]; rfl
    have tr₀ : Trace (toFinTM2 k₀ k₁ s₀ body main)
        (mkCfg (some (emb (.inl ()))) s x R)
        (mkCfg (some (emb (.inr (.inr q.start)))) s x R) 1 (storeWorkSpace k₀ k₁ s + R.length) :=
      Trace.step1 hstep (by rw [workSpaceCfg_mkCfg]) (by rw [workSpaceCfg_mkCfg])
    rcases ih (fun l => emb (.inr (.inr l))) exit (fun l => hcomp (.inr (.inr l))) x R with ⟨x', tr₁⟩
    refine ⟨x', ?_⟩
    have htr := (tr₀.trans tr₁).mono_space (by omega :
      max (storeWorkSpace k₀ k₁ s + R.length) (sp + R.length + d) ≤
        max (storeWorkSpace k₀ k₁ s) sp + R.length + d)
    have htime : 1 + n = n + 1 := Nat.add_comm 1 n
    simpa [Prog.start, htime] using htr
  | loop_false hf =>
    intro emb exit hcomp x R
    refine ⟨x, Trace.step1 ?_ ?_ ?_⟩
    · simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, Prog.start, hcomp (.inl ()),
        Prog.compile, TM2.stepAux, hf]; rfl
    · rw [workSpaceCfg_mkCfg]; omega
    · rw [workSpaceCfg_mkCfg]; omega
  | @loop_true f p s t u m n d₁ d₂ sp₁ sp₂ hf _ _ ihp ihloop =>
    intro emb exit hcomp x R
    have hstep : (toFinTM2 k₀ k₁ s₀ body main).step (mkCfg (some (emb (.inl ()))) s x R) =
        some (mkCfg (some (emb (.inr p.start))) s x R) := by
      simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, hcomp (.inl ()), Prog.compile,
        TM2.stepAux, hf]; rfl
    have tr₀ : Trace (toFinTM2 k₀ k₁ s₀ body main)
        (mkCfg (some (emb (.inl ()))) s x R)
        (mkCfg (some (emb (.inr p.start))) s x R) 1 (storeWorkSpace k₀ k₁ s + R.length) :=
      Trace.step1 hstep (by rw [workSpaceCfg_mkCfg]) (by rw [workSpaceCfg_mkCfg])
    rcases ihp (fun l => emb (.inr l)) (emb (.inl ())) (fun l => hcomp (.inr l)) x R with ⟨x₁, tr₁⟩
    rcases ihloop emb exit hcomp x₁ R with ⟨x₂, tr₂⟩
    refine ⟨x₂, ?_⟩
    have hbd : max (max (storeWorkSpace k₀ k₁ s + R.length) (sp₁ + R.length + d₁))
        (sp₂ + R.length + d₂) ≤
        max (storeWorkSpace k₀ k₁ s) (max sp₁ sp₂) + R.length + max d₁ d₂ := by omega
    have htr := ((tr₀.trans tr₁).trans tr₂).mono_space hbd
    have htime : 1 + m + n = m + n + 1 := by omega
    simpa [Prog.start, htime] using htr
  | @call g s t n d sp _ ih =>
    intro emb exit hcomp x R
    have hcall : (toFinTM2 k₀ k₁ s₀ body main).step (mkCfg (some (emb ())) s x R) =
        some (mkCfg (some (.node g (body g).start)) s x (some exit :: R)) := by
      simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, hcomp (), Prog.compile, TM2.stepAux,
        mstk, mstk_update_none]; rfl
    have tr_push : Trace (toFinTM2 k₀ k₁ s₀ body main)
        (mkCfg (some (emb ())) s x R)
        (mkCfg (some (.node g (body g).start)) s x (some exit :: R))
        1 (storeWorkSpace k₀ k₁ s + (R.length + 1)) :=
      Trace.step1 hcall (by rw [workSpaceCfg_mkCfg]; omega) (by rw [workSpaceCfg_mkCfg]; simp)
    rcases ih (Lbl.node g) .ret (fun _ => rfl) x (some exit :: R) with ⟨x₁, tr_body⟩
    have hret : (toFinTM2 k₀ k₁ s₀ body main).step (mkCfg (some .ret) t x₁ (some exit :: R)) =
        some (mkCfg (some exit) t (some (some exit)) R) := by
      simp only [FinTM2.step, toFinTM2, TM2.step, mkCfg, machineTable, TM2.stepAux,
        mstk, mstk_update_none]; rfl
    have tr_pop : Trace (toFinTM2 k₀ k₁ s₀ body main)
        (mkCfg (some .ret) t x₁ (some exit :: R))
        (mkCfg (some exit) t (some (some exit)) R)
        1 (storeWorkSpace k₀ k₁ t + (R.length + 1)) :=
      Trace.step1 hret (by rw [workSpaceCfg_mkCfg]; simp) (by rw [workSpaceCfg_mkCfg]; omega)
    refine ⟨some (some exit), ?_⟩
    have hlen : (some exit :: R).length = R.length + 1 := rfl
    have hbd : max (max (storeWorkSpace k₀ k₁ s + (R.length + 1))
        (sp + (some exit :: R).length + d))
        (storeWorkSpace k₀ k₁ t + (R.length + 1)) ≤
        max (storeWorkSpace k₀ k₁ s) (max sp (storeWorkSpace k₀ k₁ t)) + R.length + (d + 1) := by
      rw [hlen]; omega
    have htr := ((tr_push.trans tr_body).trans tr_pop).mono_space hbd
    have htime : 1 + n + 1 = n + 2 := by omega
    simpa [Prog.start, htime] using htr

/-- Initial program store with `l` on `k₀` and all other stacks empty. -/
def initStore (k₀ : K) (s₀ : σ) (l : List (Γ k₀)) : Store Γ σ where
  var := s₀
  stk k := if h : k = k₀ then h ▸ l else []

/-- Final program store with `l'` on `k₁`, `var = s₀`, and all other stacks empty. -/
def haltStore (k₁ : K) (s₀ : σ) (l' : List (Γ k₁)) : Store Γ σ where
  var := s₀
  stk k := if h : k = k₁ then h ▸ l' else []

private lemma mkCfg_init (l : List (Γ k₀)) :
    mkCfg (body := body) (main := main) (k₀ := k₀) (k₁ := k₁) (s₀ := s₀)
      (some .entry) (initStore k₀ s₀ l) none [] =
      initList (toFinTM2 k₀ k₁ s₀ body main) l := by
  unfold mkCfg initList toFinTM2
  congr 1
  funext j
  rcases j with _ | j
  · simp [mstk]
  · by_cases h : j = k₀
    · subst h; simp [mstk, initStore]
    · have h' : (some j : MK K) ≠ some k₀ := fun e => h (Option.some.inj e)
      simp [mstk, initStore, h, h']

private lemma mkCfg_halt (l' : List (Γ k₁)) :
    mkCfg (body := body) (main := main) (k₀ := k₀) (k₁ := k₁) (s₀ := s₀)
      none (haltStore k₁ s₀ l') none [] =
      haltList (toFinTM2 k₀ k₁ s₀ body main) l' := by
  unfold mkCfg haltList toFinTM2
  congr 1
  funext j
  rcases j with _ | j
  · simp [mstk]
  · by_cases h : j = k₁
    · subst h; simp [mstk, haltStore]
    · have h' : (some j : MK K) ≠ some k₁ := fun e => h (Option.some.inj e)
      simp [mstk, haltStore, h, h']

/-- **Main Compiler Theorem (`ExecTS.toTM2OutputsInTimeSpace`):**
Any execution of `body main` from `initStore` to `haltStore` in `t` steps, call depth `d`, and peak
store space `sp` yields a genuine Mathlib `TM2OutputsInTimeSpace` certificate for `toFinTM2` in
`t + 2` steps and peak working space `sp + d + 1`! -/
def ExecTS.toTM2OutputsInTimeSpace
    {l : List (Γ k₀)} {l' : List (Γ k₁)} {t d sp : ℕ}
    (hex : ExecTS k₀ k₁ body (body main) (initStore k₀ s₀ l) t d sp (haltStore k₁ s₀ l')) :
    TM2OutputsInTimeSpace (toFinTM2 k₀ k₁ s₀ body main) l (some l') (t + 2) (sp + d + 1) := by
  have htr_all : Trace (toFinTM2 k₀ k₁ s₀ body main)
      (mkCfg (some .entry) (initStore k₀ s₀ l) none [])
      (mkCfg none (haltStore k₁ s₀ l') none [])
      (t + 2) (sp + d + 1) := by
    let tm := toFinTM2 k₀ k₁ s₀ body main
    have h_entry : tm.step (mkCfg (some .entry) (initStore k₀ s₀ l) none []) =
        some (mkCfg (some (.node main (body main).start)) (initStore k₀ s₀ l) none [none]) := by
      simp only [tm, FinTM2.step, toFinTM2, TM2.step, mkCfg, machineTable, TM2.stepAux,
        mstk, mstk_update_none]; rfl
    have tr_entry : Trace tm
        (mkCfg (some .entry) (initStore k₀ s₀ l) none [])
        (mkCfg (some (.node main (body main).start)) (initStore k₀ s₀ l) none [none])
        1 (storeWorkSpace k₀ k₁ (initStore k₀ s₀ l) + 1) :=
      Trace.step1 h_entry (by rw [workSpaceCfg_mkCfg]; simp) (by rw [workSpaceCfg_mkCfg]; simp)
    rcases compile_trace (k₀ := k₀) (k₁ := k₁) (s₀ := s₀) (main := main)
        hex (Lbl.node main) .ret (fun _ => rfl) none [none] with ⟨x₁, tr_body⟩
    have h_halt : tm.step (mkCfg (some .ret) (haltStore k₁ s₀ l') x₁ [none]) =
        some (mkCfg none (haltStore k₁ s₀ l') none []) := by
      simp only [tm, FinTM2.step, toFinTM2, TM2.step, mkCfg, machineTable, TM2.stepAux,
        mstk, mstk_update_none]; rfl
    have tr_halt : Trace tm
        (mkCfg (some .ret) (haltStore k₁ s₀ l') x₁ [none])
        (mkCfg none (haltStore k₁ s₀ l') none [])
        1 (storeWorkSpace k₀ k₁ (haltStore k₁ s₀ l') + 1) :=
      Trace.step1 h_halt (by rw [workSpaceCfg_mkCfg]; simp) (by rw [workSpaceCfg_mkCfg]; simp)
    have hstart_le : storeWorkSpace k₀ k₁ (initStore k₀ s₀ l) ≤ sp := hex.start_le_space
    have hend_le : storeWorkSpace k₀ k₁ (haltStore k₁ s₀ l') ≤ sp := hex.end_le_space
    have hlen1 : ([none] : List (Option (Lbl body))).length = 1 := rfl
    have hbd : max (max (storeWorkSpace k₀ k₁ (initStore k₀ s₀ l) + 1)
        (sp + ([none] : List (Option (Lbl body))).length + d))
        (storeWorkSpace k₀ k₁ (haltStore k₁ s₀ l') + 1) ≤ sp + d + 1 := by
      rw [hlen1]; omega
    have htr := ((tr_entry.trans tr_body).trans tr_halt).mono_space hbd
    have htime : 1 + t + 1 = t + 2 := by omega
    simpa [htime] using htr
  refine ⟨⟨⟨t + 2, ?_⟩, le_refl _⟩, ?_⟩
  · rw [← mkCfg_init (body := body) (main := main) (k₀ := k₀) (k₁ := k₁) (s₀ := s₀) l]
    simpa [Option.map, mkCfg_halt] using htr_all.evals
  · intro i hi c hc
    rw [← mkCfg_init (body := body) (main := main) (k₀ := k₀) (k₁ := k₁) (s₀ := s₀) l] at hc
    exact htr_all.space_le i hi c hc

end Sim

end PrimeDirichletTM2.TM2.StackProg
