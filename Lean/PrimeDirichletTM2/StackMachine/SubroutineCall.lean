import PrimeDirichletTM2.StackMachine.StackProgram

/-!
# Compositional `RunsWithin` & `CleanCall` Subroutine Discipline

Provides inequality-based big-step verification (`RunsWithin`), general bounded and potential-based
loop induction rules, stack-preservation contracts (`Preserves`, `CleanCall`) for modular subroutine composition,
and direct lifting to `Model.TM2OutputsInTimeSpace` and `Model.TM2ComputableInTimeSpace`.
-/

open Turing Computability PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

section RunsWithin

variable {K : Type} {Γ : K → Type} {σ P : Type} [DecidableEq K] [Fintype K]
variable (k₀ k₁ : K) (body : P → Prog P Γ σ)

/-- Execution of `p` from `s` to `u` within worst-case step budget `T`, call depth `D`, and peak
store working-space budget `S`. -/
def RunsWithin (p : Prog P Γ σ) (s : Store Γ σ) (T D S : ℕ) (u : Store Γ σ) : Prop :=
  ∃ t d sp, t ≤ T ∧ d ≤ D ∧ sp ≤ S ∧ ExecTS k₀ k₁ body p s t d sp u

variable {k₀ k₁ body}

lemma RunsWithin.of_exec {p : Prog P Γ σ} {s u : Store Γ σ} {t d sp : ℕ}
    (h : ExecTS k₀ k₁ body p s t d sp u) :
    RunsWithin k₀ k₁ body p s t d sp u :=
  ⟨t, d, sp, le_rfl, le_rfl, le_rfl, h⟩

lemma RunsWithin.mono {p : Prog P Γ σ} {s u : Store Γ σ} {T T' D D' S S' : ℕ}
    (h : RunsWithin k₀ k₁ body p s T D S u)
    (hT : T ≤ T') (hD : D ≤ D') (hS : S ≤ S') :
    RunsWithin k₀ k₁ body p s T' D' S' u := by
  rcases h with ⟨t, d, sp, ht, hd, hsp, hex⟩
  exact ⟨t, d, sp, le_trans ht hT, le_trans hd hD, le_trans hsp hS, hex⟩

lemma RunsWithin.start_le_space {p : Prog P Γ σ} {s u : Store Γ σ} {T D S : ℕ}
    (h : RunsWithin k₀ k₁ body p s T D S u) :
    storeWorkSpace k₀ k₁ s ≤ S := by
  rcases h with ⟨_, _, _, _, _, hsp, hex⟩
  exact le_trans hex.start_le_space hsp

lemma RunsWithin.end_le_space {p : Prog P Γ σ} {s u : Store Γ σ} {T D S : ℕ}
    (h : RunsWithin k₀ k₁ body p s T D S u) :
    storeWorkSpace k₀ k₁ u ≤ S := by
  rcases h with ⟨_, _, _, _, _, hsp, hex⟩
  exact le_trans hex.end_le_space hsp

lemma RunsWithin.act (a : Action Γ σ) (s : Store Γ σ) :
    RunsWithin k₀ k₁ body (.act a) s 1 0
      (max (storeWorkSpace k₀ k₁ s) (storeWorkSpace k₀ k₁ (a.run s))) (a.run s) :=
  RunsWithin.of_exec (ExecTS.act a s)

lemma RunsWithin.act_le (a : Action Γ σ) (s : Store Γ σ) {S : ℕ}
    (h1 : storeWorkSpace k₀ k₁ s ≤ S) (h2 : storeWorkSpace k₀ k₁ (a.run s) ≤ S) :
    RunsWithin k₀ k₁ body (.act a) s 1 0 S (a.run s) :=
  (RunsWithin.act a s).mono le_rfl le_rfl (max_le h1 h2)

lemma RunsWithin.seq {p q : Prog P Γ σ} {s t u : Store Γ σ}
    {T₁ T₂ D₁ D₂ S₁ S₂ : ℕ}
    (hp : RunsWithin k₀ k₁ body p s T₁ D₁ S₁ t)
    (hq : RunsWithin k₀ k₁ body q t T₂ D₂ S₂ u) :
    RunsWithin k₀ k₁ body (.seq p q) s (T₁ + T₂) (max D₁ D₂) (max S₁ S₂) u := by
  rcases hp with ⟨t₁, d₁, sp₁, ht₁, hd₁, hsp₁, hex₁⟩
  rcases hq with ⟨t₂, d₂, sp₂, ht₂, hd₂, hsp₂, hex₂⟩
  exact ⟨t₁ + t₂, max d₁ d₂, max sp₁ sp₂,
    Nat.add_le_add ht₁ ht₂, max_le_max hd₁ hd₂, max_le_max hsp₁ hsp₂,
    ExecTS.seq hex₁ hex₂⟩

lemma RunsWithin.cond_true {f : σ → Bool} {p q : Prog P Γ σ} {s u : Store Γ σ}
    {T D S : ℕ} (hf : f s.var = true)
    (hp : RunsWithin k₀ k₁ body p s T D S u) :
    RunsWithin k₀ k₁ body (.cond f p q) s (T + 1) D S u := by
  rcases hp with ⟨t, d, sp, ht, hd, hsp, hex⟩
  have hstart : storeWorkSpace k₀ k₁ s ≤ sp := hex.start_le_space
  exact ⟨t + 1, d, max (storeWorkSpace k₀ k₁ s) sp,
    Nat.add_le_add_right ht 1, hd, max_le (le_trans hstart hsp) hsp,
    ExecTS.cond_true hf hex⟩

lemma RunsWithin.cond_false {f : σ → Bool} {p q : Prog P Γ σ} {s u : Store Γ σ}
    {T D S : ℕ} (hf : f s.var = false)
    (hq : RunsWithin k₀ k₁ body q s T D S u) :
    RunsWithin k₀ k₁ body (.cond f p q) s (T + 1) D S u := by
  rcases hq with ⟨t, d, sp, ht, hd, hsp, hex⟩
  have hstart : storeWorkSpace k₀ k₁ s ≤ sp := hex.start_le_space
  exact ⟨t + 1, d, max (storeWorkSpace k₀ k₁ s) sp,
    Nat.add_le_add_right ht 1, hd, max_le (le_trans hstart hsp) hsp,
    ExecTS.cond_false hf hex⟩

lemma RunsWithin.loop_false {f : σ → Bool} {p : Prog P Γ σ} {s : Store Γ σ}
    (hf : f s.var = false) :
    RunsWithin k₀ k₁ body (.loop f p) s 1 0 (storeWorkSpace k₀ k₁ s) s :=
  RunsWithin.of_exec (ExecTS.loop_false hf)

lemma RunsWithin.loop_true {f : σ → Bool} {p : Prog P Γ σ} {s t u : Store Γ σ}
    {T₁ T₂ D₁ D₂ S₁ S₂ : ℕ} (hf : f s.var = true)
    (hp : RunsWithin k₀ k₁ body p s T₁ D₁ S₁ t)
    (hloop : RunsWithin k₀ k₁ body (.loop f p) t T₂ D₂ S₂ u) :
    RunsWithin k₀ k₁ body (.loop f p) s (T₁ + T₂ + 1) (max D₁ D₂) (max S₁ S₂) u := by
  rcases hp with ⟨t₁, d₁, sp₁, ht₁, hd₁, hsp₁, hex₁⟩
  rcases hloop with ⟨t₂, d₂, sp₂, ht₂, hd₂, hsp₂, hex₂⟩
  have hstart : storeWorkSpace k₀ k₁ s ≤ sp₁ := hex₁.start_le_space
  refine ⟨t₁ + t₂ + 1, max d₁ d₂, max (storeWorkSpace k₀ k₁ s) (max sp₁ sp₂), ?_, ?_, ?_,
    ExecTS.loop_true hf hex₁ hex₂⟩
  · omega
  · exact max_le_max hd₁ hd₂
  · exact max_le (le_trans hstart (le_trans hsp₁ (le_max_left _ _))) (max_le_max hsp₁ hsp₂)

lemma RunsWithin.call {g : P} {s u : Store Γ σ} {T D S : ℕ}
    (hg : RunsWithin k₀ k₁ body (body g) s T D S u) :
    RunsWithin k₀ k₁ body (.call g) s (T + 2) (D + 1) S u := by
  rcases hg with ⟨t, d, sp, ht, hd, hsp, hex⟩
  have hstart : storeWorkSpace k₀ k₁ s ≤ sp := hex.start_le_space
  have hend : storeWorkSpace k₀ k₁ u ≤ sp := hex.end_le_space
  refine ⟨t + 2, d + 1, max (storeWorkSpace k₀ k₁ s) (max sp (storeWorkSpace k₀ k₁ u)),
    by omega, by omega, ?_, ExecTS.call hex⟩
  exact max_le (le_trans hstart hsp) (max_le hsp (le_trans hend hsp))

/-- General well-founded induction rule for `Prog.loop` with an explicit variant `Φ`, invariant `I`,
per-iteration time budget `stepT s`, depth `D`, and peak space `S`. Useful for both uniform loops
and amortized loops (where `Φ` or `cost` tracks potential). -/
theorem RunsWithin.loop_general
    {f : σ → Bool} {p : Prog P Γ σ}
    (I : Store Γ σ → Prop)
    (Φ : Store Γ σ → ℕ)
    (cost : Store Γ σ → ℕ)
    (D S : ℕ)
    (hstep : ∀ s, I s → f s.var = true →
      ∃ t, I t ∧ Φ t < Φ s ∧
        ∃ stepT, stepT + cost t + 1 ≤ cost s ∧
        RunsWithin k₀ k₁ body p s stepT D S t)
    (hdone : ∀ s, I s → f s.var = false →
      1 ≤ cost s ∧ storeWorkSpace k₀ k₁ s ≤ S) :
    ∀ s, I s → ∃ u, I u ∧ f u.var = false ∧
      RunsWithin k₀ k₁ body (.loop f p) s (cost s) D S u := by
  intro s hs
  generalize hn : Φ s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases hf : f s.var with
    | false =>
      rcases hdone s hs hf with ⟨hc, hspace⟩
      exact ⟨s, hs, hf, (RunsWithin.loop_false hf).mono hc (Nat.zero_le D) hspace⟩
    | true =>
      rcases hstep s hs hf with ⟨t, ht, hlt, stepT, hcost, hrun⟩
      have hlt' : Φ t < n := hn ▸ hlt
      rcases ih (Φ t) hlt' t ht rfl with ⟨u, hu, huf, hloop⟩
      refine ⟨u, hu, huf, (RunsWithin.loop_true hf hrun hloop).mono hcost ?_ ?_⟩
      · exact max_le le_rfl le_rfl
      · exact max_le le_rfl le_rfl

/-- Uniform-cost specialization of `RunsWithin.loop_general`: if each iteration reduces `Φ` by at
least `1`, takes at most `stepT` steps, depth `D`, and peak space `S`, then the loop finishes in at
most `Φ s * (stepT + 1) + 1` steps. -/
theorem RunsWithin.loop_uniform
    {f : σ → Bool} {p : Prog P Γ σ}
    (I : Store Γ σ → Prop)
    (Φ : Store Γ σ → ℕ)
    (stepT D S : ℕ)
    (hstep : ∀ s, I s → f s.var = true →
      ∃ t, I t ∧ Φ t < Φ s ∧ RunsWithin k₀ k₁ body p s stepT D S t)
    (hdone : ∀ s, I s → f s.var = false → storeWorkSpace k₀ k₁ s ≤ S) :
    ∀ s, I s → ∃ u, I u ∧ f u.var = false ∧
      RunsWithin k₀ k₁ body (.loop f p) s (Φ s * (stepT + 1) + 1) D S u := by
  refine RunsWithin.loop_general I Φ (fun s => Φ s * (stepT + 1) + 1) D S ?_ ?_
  · intro s hs hf
    rcases hstep s hs hf with ⟨t, ht, hlt, hrun⟩
    refine ⟨t, ht, hlt, stepT, ?_, hrun⟩
    have hle : Φ t + 1 ≤ Φ s := hlt
    calc
      stepT + (Φ t * (stepT + 1) + 1) + 1
        = (Φ t + 1) * (stepT + 1) + 1 := by ring
      _ ≤ Φ s * (stepT + 1) + 1 := by gcongr
  · intro s hs hf
    exact ⟨by omega, hdone s hs hf⟩

/-! ### Clean Subroutine Discipline (`Preserves`, `CleanCall`) -/

/-- A subroutine preserves every stack outside `touched` and clears every stack in `scratch`. -/
structure Preserves (touched scratch : K → Prop) (s u : Store Γ σ) : Prop where
  untouched : ∀ k, ¬ touched k → u.stk k = s.stk k
  scratch_clean : ∀ k, scratch k → s.stk k = [] → u.stk k = []

omit [DecidableEq K] [Fintype K] in
lemma Preserves.refl {touched scratch : K → Prop} (s : Store Γ σ) :
    Preserves touched scratch s s :=
  ⟨fun _ _ => rfl, fun _ _ h => h⟩

omit [DecidableEq K] [Fintype K] in
lemma Preserves.trans {t₁ t₂ sc₁ sc₂ : K → Prop} {s t u : Store Γ σ}
    (h₁ : Preserves t₁ sc₁ s t) (h₂ : Preserves t₂ sc₂ t u) :
    Preserves (fun k => t₁ k ∨ t₂ k) (fun k => (sc₁ k ∧ ¬ t₂ k) ∨ (sc₁ k ∧ sc₂ k) ∨ (¬ t₁ k ∧ sc₂ k)) s u where
  untouched k hk := by
    have hk₁ : ¬ t₁ k := fun h => hk (.inl h)
    have hk₂ : ¬ t₂ k := fun h => hk (.inr h)
    rw [h₂.untouched k hk₂, h₁.untouched k hk₁]
  scratch_clean k hk hnil := by
    rcases hk with ⟨hs₁, hnt₂⟩ | ⟨hs₁, hs₂⟩ | ⟨hnt₁, hs₂⟩
    · rw [h₂.untouched k hnt₂, h₁.scratch_clean k hs₁ hnil]
    · exact h₂.scratch_clean k hs₂ (h₁.scratch_clean k hs₁ hnil)
    · exact h₂.scratch_clean k hs₂ (by rw [h₁.untouched k hnt₁]; exact hnil)

omit [DecidableEq K] [Fintype K] in
lemma Preserves.trans_same {touched scratch : K → Prop} {s t u : Store Γ σ}
    (h₁ : Preserves touched scratch s t) (h₂ : Preserves touched scratch t u) :
    Preserves touched scratch s u where
  untouched k hk := by rw [h₂.untouched k hk, h₁.untouched k hk]
  scratch_clean k hk hnil := h₂.scratch_clean k hk (h₁.scratch_clean k hk hnil)

/-- Frame-aware clean call specification: starting from any store satisfying `Pre s`, the program
`p` halts in a store `u` satisfying `Post s u`, preserves all stacks outside `touched`, restores all
`scratch` stacks to `[]`, and stays within `T s` steps, depth `D`, and additive peak workspace
`storeWorkSpace k₀ k₁ s + extraSpace s`. -/
def CleanCall (k₀ k₁ : K) (body : P → Prog P Γ σ)
    (p : Prog P Γ σ)
    (touched scratch : K → Prop)
    (Pre : Store Γ σ → Prop) (Post : Store Γ σ → Store Γ σ → Prop)
    (T : Store Γ σ → ℕ) (D : ℕ) (extraSpace : Store Γ σ → ℕ) : Prop :=
  ∀ s, Pre s → ∃ u,
    Post s u ∧
    Preserves touched scratch s u ∧
    RunsWithin k₀ k₁ body p s (T s) D (storeWorkSpace k₀ k₁ s + extraSpace s) u

lemma CleanCall.call_proc {g : P} {touched scratch : K → Prop}
    {Pre : Store Γ σ → Prop} {Post : Store Γ σ → Store Γ σ → Prop}
    {T : Store Γ σ → ℕ} {D : ℕ} {extraSpace : Store Γ σ → ℕ}
    (h : CleanCall k₀ k₁ body (body g) touched scratch Pre Post T D extraSpace) :
    CleanCall k₀ k₁ body (.call g) touched scratch Pre Post
      (fun s => T s + 2) (D + 1) extraSpace := by
  intro s hs
  rcases h s hs with ⟨u, hpost, hpres, hrun⟩
  exact ⟨u, hpost, hpres, hrun.call⟩

/-! ### Lifting `RunsWithin` to `Model.TM2OutputsInTimeSpace` & `Model.TM2ComputableInTimeSpace` -/

/-- Monotonicity of `TM2OutputsInTimeSpace` in time and peak space bounds. -/
def _root_.PrimeDirichletTM2.Model.TM2OutputsInTimeSpace.mono {tm : FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : Option (List (tm.Γ tm.k₁))} {t t' s s' : ℕ}
    (h : TM2OutputsInTimeSpace tm l l' t s) (ht : t ≤ t') (hs : s ≤ s') :
    TM2OutputsInTimeSpace tm l l' t' s' where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m ht
  space_le i hi c hc := le_trans (h.space_le i hi c hc) hs

/-- Lift any `RunsWithin` proof for `body main` directly to `TM2OutputsInTimeSpace`. -/
noncomputable def RunsWithin.toTM2OutputsInTimeSpace
    [Fintype P] [Fintype σ] [Fintype (Γ k₀)]
    {s₀ : σ} {main : P} {l : List (Γ k₀)} {l' : List (Γ k₁)} {T D S : ℕ}
    (h : RunsWithin k₀ k₁ body (body main) (initStore k₀ s₀ l) T D S (haltStore k₁ s₀ l')) :
    TM2OutputsInTimeSpace (toFinTM2 k₀ k₁ s₀ body main) l (some l') (T + 2) (S + D + 1) :=
  let t := Classical.choose h
  let ht := Classical.choose_spec h
  let d := Classical.choose ht
  let hd := Classical.choose_spec ht
  let sp := Classical.choose hd
  let hsp := Classical.choose_spec hd
  (hsp.2.2.2.toTM2OutputsInTimeSpace).mono (by have := hsp.1; omega)
    (by have := hsp.2.1; have := hsp.2.2.1; omega)

/-- Package a compiled `StackProg` with a family of `RunsWithin` proofs into a complete
`TM2ComputableInTimeSpace` certificate! -/
noncomputable def toTM2ComputableInTimeSpace
    [Fintype P] [Fintype σ]
    {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (k₀ k₁ : K) (s₀ : σ)
    (eIn : αΓ ≃ Γ k₀) (eOut : βΓ ≃ Γ k₁)
    (body : P → Prog P Γ σ) (main : P)
    (T : ℕ → ℕ) (D : ℕ) (S : ℕ → ℕ)
    (hrun : ∀ a : α,
      RunsWithin k₀ k₁ body (body main)
        (initStore k₀ s₀ ((ea a).map eIn))
        (T (ea a).length) D (S (ea a).length)
        (haltStore k₁ s₀ ((eb (f a)).map eOut))) :
    TM2ComputableInTimeSpace ea eb f where
  tm := @toFinTM2 K Γ σ P _ _ _ _ k₀ k₁ (Fintype.ofEquiv αΓ eIn) s₀ body main
  inputAlphabet := eIn.symm
  outputAlphabet := eOut.symm
  time n := T n + 2
  space n := S n + D + 1
  outputsFun a := by
    letI : Fintype (Γ k₀) := Fintype.ofEquiv αΓ eIn
    simpa [Equiv.symm_symm] using
      (hrun a).toTM2OutputsInTimeSpace (s₀ := s₀) (main := main)

end RunsWithin

end PrimeDirichletTM2.TM2
