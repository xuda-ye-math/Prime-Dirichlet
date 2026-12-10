import PrimeDirichletTM2.StackMachine.StackPrimitivesAndTwoStackTape

/-!
# Black-Box `Turing.FinTM2` Embedding inside `StackProg`

Given ANY external Mathlib `sub : FinTM2` (such as the sub-`n log n` integer multiplier from
`PrimeDirichletTM2.Model.MulInTime κ`), this module embeds `sub` inside a host `StackProg` over extended
stacks `K ⊕ sub.K` and control register `σ × Option sub.Λ × sub.σ` with:
1. **Exact simulation:** every `sub.step` compiles to a single `Action`, so `runSubProg sub`
   executes `sub` from `initList sub l` to `haltList sub l'` in at most `2 * T + 2` steps and call
   depth `0`, leaving all host stacks `Sum.inl k` and host register `σ` completely untouched.
2. **Automatic working-space bound (without requiring any space proof from `sub`):**
   each step of `sub` pushes at most `maxPushCount sub` symbols (a machine constant), so peak
   working space during `runSubProg sub` is at most
   `hostWorkSpace + l.length + T * maxPushCount sub`.
3. **Automatic scratch cleanup:** because Mathlib's `haltList sub l'` requires all stacks
   `k ≠ sub.k₁` to be `[]`, after extracting `l'` from `Sum.inr sub.k₁`, every embedded stack
   `Sum.inr k` is empty again.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### Machine-Constant Per-Step Stack Growth Bound -/

/-- Maximum number of `push` instructions executed along any branch of a `TM2.Stmt`. -/
def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

/-- Machine constant: maximum symbols pushed in a single step of `sub : FinTM2`. -/
def maxPushCount (sub : FinTM2) : ℕ :=
  letI := sub.ΛFin
  Finset.univ.sup (fun l : sub.Λ => stmtPushCount (sub.m l))

/-- Total symbol count across ALL stacks of `sub : FinTM2`. -/
def totalSubSpace (sub : FinTM2) (stk : ∀ k : sub.K, List (sub.Γ k)) : ℕ :=
  letI := sub.kFin
  ∑ k : sub.K, (stk k).length

lemma totalSubSpace_update_push (sub : FinTM2) (stk : ∀ k : sub.K, List (sub.Γ k))
    (k : sub.K) (x : sub.Γ k) :
    letI := sub.kDecidableEq
    totalSubSpace sub (Function.update stk k (x :: stk k)) = totalSubSpace sub stk + 1 := by
  let _ := sub.kDecidableEq
  let _ := sub.kFin
  unfold totalSubSpace
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have heq :
      ∑ j ∈ Finset.univ.erase k, (Function.update stk k (x :: stk k) j).length =
      ∑ j ∈ Finset.univ.erase k, (stk j).length := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self, List.length_cons, heq]
  omega

lemma totalSubSpace_update_tail (sub : FinTM2) (stk : ∀ k : sub.K, List (sub.Γ k)) (k : sub.K) :
    letI := sub.kDecidableEq
    totalSubSpace sub (Function.update stk k (stk k).tail) ≤ totalSubSpace sub stk := by
  let _ := sub.kDecidableEq
  let _ := sub.kFin
  unfold totalSubSpace
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have heq :
      ∑ j ∈ Finset.univ.erase k, (Function.update stk k (stk k).tail j).length =
      ∑ j ∈ Finset.univ.erase k, (stk j).length := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self, heq]
  have htl : (stk k).tail.length ≤ (stk k).length := by simp
  omega

lemma totalSubSpace_stepAux (sub : FinTM2) (q : TM2.Stmt sub.Γ sub.Λ sub.σ)
    (v : sub.σ) (stk : ∀ k : sub.K, List (sub.Γ k)) :
    letI := sub.kDecidableEq
    totalSubSpace sub (TM2.stepAux q v stk).stk ≤
      totalSubSpace sub stk + stmtPushCount q := by
  let _ := sub.kDecidableEq
  induction q generalizing v stk with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih v (Function.update stk k (f v :: stk k))
    have h2 := totalSubSpace_update_push sub stk k (f v)
    omega
  | peek k f q ih =>
    simpa [TM2.stepAux, stmtPushCount] using ih (f v (stk k).head?) stk
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (f v (stk k).head?) (Function.update stk k (stk k).tail)
    have h2 := totalSubSpace_update_tail sub stk k
    omega
  | load f q ih =>
    simpa [TM2.stepAux, stmtPushCount] using ih (f v) stk
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushCount]
    cases h : f v with
    | true =>
      have := ih₁ v stk
      have : stmtPushCount q₁ ≤ max (stmtPushCount q₁) (stmtPushCount q₂) := le_max_left _ _
      simp only [Bool.cond_true]; omega
    | false =>
      have := ih₂ v stk
      have : stmtPushCount q₂ ≤ max (stmtPushCount q₁) (stmtPushCount q₂) := le_max_right _ _
      simp only [Bool.cond_false]; omega
  | goto f =>
    simp [TM2.stepAux, stmtPushCount]
  | halt =>
    simp [TM2.stepAux, stmtPushCount]

lemma totalSubSpace_step (sub : FinTM2) {c c' : sub.Cfg} (hstep : sub.step c = some c') :
    totalSubSpace sub c'.stk ≤ totalSubSpace sub c.stk + maxPushCount sub := by
  let _ := sub.kDecidableEq
  let _ := sub.ΛFin
  rcases c with ⟨cl, cv, cstk⟩
  cases cl with
  | none =>
    simp [FinTM2.step, TM2.step] at hstep
  | some l =>
    have hc' : TM2.stepAux (sub.m l) cv cstk = c' := Option.some.inj hstep
    subst hc'
    have h1 := totalSubSpace_stepAux sub (sub.m l) cv cstk
    have h2 : stmtPushCount (sub.m l) ≤ maxPushCount sub :=
      Finset.le_sup (f := fun x : sub.Λ => stmtPushCount (sub.m x)) (Finset.mem_univ l)
    dsimp only; omega

lemma totalSubSpace_initList (sub : FinTM2) (l : List (sub.Γ sub.k₀)) :
    totalSubSpace sub (initList sub l).stk = l.length := by
  let _ := sub.kDecidableEq
  let _ := sub.kFin
  unfold totalSubSpace initList
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sub.k₀)]
  have hzero :
      ∑ j ∈ Finset.univ.erase sub.k₀,
        (@dite (List (sub.Γ j)) (j = sub.k₀) (sub.kDecidableEq j sub.k₀)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hne : j ≠ sub.k₀ := Finset.ne_of_mem_erase hj
    simp [hne]
  rw [hzero, add_zero]
  simp

/-! ### Embedding `sub : FinTM2` into Host `StackProg` over `K ⊕ sub.K` -/

section HostEmbed

variable {K : Type} {Γ : K → Type} {σ P : Type}

/-- Combine host stacks `h` and submachine stacks `u` into `Sum.elim Γ sub.Γ`. -/
def combineStk (sub : FinTM2) (h : ∀ k : K, List (Γ k))
    (u : ∀ k : sub.K, List (sub.Γ k)) : ∀ k : K ⊕ sub.K, List (Sum.elim Γ sub.Γ k)
  | .inl k => h k
  | .inr k => u k

lemma combineStk_update_inr [DecidableEq K] (sub : FinTM2)
    (h : ∀ k : K, List (Γ k)) (u : ∀ k : sub.K, List (sub.Γ k))
    (k : sub.K) (l : List (sub.Γ k)) :
    letI := sub.kDecidableEq
    Function.update (combineStk sub h u) (.inr k) l =
      combineStk sub h (Function.update u k l) := by
  let _ := sub.kDecidableEq
  funext j
  rcases j with j | j
  · rfl
  · by_cases hj : j = k
    · subst hj; simp [Function.update, combineStk]
    · have hj' : (Sum.inr j : K ⊕ sub.K) ≠ .inr k := fun e => hj (Sum.inr.inj e)
      simp [Function.update, combineStk, hj, hj']

/-- Working space of a combined store equals host working space plus total submachine stack size! -/
lemma storeWorkSpace_combine [DecidableEq K] [Fintype K] (sub : FinTM2)
    (k₀ k₁ : K) (v : σ × Option sub.Λ × sub.σ)
    (h : ∀ k : K, List (Γ k)) (u : ∀ k : sub.K, List (sub.Γ k)) :
    letI := sub.kDecidableEq
    letI := sub.kFin
    storeWorkSpace (K := K ⊕ sub.K) (Γ := Sum.elim Γ sub.Γ) (.inl k₀) (.inl k₁)
      ⟨v, combineStk sub h u⟩ =
      storeWorkSpace k₀ k₁ (⟨v.1, h⟩ : Store Γ σ) + totalSubSpace sub u := by
  let _ := sub.kDecidableEq
  let _ := sub.kFin
  unfold storeWorkSpace totalSubSpace
  dsimp only
  have hpart :
      (Finset.univ.filter (fun j : K ⊕ sub.K => j ≠ .inl k₀ ∧ j ≠ .inl k₁)) =
        ((Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset sub.K).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext j
    rcases j with k | k <;> simp
  have hdisj :
      Disjoint
        ((Finset.univ.filter (fun k : K => k ≠ k₀ ∧ k ≠ k₁)).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset sub.K).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx2 with ⟨b, _, hb⟩
    exact Sum.inl_ne_inr hb.symm
  rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Compile any `TM2.Stmt` of `sub` into a single `Action` of the host machine. -/
def stmtToAction (sub : FinTM2) :
    TM2.Stmt sub.Γ sub.Λ sub.σ → Action (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ)
  | .push k f q => .push (.inr k) (fun v => f v.2.2) (stmtToAction sub q)
  | .peek k f q => .peek (.inr k) (fun v o => (v.1, v.2.1, f v.2.2 o)) (stmtToAction sub q)
  | .pop k f q => .pop (.inr k) (fun v o => (v.1, v.2.1, f v.2.2 o)) (stmtToAction sub q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (stmtToAction sub q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (stmtToAction sub q₁) (stmtToAction sub q₂)
  | .goto f => .load (fun v => (v.1, some (f v.2.2), v.2.2)) .done
  | .halt => .load (fun v => (v.1, none, v.2.2)) .done

lemma stmtToAction_run [DecidableEq K] (sub : FinTM2)
    (q : TM2.Stmt sub.Γ sub.Λ sub.σ) (hv : σ) (hl : Option sub.Λ) (sv : sub.σ)
    (hstk : ∀ k : K, List (Γ k)) (ustk : ∀ k : sub.K, List (sub.Γ k)) :
    letI := sub.kDecidableEq
    (stmtToAction (Γ := Γ) (σ := σ) sub q).run ⟨(hv, hl, sv), combineStk sub hstk ustk⟩ =
      let c := TM2.stepAux q sv ustk
      ⟨(hv, c.l, c.var), combineStk sub hstk c.stk⟩ := by
  let _ := sub.kDecidableEq
  induction q generalizing hl sv ustk with
  | push k f q ih =>
    simpa [stmtToAction, Action.run, TM2.stepAux, combineStk, combineStk_update_inr] using
      ih hl sv (Function.update ustk k (f sv :: ustk k))
  | peek k f q ih =>
    simpa [stmtToAction, Action.run, TM2.stepAux, combineStk] using
      ih hl (f sv (ustk k).head?) ustk
  | pop k f q ih =>
    simpa [stmtToAction, Action.run, TM2.stepAux, combineStk, combineStk_update_inr] using
      ih hl (f sv (ustk k).head?) (Function.update ustk k (ustk k).tail)
  | load f q ih =>
    simpa [stmtToAction, Action.run, TM2.stepAux] using ih hl (f sv) ustk
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stmtToAction, Action.run, TM2.stepAux]
    cases hf : f sv <;> simp [ih₁, ih₂]
  | goto f =>
    simp [stmtToAction, Action.run, TM2.stepAux]
  | halt =>
    simp [stmtToAction, Action.run, TM2.stepAux]

/-- Dispatch action over a list of `sub.Λ` labels. -/
noncomputable def dispatchList (sub : FinTM2) :
    List sub.Λ → Action (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ)
  | [] => .done
  | l :: ls =>
      letI := Classical.decEq sub.Λ
      .branch (fun v => decide (v.2.1 = some l))
        (stmtToAction sub (sub.m l))
        (dispatchList sub ls)

lemma dispatchList_run [DecidableEq K] (sub : FinTM2) (ls : List sub.Λ)
    (hv : σ) (l : sub.Λ) (hl : l ∈ ls) (sv : sub.σ)
    (hstk : ∀ k : K, List (Γ k)) (ustk : ∀ k : sub.K, List (sub.Γ k)) :
    letI := sub.kDecidableEq
    (dispatchList (Γ := Γ) (σ := σ) sub ls).run ⟨(hv, some l, sv), combineStk sub hstk ustk⟩ =
      let c := TM2.stepAux (sub.m l) sv ustk
      ⟨(hv, c.l, c.var), combineStk sub hstk c.stk⟩ := by
  let _ := sub.kDecidableEq
  induction ls with
  | nil => cases hl
  | cons a as ih =>
    simp only [dispatchList, Action.run]
    let _ := Classical.decEq sub.Λ
    by_cases h : (some l : Option sub.Λ) = some a
    · have hla : l = a := Option.some.inj h
      subst hla
      simp only [decide_true]
      exact stmtToAction_run sub (sub.m l) hv (some l) sv hstk ustk
    · have hmem : l ∈ as := by
        rcases List.mem_cons.mp hl with rfl | hm
        · exact (h rfl).elim
        · exact hm
      simp only [decide_eq_false h]
      exact ih hmem

/-- Single-action simulator of one step of `sub : FinTM2`. -/
noncomputable def dispatchAction (sub : FinTM2) :
    Action (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ) :=
  letI := sub.ΛFin
  dispatchList sub Finset.univ.toList

lemma dispatchAction_run [DecidableEq K] (sub : FinTM2)
    (hv : σ) (c c' : sub.Cfg) (hstep : sub.step c = some c')
    (hstk : ∀ k : K, List (Γ k)) :
    letI := sub.kDecidableEq
    (dispatchAction (Γ := Γ) (σ := σ) sub).run ⟨(hv, c.l, c.var), combineStk sub hstk c.stk⟩ =
      ⟨(hv, c'.l, c'.var), combineStk sub hstk c'.stk⟩ := by
  let _ := sub.kDecidableEq
  let _ := sub.ΛFin
  rcases c with ⟨cl, cv, cstk⟩
  cases cl with
  | none => simp [FinTM2.step, TM2.step] at hstep
  | some l =>
    have hc' : TM2.stepAux (sub.m l) cv cstk = c' := Option.some.inj hstep
    subst hc'
    have hmem : l ∈ (Finset.univ : Finset sub.Λ).toList := by simp
    exact dispatchList_run sub Finset.univ.toList hv l hmem cv hstk cstk

/-- Embedded `StackProg` that initializes `sub`'s control state and runs `sub` to halting. -/
noncomputable def runSubProg (sub : FinTM2) :
    Prog P (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ) :=
  .seq
    (.act (.load (fun v => (v.1, some sub.main, sub.initialState)) .done))
    (.loop (fun v => v.2.1.isSome) (.act (dispatchAction sub)))

private lemma iter_bind_none (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

/-- **Main Black-Box Embedding Theorem (`runSubProg_spec`):**
Given any `sub : FinTM2` with `TM2OutputsInTime sub l (some l') T`, running `runSubProg sub`
from a store whose `Sum.inr` stacks hold `(initList sub l).stk` reaches `(haltList sub l').stk`
(leaving all host stacks `Sum.inl` and host register `hv` completely untouched, and all `Sum.inr k`
for `k ≠ sub.k₁` empty!) in at most `2 * T + 2` steps, call depth `0`, and peak working space
`hostWorkSpace + l.length + T * maxPushCount sub`! -/
theorem runSubProg_spec [DecidableEq K] [Fintype K]
    (sub : FinTM2) (k₀ k₁ : K)
    (body : P → Prog P (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ))
    (hv : σ) (hl₀ : Option sub.Λ) (sv₀ : sub.σ)
    (hstk : ∀ k : K, List (Γ k))
    {l : List (sub.Γ sub.k₀)} {l' : List (sub.Γ sub.k₁)} {T : ℕ}
    (hout : TM2OutputsInTime sub l (some l') T) :
    letI := sub.kDecidableEq
    letI := sub.kFin
    RunsWithin (.inl k₀) (.inl k₁) body (runSubProg sub)
      ⟨(hv, hl₀, sv₀), combineStk sub hstk (initList sub l).stk⟩
      (2 * T + 2) 0
      (storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ) + l.length + T * maxPushCount sub)
      ⟨(hv, none, sub.initialState), combineStk sub hstk (haltList sub l').stk⟩ := by
  let _ := sub.kDecidableEq
  let _ := sub.kFin
  set hostWS : ℕ := storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ)
  set S : ℕ := hostWS + l.length + T * maxPushCount sub
  set steps : ℕ := hout.steps
  have hsteps_le : steps ≤ T := hout.steps_le_m
  have heval : (flip bind sub.step)^[steps] (some (initList sub l)) = some (haltList sub l') := by
    simpa [Option.map] using hout.evals_in_steps
  -- Step 1: load `(some sub.main, sub.initialState)`
  let s₀ : Store (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ) :=
    ⟨(hv, hl₀, sv₀), combineStk sub hstk (initList sub l).stk⟩
  let s₁ : Store (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ) :=
    ⟨(hv, some sub.main, sub.initialState), combineStk sub hstk (initList sub l).stk⟩
  have hws_s0 : storeWorkSpace (.inl k₀) (.inl k₁) s₀ ≤ S := by
    rw [storeWorkSpace_combine, totalSubSpace_initList]; dsimp only [hostWS, S]; omega
  have hws_s1 : storeWorkSpace (.inl k₀) (.inl k₁) s₁ ≤ S := by
    rw [storeWorkSpace_combine, totalSubSpace_initList]; dsimp only [hostWS, S]; omega
  have h1 : RunsWithin (.inl k₀) (.inl k₁) body
      (.act (.load (fun v => (v.1, some sub.main, sub.initialState)) .done)) s₀ 1 0 S s₁ :=
    RunsWithin.act_le _ s₀ hws_s0 hws_s1
  -- Loop induction on remaining steps `k = steps - i`
  have hloop_ind : ∀ k, ∀ i ≤ steps, k = steps - i →
      ∀ c : sub.Cfg,
        (flip bind sub.step)^[i] (some (initList sub l)) = some c →
        totalSubSpace sub c.stk ≤ l.length + i * maxPushCount sub →
        RunsWithin (.inl k₀) (.inl k₁) body
          (.loop (fun v => v.2.1.isSome) (.act (dispatchAction sub)))
          ⟨(hv, c.l, c.var), combineStk sub hstk c.stk⟩
          (2 * k + 1) 0 S
          ⟨(hv, none, sub.initialState), combineStk sub hstk (haltList sub l').stk⟩ := by
    intro k
    induction k with
    | zero =>
      intro i hi hk c hc hsp
      have hieq : i = steps := by omega
      subst hieq
      rw [heval, Option.some.injEq] at hc
      subst hc
      have hws : storeWorkSpace (.inl k₀) (.inl k₁)
          (⟨(hv, none, sub.initialState), combineStk sub hstk (haltList sub l').stk⟩ :
            Store (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ)) ≤ S := by
        rw [storeWorkSpace_combine]
        have : steps * maxPushCount sub ≤ T * maxPushCount sub :=
          Nat.mul_le_mul_right _ hsteps_le
        dsimp only [hostWS, S] at *
        omega
      exact (RunsWithin.loop_false (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
        (f := fun v => v.2.1.isSome) (p := .act (dispatchAction sub))
        (s := ⟨(hv, none, sub.initialState), combineStk sub hstk (haltList sub l').stk⟩) rfl).mono
        le_rfl le_rfl hws
    | succ k ih =>
      intro i hi hk c hc hsp
      have hilt : i + 1 ≤ steps := by omega
      rcases c with ⟨cl, cv, cstk⟩
      cases cl with
      | none =>
        have hnone : (flip bind sub.step)^[steps] (some (initList sub l)) = none := by
          have hsplit : steps = (steps - (i + 1)) + (i + 1) := by omega
          rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply', hc]
          change (flip bind sub.step)^[steps - (i + 1)] (sub.step ⟨none, cv, cstk⟩) = none
          have hst : sub.step ⟨none, cv, cstk⟩ = none := rfl
          rw [hst, iter_bind_none]
        rw [hnone] at heval
        cases heval
      | some lbl =>
        set c' : sub.Cfg := TM2.stepAux (sub.m lbl) cv cstk
        have hst : sub.step ⟨some lbl, cv, cstk⟩ = some c' := rfl
        have hc' : (flip bind sub.step)^[i + 1] (some (initList sub l)) = some c' := by
          rw [Function.iterate_succ_apply', hc]; exact hst
        have hsp' : totalSubSpace sub c'.stk ≤ l.length + (i + 1) * maxPushCount sub := by
          have hinc := totalSubSpace_step sub hst
          have : (i + 1) * maxPushCount sub = i * maxPushCount sub + maxPushCount sub := by ring
          dsimp only at hsp hinc
          omega
        have hws_c : storeWorkSpace (.inl k₀) (.inl k₁)
            (⟨(hv, some lbl, cv), combineStk sub hstk cstk⟩ :
              Store (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ)) ≤ S := by
          rw [storeWorkSpace_combine]
          have : i * maxPushCount sub ≤ T * maxPushCount sub :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [hostWS, S] at hsp ⊢
          omega
        have hws_c' : storeWorkSpace (.inl k₀) (.inl k₁)
            (⟨(hv, c'.l, c'.var), combineStk sub hstk c'.stk⟩ :
              Store (Sum.elim Γ sub.Γ) (σ × Option sub.Λ × sub.σ)) ≤ S := by
          rw [storeWorkSpace_combine]
          have : (i + 1) * maxPushCount sub ≤ T * maxPushCount sub :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [hostWS, S] at hsp' ⊢
          omega
        have hrun_step : RunsWithin (.inl k₀) (.inl k₁) body (.act (dispatchAction sub))
            ⟨(hv, some lbl, cv), combineStk sub hstk cstk⟩ 1 0 S
            ⟨(hv, c'.l, c'.var), combineStk sub hstk c'.stk⟩ := by
          have heq := dispatchAction_run (Γ := Γ) (σ := σ) sub hv ⟨some lbl, cv, cstk⟩ c' hst hstk
          simpa [heq] using RunsWithin.act_le (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
            (dispatchAction sub) ⟨(hv, some lbl, cv), combineStk sub hstk cstk⟩ hws_c
            (by rw [heq]; exact hws_c')
        have hrun_rest := ih (i + 1) hilt (by omega) c' hc' hsp'
        have hf : (hv, (some lbl : Option sub.Λ), cv).2.1.isSome = true := rfl
        exact (RunsWithin.loop_true hf hrun_step hrun_rest).mono (by omega) (by simp) (by simp)
  have hloop := hloop_ind steps 0 (Nat.zero_le _) (by omega) (initList sub l) rfl
    (by simp [totalSubSpace_initList])
  exact (h1.seq hloop).mono (by omega) (by simp) (by simp)

end HostEmbed

end PrimeDirichletTM2.TM2
