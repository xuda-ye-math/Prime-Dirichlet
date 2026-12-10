import PrimeDirichletTM2.StackMachine.SubroutineCall

/-!
# Stack Primitives and the Two-Stack Bidirectional Tape

Provides:
1. Exact `storeWorkSpace` accounting lemmas for `push`, `pop`, and stack-to-stack transfers.
2. Pure functional two-stack bidirectional tape (`Tape α`) with `read`, `write`, `moveLeft`,
   `moveRight`, `rewind`, and exact cell-count invariants.
3. Polymorphic `StackProg` combinators (`clearStackProg`, `transferMapStackProg`, `rewindTapeProg`)
   verified with exact `RunsWithin` time, depth, and
   peak working-space bounds.
-/

open PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### Exact `storeWorkSpace` Accounting Lemmas -/

section WorkSpaceLemmas

variable {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K}

lemma storeWorkSpace_withVar (s : Store Γ σ) (v : σ) :
    storeWorkSpace k₀ k₁ ⟨v, s.stk⟩ = storeWorkSpace k₀ k₁ s := rfl

lemma storeWorkSpace_update_k0 (s : Store Γ σ) (v : σ) (l : List (Γ k₀)) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k₀ l⟩ = storeWorkSpace k₀ k₁ s := by
  unfold storeWorkSpace
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hne : k ≠ k₀ := (Finset.mem_filter.mp hk).2.1
  dsimp only
  rw [Function.update_of_ne hne]

lemma storeWorkSpace_update_k1 (s : Store Γ σ) (v : σ) (l : List (Γ k₁)) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k₁ l⟩ = storeWorkSpace k₀ k₁ s := by
  unfold storeWorkSpace
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hne : k ≠ k₁ := (Finset.mem_filter.mp hk).2.2
  dsimp only
  rw [Function.update_of_ne hne]

lemma storeWorkSpace_update_work (s : Store Γ σ) (v : σ) {k : K}
    (hk₀ : k ≠ k₀) (hk₁ : k ≠ k₁) (l : List (Γ k)) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k l⟩ + (s.stk k).length =
      storeWorkSpace k₀ k₁ s + l.length := by
  unfold storeWorkSpace
  have hmem : k ∈ Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁) := by
    simp [hk₀, hk₁]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have heq :
      ∑ x ∈ (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁)).erase k,
        (Function.update s.stk k l x).length =
      ∑ x ∈ (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁)).erase k, (s.stk x).length := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self, heq]
  omega

lemma storeWorkSpace_update_le_add (s : Store Γ σ) (v : σ) (k : K) (l : List (Γ k)) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k l⟩ ≤ storeWorkSpace k₀ k₁ s + l.length := by
  by_cases hk₀ : k = k₀
  · subst hk₀; rw [storeWorkSpace_update_k0]; omega
  · by_cases hk₁ : k = k₁
    · subst hk₁; rw [storeWorkSpace_update_k1]; omega
    · have h := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hk₀ hk₁ l
      omega

lemma storeWorkSpace_update_of_le (s : Store Γ σ) (v : σ) (k : K) (l : List (Γ k))
    (hle : l.length ≤ (s.stk k).length) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k l⟩ ≤ storeWorkSpace k₀ k₁ s := by
  by_cases hk₀ : k = k₀
  · subst hk₀; rw [storeWorkSpace_update_k0]
  · by_cases hk₁ : k = k₁
    · subst hk₁; rw [storeWorkSpace_update_k1]
    · have h := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hk₀ hk₁ l
      omega

lemma storeWorkSpace_pop_le (s : Store Γ σ) (v : σ) (k : K) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k (s.stk k).tail⟩ ≤ storeWorkSpace k₀ k₁ s :=
  storeWorkSpace_update_of_le s v k (s.stk k).tail (by simp)

lemma storeWorkSpace_push_le (s : Store Γ σ) (v : σ) (k : K) (x : Γ k) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk k (x :: s.stk k)⟩ ≤
      storeWorkSpace k₀ k₁ s + 1 := by
  by_cases hk₀ : k = k₀
  · subst hk₀; rw [storeWorkSpace_update_k0]; omega
  · by_cases hk₁ : k = k₁
    · subst hk₁; rw [storeWorkSpace_update_k1]; omega
    · have h := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hk₀ hk₁ (x :: s.stk k)
      simp only [List.length_cons] at h
      omega

/-- Moving one symbol from working stack `src` to another stack `dst` does not increase working
space (and preserves it exactly when `dst` is also a working stack). -/
lemma storeWorkSpace_move_one_le (s : Store Γ σ) (v : σ) {src dst : K}
    (hne : src ≠ dst) (hsrc₀ : src ≠ k₀) (hsrc₁ : src ≠ k₁)
    (x : Γ src) (xs : List (Γ src)) (hsrc : s.stk src = x :: xs) (y : Γ dst) :
    storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src xs) dst (y :: s.stk dst)⟩ ≤
      storeWorkSpace k₀ k₁ s := by
  have h1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc₀ hsrc₁ xs
  rw [hsrc, List.length_cons] at h1
  let s₁ : Store Γ σ := ⟨v, Function.update s.stk src xs⟩
  have hdst : s₁.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) xs s.stk
  have h2 := storeWorkSpace_push_le (k₀ := k₀) (k₁ := k₁) s₁ v dst y
  rw [hdst] at h2
  dsimp [s₁] at h1 h2
  omega

/-- Moving one symbol from ANY stack `src` to ANY stack `dst` increases working space by at most
`1`, and by `0` whenever `src` is a working stack or `dst ∈ {k₀, k₁}`. -/
lemma storeWorkSpace_move_one_add_le (s : Store Γ σ) (v : σ) {src dst : K}
    (hne : src ≠ dst) (xs : List (Γ src)) (y : Γ dst)
    (hle : xs.length ≤ (s.stk src).length) :
    storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src xs) dst (y :: s.stk dst)⟩ ≤
      storeWorkSpace k₀ k₁ s + if dst = k₀ ∨ dst = k₁ then 0 else 1 := by
  have h1 := storeWorkSpace_update_of_le (k₀ := k₀) (k₁ := k₁) s v src xs hle
  let s₁ : Store Γ σ := ⟨v, Function.update s.stk src xs⟩
  have hdst : s₁.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) xs s.stk
  by_cases hd : dst = k₀ ∨ dst = k₁
  · simp only [hd, ↓reduceIte]
    rcases hd with rfl | rfl
    · have h2 := storeWorkSpace_update_k0 (k₀ := dst) (k₁ := k₁) s₁ v (y :: s.stk dst)
      dsimp [s₁] at h1 h2; omega
    · have h2 := storeWorkSpace_update_k1 (k₀ := k₀) (k₁ := dst) s₁ v (y :: s.stk dst)
      dsimp [s₁] at h1 h2; omega
  · simp only [hd, ↓reduceIte]
    have h2 := storeWorkSpace_push_le (k₀ := k₀) (k₁ := k₁) s₁ v dst y
    rw [hdst] at h2
    dsimp [s₁] at h1 h2; omega

end WorkSpaceLemmas

/-! ### Pure Two-Stack Bidirectional Tape Model -/

/-- A bidirectional sequential tape represented by a reversed left stack and a right stack.
The head sits at `right.head?` (blank when `right = []`). -/
structure Tape (α : Type) where
  left : List α
  right : List α
  deriving DecidableEq

namespace Tape

variable {α : Type}

/-- Logical cell sequence from left to right. -/
def toList (t : Tape α) : List α := t.left.reverse ++ t.right

/-- Total number of stored symbols across both stacks. -/
def size (t : Tape α) : ℕ := t.left.length + t.right.length

lemma size_eq_toList_length (t : Tape α) : t.size = t.toList.length := by
  simp [size, toList]

/-- Move head one cell to the right (no-op if at right end). -/
def moveRight (t : Tape α) : Tape α :=
  match t.right with
  | [] => t
  | x :: xs => ⟨x :: t.left, xs⟩

/-- Move head one cell to the left (no-op if at left end). -/
def moveLeft (t : Tape α) : Tape α :=
  match t.left with
  | [] => t
  | x :: xs => ⟨xs, x :: t.right⟩

/-- Rewind head all the way to the left end. -/
def rewind (t : Tape α) : Tape α := ⟨[], t.left.reverse ++ t.right⟩

/-- Fast-forward head all the way to the right end. -/
def fastForward (t : Tape α) : Tape α := ⟨t.right.reverse ++ t.left, []⟩

lemma toList_moveRight (t : Tape α) : t.moveRight.toList = t.toList := by
  cases hr : t.right with
  | nil => simp [moveRight, hr]
  | cons x xs => simp [moveRight, hr, toList, List.append_assoc]

lemma toList_moveLeft (t : Tape α) : t.moveLeft.toList = t.toList := by
  cases hl : t.left with
  | nil => simp [moveLeft, hl]
  | cons x xs => simp [moveLeft, hl, toList, List.append_assoc]

lemma toList_rewind (t : Tape α) : t.rewind.toList = t.toList := by
  simp [rewind, toList]

lemma size_moveRight (t : Tape α) : t.moveRight.size = t.size := by
  rw [size_eq_toList_length, toList_moveRight, size_eq_toList_length]

lemma size_moveLeft (t : Tape α) : t.moveLeft.size = t.size := by
  rw [size_eq_toList_length, toList_moveLeft, size_eq_toList_length]

lemma size_rewind (t : Tape α) : t.rewind.size = t.size := by
  rw [size_eq_toList_length, toList_rewind, size_eq_toList_length]

/-- Read the symbol at the head (or `none` at the right end). -/
def read (t : Tape α) : Option α := t.right.head?

/-- Overwrite the symbol at the head (or push if at right end). -/
def write (t : Tape α) (a : α) : Tape α :=
  match t.right with
  | [] => ⟨t.left, [a]⟩
  | _ :: xs => ⟨t.left, a :: xs⟩

lemma size_write_le (t : Tape α) (a : α) : (t.write a).size ≤ t.size + 1 := by
  cases hr : t.right <;> simp [write, hr, size]

end Tape

/-! ### Verified `StackProg` Stack & Tape Combinators -/

section StackCombinators

variable {K : Type} {Γ : K → Type} {σ P : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K} {body : P → Prog P Γ σ}

/-- Register slot lens for storing a single `Option α` symbol inside `σ`. -/
structure Slot (σ α : Type) where
  get : σ → Option α
  set : σ → Option α → σ
  get_set : ∀ v x, get (set v x) = x
  set_set : ∀ v x y, set (set v x) y = set v y

/-- Pop all elements from stack `k`, leaving `k = []` and `slot = none`.
Runs in `2 * (s.stk k).length + 2` steps, depth `0`, and peak workspace `≤ storeWorkSpace s`. -/
def clearStackProg (k : K) (sl : Slot σ (Γ k)) : Prog P Γ σ :=
  .seq
    (.act (.pop k sl.set .done))
    (.loop (fun v => (sl.get v).isSome)
      (.act (.pop k sl.set .done)))

theorem clearStackProg_spec (k : K) (sl : Slot σ (Γ k)) (s : Store Γ σ) :
    RunsWithin k₀ k₁ body (clearStackProg k sl) s
      (2 * (s.stk k).length + 2) 0 (storeWorkSpace k₀ k₁ s)
      ⟨sl.set s.var none, Function.update s.stk k []⟩ := by
  let s₁ : Store Γ σ := (Action.pop k sl.set .done).run s
  have h1 : RunsWithin k₀ k₁ body (.act (.pop k sl.set .done)) s 1 0
      (storeWorkSpace k₀ k₁ s) s₁ :=
    RunsWithin.act_le _ s le_rfl (storeWorkSpace_pop_le s _ k)
  -- Loop invariant: `t` has the same stacks except `k`, `sl.get t.var` is the popped head,
  -- and `t.var` is `sl.set s.var (sl.get t.var)`.
  let I : Store Γ σ → Prop := fun t =>
    (∀ j, j ≠ k → t.stk j = s.stk j) ∧
    storeWorkSpace k₀ k₁ t ≤ storeWorkSpace k₀ k₁ s ∧
    (∃ opt : Option (Γ k), t.var = sl.set s.var opt ∧ (opt = none → t.stk k = []))
  let Φ : Store Γ σ → ℕ := fun t =>
    (t.stk k).length + if (sl.get t.var).isSome then 1 else 0
  have hloop := RunsWithin.loop_uniform (k₀ := k₀) (k₁ := k₁) (body := body)
    (f := fun v => (sl.get v).isSome) (p := .act (.pop k sl.set .done))
    I Φ 1 0 (storeWorkSpace k₀ k₁ s)
    (fun t ht hf => by
      rcases ht with ⟨hstk, hsp, opt, hv, hnone⟩
      let t' : Store Γ σ := (Action.pop k sl.set .done).run t
      have ht'_stk : t'.stk = Function.update t.stk k (t.stk k).tail := rfl
      have ht'_var : t'.var = sl.set s.var (t.stk k).head? := by
        change sl.set t.var (t.stk k).head? = _
        rw [hv, sl.set_set]
      have hsp' : storeWorkSpace k₀ k₁ t' ≤ storeWorkSpace k₀ k₁ s :=
        le_trans (storeWorkSpace_pop_le t _ k) hsp
      have hΦlt : Φ t' < Φ t := by
        dsimp [Φ]
        rw [hf, ht'_var, sl.get_set, ht'_stk, Function.update_self]
        cases htk : t.stk k with
        | nil => simp
        | cons x xs => simp
      refine ⟨t', ⟨?_, hsp', (t.stk k).head?, ht'_var, ?_⟩, hΦlt,
        RunsWithin.act_le _ t hsp hsp'⟩
      · intro j hj
        rw [ht'_stk, Function.update_of_ne hj, hstk j hj]
      · intro hhead
        cases htk : t.stk k with
        | nil => simp [ht'_stk, htk]
        | cons x xs => simp [htk] at hhead)
    (fun t ht _ => ht.2.1)
  have hs₁_I : I s₁ := by
    refine ⟨fun j hj => Function.update_of_ne hj _ _, storeWorkSpace_pop_le s _ k,
      (s.stk k).head?, rfl, ?_⟩
    intro hhead
    cases hsk : s.stk k with
    | nil => simp [s₁, Action.run, hsk]
    | cons x xs => simp [hsk] at hhead
  rcases hloop s₁ hs₁_I with ⟨u, hu, huf, hrun⟩
  rcases hu with ⟨hstk_u, _, opt, hvar_u, hnone_u⟩
  have hopt_none : opt = none := by
    rw [hvar_u, sl.get_set] at huf
    cases opt <;> simp at huf ⊢
  subst hopt_none
  have hu_eq : u = ⟨sl.set s.var none, Function.update s.stk k []⟩ := by
    cases u with
    | mk uv ustk =>
      simp only [Store.mk.injEq]
      refine ⟨hvar_u, ?_⟩
      funext j
      by_cases hj : j = k
      · subst hj; simpa using hnone_u rfl
      · rw [Function.update_of_ne hj]; exact hstk_u j hj
  rw [hu_eq] at hrun
  have hΦs₁ : Φ s₁ = (s.stk k).length := by
    dsimp [Φ, s₁, Action.run]
    rw [sl.get_set, Function.update_self]
    cases hsk : s.stk k with
    | nil => simp
    | cons x xs => simp
  have hseq := h1.seq hrun
  rw [hΦs₁] at hseq
  exact hseq.mono (by omega) (by simp) (by simp)

/-- Transfer (reverse-append with symbol map `f`) all elements from `src` onto `dst` (`src ≠ dst`),
leaving `src = []`, `dst' = ((s.stk src).map f).reverse ++ s.stk dst`, and `slot = none`.
Runs in `2 * (s.stk src).length + 2` steps and depth `0`.
If `src` is a working stack (`src ≠ k₀ ∧ src ≠ k₁`) or `dst ∈ {k₀, k₁}`, peak workspace does NOT
increase at all (`≤ storeWorkSpace s`)! Otherwise peak workspace increases by at most
`(s.stk src).length`. -/
def transferMapStackProg (src dst : K) [Inhabited (Γ dst)]
    (f : Γ src → Γ dst) (sl : Slot σ (Γ src)) : Prog P Γ σ :=
  .seq
    (.act (.pop src sl.set .done))
    (.loop (fun v => (sl.get v).isSome)
      (.act (.push dst (fun v => match sl.get v with | some a => f a | none => default)
        (.pop src sl.set .done))))

theorem transferMapStackProg_spec
    (src dst : K) [Inhabited (Γ dst)] (hne : src ≠ dst) (f : Γ src → Γ dst)
    (sl : Slot σ (Γ src)) (s : Store Γ σ) :
    RunsWithin k₀ k₁ body (transferMapStackProg src dst f sl) s
      (2 * (s.stk src).length + 2) 0
      (storeWorkSpace k₀ k₁ s +
        if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else (s.stk src).length)
      ⟨sl.set s.var none,
        Function.update (Function.update s.stk src []) dst
          (((s.stk src).map f).reverse ++ s.stk dst)⟩ := by
  set extra : ℕ :=
    if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else (s.stk src).length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bound : ∀ (v : σ) (rem : List (Γ src)) (moved : List (Γ dst))
      (hinv : rem.length + moved.length ≤ (s.stk src).length),
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src rem) dst (moved ++ s.stk dst)⟩ ≤ S := by
    intro v rem moved hinv
    let s1 : Store Γ σ := ⟨v, Function.update s.stk src rem⟩
    have hs1_dst : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) rem s.stk
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hws2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      have hws1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
        storeWorkSpace_update_of_le s v src rem (by omega)
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ ≤ S
      rw [hws2]; omega
    · push Not at hdst_io
      have hws2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2
        (moved ++ s.stk dst)
      rw [hs1_dst, List.length_append] at hws2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hws1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 rem
        dsimp [s1] at hws1 hws2
        have : storeWorkSpace k₀ k₁
            ⟨v, Function.update (Function.update s.stk src rem) dst (moved ++ s.stk dst)⟩ ≤
            storeWorkSpace k₀ k₁ s := by omega
        omega
      · have hws1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
          storeWorkSpace_update_of_le s v src rem (by omega)
        have hextra : extra = (s.stk src).length := by
          dsimp [extra]
          have hcond : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁) := by
            intro hc; rcases hc with h | h | h
            · exact hsrc_w h
            · exact hdst_io.1 h
            · exact hdst_io.2 h
          simp [hcond]
        dsimp [s1] at hws1 hws2
        omega
  let act0 : Action Γ σ := .pop src sl.set .done
  let s₁ : Store Γ σ := act0.run s
  have h1 : RunsWithin k₀ k₁ body (.act act0) s 1 0 S s₁ :=
    RunsWithin.act_le act0 s (by omega) (le_trans (storeWorkSpace_pop_le s _ src) (by omega))
  let stepAct : Action Γ σ :=
    .push dst (fun v => match sl.get v with | some a => f a | none => default)
      (.pop src sl.set .done)
  let I : Store Γ σ → Prop := fun t =>
    ∃ (rem : List (Γ src)) (moved : List (Γ dst)) (held : Option (Γ src)),
      t.var = sl.set s.var held ∧
      t.stk = Function.update (Function.update s.stk src rem) dst (moved ++ s.stk dst) ∧
      (match held with
        | none => rem = [] ∧ moved = ((s.stk src).map f).reverse
        | some a => (rem.map f).reverse ++ (f a :: moved) = ((s.stk src).map f).reverse)
  let Φ : Store Γ σ → ℕ := fun t =>
    (t.stk src).length + if (sl.get t.var).isSome then 1 else 0
  have hI_ws : ∀ t, I t → storeWorkSpace k₀ k₁ t ≤ S := by
    intro t ht
    rcases ht with ⟨rem, moved, held, _, hstk, hrel⟩
    have hlen : rem.length + moved.length ≤ (s.stk src).length := by
      cases held with
      | none =>
        rcases hrel with ⟨rfl, rfl⟩; simp
      | some a =>
        have h := congrArg List.length hrel
        simp at h; omega
    have := hws_bound t.var rem moved hlen
    rw [← hstk] at this
    exact this
  have hloop := RunsWithin.loop_uniform (k₀ := k₀) (k₁ := k₁) (body := body)
    (f := fun v => (sl.get v).isSome) (p := .act stepAct)
    I Φ 1 0 S
    (fun t ht hf => by
      rcases ht with ⟨rem, moved, held, hvar, hstk, hrel⟩
      cases held with
      | none =>
        rw [hvar, sl.get_set] at hf; simp at hf
      | some a =>
        let t' : Store Γ σ := stepAct.run t
        have hget : sl.get t.var = some a := by rw [hvar, sl.get_set]
        have ht_src : t.stk src = rem := by
          rw [hstk, Function.update_of_ne hne, Function.update_self]
        have ht_dst : t.stk dst = moved ++ s.stk dst := by
          rw [hstk, Function.update_self]
        have ht'_var : t'.var = sl.set s.var rem.head? := by
          change sl.set t.var
            ((Function.update t.stk dst ((match sl.get t.var with | some a => f a | none => default) :: t.stk dst) src).head?) = _
          rw [Function.update_of_ne hne, ht_src, hvar, sl.set_set]
        have ht'_stk : t'.stk =
            Function.update (Function.update s.stk src rem.tail) dst ((f a :: moved) ++ s.stk dst) := by
          change Function.update
            (Function.update t.stk dst ((match sl.get t.var with | some a => f a | none => default) :: t.stk dst))
            src
            ((Function.update t.stk dst ((match sl.get t.var with | some a => f a | none => default) :: t.stk dst)) src).tail = _
          rw [hget, Function.update_of_ne hne, ht_src, ht_dst]
          funext j
          by_cases hj_src : j = src
          · subst hj_src
            rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
          · by_cases hj_dst : j = dst
            · subst hj_dst
              rw [Function.update_of_ne (Ne.symm hne), Function.update_self, Function.update_self]
              rfl
            · rw [Function.update_of_ne hj_src, Function.update_of_ne hj_dst,
                Function.update_of_ne hj_dst, Function.update_of_ne hj_src, hstk,
                Function.update_of_ne hj_dst, Function.update_of_ne hj_src]
        have hI' : I t' := by
          refine ⟨rem.tail, f a :: moved, rem.head?, ht'_var, ht'_stk, ?_⟩
          cases rem with
          | nil =>
            simp only [List.head?_nil, List.tail_nil]
            simp only [List.map_nil, List.reverse_nil, List.nil_append] at hrel
            simpa using hrel
          | cons b bs =>
            simp only [List.head?_cons, List.tail_cons]
            simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hrel
        have hΦlt : Φ t' < Φ t := by
          dsimp [Φ]
          rw [ht_src, hf, ht'_var, sl.get_set, ht'_stk, Function.update_of_ne hne, Function.update_self]
          cases rem <;> simp
        refine ⟨t', hI', hΦlt, RunsWithin.act_le stepAct t
          (hI_ws t ⟨rem, moved, some a, hvar, hstk, hrel⟩) (hI_ws t' hI')⟩)
    (fun t ht _ => hI_ws t ht)
  have hs₁_I : I s₁ := by
    refine ⟨(s.stk src).tail, [], (s.stk src).head?, ?_, ?_, ?_⟩
    · simp [s₁, act0, Action.run]
    · change Function.update s.stk src (s.stk src).tail = _
      funext j
      by_cases hj : j = dst
      · subst hj
        rw [Function.update_self, List.nil_append, Function.update_of_ne (Ne.symm hne)]
      · rw [Function.update_of_ne hj]
    · cases hsk : s.stk src with
      | nil => simp
      | cons a as => simp [List.reverse_cons]
  rcases hloop s₁ hs₁_I with ⟨u, hu, huf, hrun⟩
  rcases hu with ⟨rem, moved, held, hvar_u, hstk_u, hrel_u⟩
  have hheld_none : held = none := by
    rw [hvar_u, sl.get_set] at huf
    cases held <;> simp at huf ⊢
  subst hheld_none
  rcases hrel_u with ⟨rfl, rfl⟩
  have hu_eq : u = ⟨sl.set s.var none,
      Function.update (Function.update s.stk src []) dst (((s.stk src).map f).reverse ++ s.stk dst)⟩ := by
    cases u with
    | mk uv ustk => exact (Store.mk.injEq ..).mpr ⟨hvar_u, hstk_u⟩
  rw [hu_eq] at hrun
  have hΦs₁ : Φ s₁ = (s.stk src).length := by
    dsimp [Φ, s₁, act0, Action.run]
    rw [sl.get_set, Function.update_self]
    cases hsk : s.stk src with
    | nil => simp
    | cons a as => simp
  have hseq := h1.seq hrun
  rw [hΦs₁] at hseq
  exact hseq.mono (by omega) (by simp) (by simp)

/-- Rewinding a two-stack working tape `(kL, kR)` moves all elements from `kL` back to `kR`
in `2 * (s.stk kL).length + 2` steps with ZERO extra working space! -/
def rewindTapeProg (kL kR : K) [Inhabited (Γ kR)] (hLR : Γ kL = Γ kR)
    (sl : Slot σ (Γ kL)) : Prog P Γ σ :=
  transferMapStackProg kL kR (cast hLR) sl

theorem rewindTapeProg_spec
    (kL kR : K) [Inhabited (Γ kR)] (hne : kL ≠ kR) (hL₀ : kL ≠ k₀) (hL₁ : kL ≠ k₁)
    (hLR : Γ kL = Γ kR) (sl : Slot σ (Γ kL)) (s : Store Γ σ) :
    RunsWithin k₀ k₁ body (rewindTapeProg kL kR hLR sl) s
      (2 * (s.stk kL).length + 2) 0 (storeWorkSpace k₀ k₁ s)
      ⟨sl.set s.var none,
        Function.update (Function.update s.stk kL []) kR
          (((s.stk kL).map (cast hLR)).reverse ++ s.stk kR)⟩ := by
  have h := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kL kR hne (cast hLR) sl s
  have hcond : (kL ≠ k₀ ∧ kL ≠ k₁) ∨ kR = k₀ ∨ kR = k₁ := .inl ⟨hL₀, hL₁⟩
  simpa [rewindTapeProg, hcond] using h

end StackCombinators

end PrimeDirichletTM2.TM2

