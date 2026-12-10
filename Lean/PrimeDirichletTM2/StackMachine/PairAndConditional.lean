import PrimeDirichletTM2.StackMachine.LoopAndStreamOutput

/-!
# Pair, Projection, Constant, Conditional & Fast-Mul-Bit Combinators

Completes the closed `TM2Spec` combinator algebra:
- Low-level verified linear-pass stack primitives: `dupMapStackProg`, `doublePrependProg`.
- `TM2Spec.const`: constant function `a ↦ c`.
- `TM2Spec.fst`, `TM2Spec.snd`: linear-time projections out of `pairBitEnc`.
- `TM2Spec.pair`: pairing `a ↦ (f a, g a)` into `pairBitEnc` with tight space reuse (runs `M₂`
  directly into `kOut`, then `M₁`, then `doublePrependProg` directly onto `kOut`).
- `TM2Spec.cond`: conditional `a ↦ if p a then f a else g a` with `max`-based space reuse.
- `TM2Spec.pairBitToProd` & `TM2Spec.fastMulBit`: wraps any black-box `MulInTime κ` machine as a
  clean `TM2Spec (pairBitEnc encodingNatBool.encode encodingNatBool.encode) encodingNatBool.encode`!
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### Verified Linear-Pass Stack Primitives: Duplicate, Double-Prepend -/

section ExtraStackPrimitives

variable {K : Type} {Γ : K → Type} {σ P : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K} {body : P → Prog P Γ σ}

/-- Duplicate all elements from `src` onto BOTH `dst1` and `dst2` (reversing onto each), leaving
`src = []`. Runs in `2 * (s.stk src).length + 2` steps and depth `0`. -/
def dupMapStackProg (src dst1 dst2 : K) [Inhabited (Γ dst1)] [Inhabited (Γ dst2)]
    (f1 : Γ src → Γ dst1) (f2 : Γ src → Γ dst2) (sl : Slot σ (Γ src)) : Prog P Γ σ :=
  .seq
    (.act (.pop src sl.set .done))
    (.loop (fun v => (sl.get v).isSome)
      (.act (.push dst1 (fun v => match sl.get v with | some a => f1 a | none => default)
        (.push dst2 (fun v => match sl.get v with | some a => f2 a | none => default)
          (.pop src sl.set .done)))))

omit [DecidableEq K] [Fintype K] in
lemma dupMapStackProg_noPush (src dst1 dst2 k : K) [Inhabited (Γ dst1)] [Inhabited (Γ dst2)]
    (h1 : dst1 ≠ k) (h2 : dst2 ≠ k) (f1 : Γ src → Γ dst1) (f2 : Γ src → Γ dst2)
    (sl : Slot σ (Γ src)) :
    (dupMapStackProg (P := P) src dst1 dst2 f1 f2 sl).noPush k :=
  ⟨trivial, ⟨h1, ⟨h2, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma dupMapStackProg_noPop (src dst1 dst2 k : K) [Inhabited (Γ dst1)] [Inhabited (Γ dst2)]
    (h : src ≠ k) (f1 : Γ src → Γ dst1) (f2 : Γ src → Γ dst2) (sl : Slot σ (Γ src)) :
    (dupMapStackProg (P := P) src dst1 dst2 f1 f2 sl).noPop k :=
  ⟨⟨h, trivial⟩, ⟨h, trivial⟩⟩

theorem dupMapStackProg_spec (src dst1 dst2 : K) [Inhabited (Γ dst1)] [Inhabited (Γ dst2)]
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (f1 : Γ src → Γ dst1) (f2 : Γ src → Γ dst2) (sl : Slot σ (Γ src)) (s : Store Γ σ) :
    RunsWithin k₀ k₁ body (dupMapStackProg src dst1 dst2 f1 f2 sl) s
      (2 * (s.stk src).length + 2) 0
      (storeWorkSpace k₀ k₁ s + 2 * (s.stk src).length)
      ⟨sl.set s.var none,
        Function.update
          (Function.update (Function.update s.stk src []) dst1 (((s.stk src).map f1).reverse ++ s.stk dst1))
          dst2 (((s.stk src).map f2).reverse ++ s.stk dst2)⟩ := by
  set S : ℕ := storeWorkSpace k₀ k₁ s + 2 * (s.stk src).length
  have hws_bd : ∀ (v : σ) (rem : List (Γ src)) (m1 : List (Γ dst1)) (m2 : List (Γ dst2)),
      rem.length ≤ (s.stk src).length → m1.length ≤ (s.stk src).length → m2.length ≤ (s.stk src).length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update
          (Function.update (Function.update s.stk src rem) dst1 (m1 ++ s.stk dst1))
          dst2 (m2 ++ s.stk dst2)⟩ ≤ S := by
    intro v rem m1 m2 hrem hm1 hm2
    let s1 : Store Γ σ := ⟨v, Function.update s.stk src rem⟩
    have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
      storeWorkSpace_update_of_le s v src rem hrem
    let s2 : Store Γ σ := ⟨v, Function.update s1.stk dst1 (m1 ++ s.stk dst1)⟩
    have hw2 : storeWorkSpace k₀ k₁ s2 ≤ storeWorkSpace k₀ k₁ s1 + m1.length := by
      by_cases hd1 : dst1 = k₀
      · subst hd1; rw [storeWorkSpace_update_k0]; omega
      · by_cases hd1' : dst1 = k₁
        · subst hd1'; rw [storeWorkSpace_update_k1]; omega
        · have h := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hd1 hd1' (m1 ++ s.stk dst1)
          have hs1d1 : s1.stk dst1 = s.stk dst1 := Function.update_of_ne (Ne.symm h1) rem s.stk
          rw [hs1d1, List.length_append] at h
          dsimp only [s2]; omega
    have hw3 : storeWorkSpace k₀ k₁ ⟨v, Function.update s2.stk dst2 (m2 ++ s.stk dst2)⟩ ≤
        storeWorkSpace k₀ k₁ s2 + m2.length := by
      by_cases hd2 : dst2 = k₀
      · subst hd2; rw [storeWorkSpace_update_k0]; omega
      · by_cases hd2' : dst2 = k₁
        · subst hd2'; rw [storeWorkSpace_update_k1]; omega
        · have h := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v hd2 hd2' (m2 ++ s.stk dst2)
          have hs2d2 : s2.stk dst2 = s.stk dst2 := by
            simp [s2, s1, Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h2)]
          rw [hs2d2, List.length_append] at h; omega
    dsimp only [s1, s2, S] at *; omega
  let act0 : Action Γ σ := .pop src sl.set .done
  let s₁ : Store Γ σ := act0.run s
  have r0 : RunsWithin k₀ k₁ body (.act act0) s 1 0 S s₁ :=
    RunsWithin.act_le act0 s (by omega) (le_trans (storeWorkSpace_pop_le s _ src) (by omega))
  let stepAct : Action Γ σ :=
    .push dst1 (fun v => match sl.get v with | some a => f1 a | none => default)
      (.push dst2 (fun v => match sl.get v with | some a => f2 a | none => default)
        (.pop src sl.set .done))
  let I : Store Γ σ → Prop := fun t =>
    ∃ (rem : List (Γ src)) (m1 : List (Γ dst1)) (m2 : List (Γ dst2)) (held : Option (Γ src)),
      t.var = sl.set s.var held ∧
      t.stk = Function.update (Function.update (Function.update s.stk src rem) dst1 (m1 ++ s.stk dst1))
        dst2 (m2 ++ s.stk dst2) ∧
      (match held with
        | none => rem = [] ∧ m1 = ((s.stk src).map f1).reverse ∧ m2 = ((s.stk src).map f2).reverse
        | some a =>
            (rem.map f1).reverse ++ (f1 a :: m1) = ((s.stk src).map f1).reverse ∧
            (rem.map f2).reverse ++ (f2 a :: m2) = ((s.stk src).map f2).reverse)
  let Φ : Store Γ σ → ℕ := fun t =>
    (t.stk src).length + if (sl.get t.var).isSome then 1 else 0
  have hI_ws : ∀ t, I t → storeWorkSpace k₀ k₁ t ≤ S := by
    intro t ⟨rem, m1, m2, held, _, hstk, hrel⟩
    have hlens : rem.length ≤ (s.stk src).length ∧ m1.length ≤ (s.stk src).length ∧ m2.length ≤ (s.stk src).length := by
      cases held with
      | none => rcases hrel with ⟨rfl, rfl, rfl⟩; simp
      | some a =>
        have e1 := congrArg List.length hrel.1
        have e2 := congrArg List.length hrel.2
        simp at e1 e2; omega
    have := hws_bd t.var rem m1 m2 hlens.1 hlens.2.1 hlens.2.2
    rw [← hstk] at this; exact this
  have hloop := RunsWithin.loop_uniform (k₀ := k₀) (k₁ := k₁) (body := body)
    (f := fun v => (sl.get v).isSome) (p := .act stepAct) I Φ 1 0 S
    (fun t ht hf => by
      rcases ht with ⟨rem, m1, m2, held, hvar, hstk, hrel⟩
      cases held with
      | none => rw [hvar, sl.get_set] at hf; simp at hf
      | some a =>
        let t' : Store Γ σ := stepAct.run t
        have hget : sl.get t.var = some a := by rw [hvar, sl.get_set]
        have ht_src : t.stk src = rem := by
          rw [hstk, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]
        have ht_dst1 : t.stk dst1 = m1 ++ s.stk dst1 := by
          rw [hstk, Function.update_of_ne h12, Function.update_self]
        have ht_dst2 : t.stk dst2 = m2 ++ s.stk dst2 := by
          rw [hstk, Function.update_self]
        have ht'_var : t'.var = sl.set s.var rem.head? := by
          change sl.set t.var ((Function.update (Function.update t.stk dst1 _) dst2 _ src).head?) = _
          rw [Function.update_of_ne h2, Function.update_of_ne h1, ht_src, hvar, sl.set_set]
        have ht'_stk : t'.stk =
            Function.update
              (Function.update (Function.update s.stk src rem.tail) dst1 ((f1 a :: m1) ++ s.stk dst1))
              dst2 ((f2 a :: m2) ++ s.stk dst2) := by
          change Function.update
            (Function.update (Function.update t.stk dst1 ((match sl.get t.var with | some x => f1 x | none => default) :: t.stk dst1))
              dst2 ((match sl.get t.var with | some x => f2 x | none => default) ::
                (Function.update t.stk dst1 _ dst2)))
            src ((Function.update (Function.update t.stk dst1 _) dst2 _ src).tail) = _
          rw [hget, Function.update_of_ne (Ne.symm h12), ht_dst1, ht_dst2,
            Function.update_of_ne h2, Function.update_of_ne h1, ht_src]
          funext j
          by_cases hj2 : j = dst2
          · subst j
            simp [Function.update, Ne.symm h2]
          · by_cases hj1 : j = dst1
            · subst j
              simp [Function.update, Ne.symm h1, h12]
            · by_cases hjs : j = src
              · subst j
                simp [Function.update, h1, h2]
              · simp [Function.update, hj2, hj1, hjs, hstk]
        have hI' : I t' := by
          refine ⟨rem.tail, f1 a :: m1, f2 a :: m2, rem.head?, ht'_var, ht'_stk, ?_⟩
          cases rem with
          | nil =>
            simp only [List.head?_nil, List.tail_nil]
            simp only [List.map_nil, List.reverse_nil, List.nil_append] at hrel
            exact ⟨trivial, hrel.1, hrel.2⟩
          | cons b bs =>
            simp only [List.head?_cons, List.tail_cons]
            exact ⟨by simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hrel.1,
                   by simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hrel.2⟩
        have hΦlt : Φ t' < Φ t := by
          dsimp [Φ]
          rw [ht_src, hf, ht'_var, sl.get_set, ht'_stk,
            Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]
          cases rem <;> simp
        exact ⟨t', hI', hΦlt, RunsWithin.act_le stepAct t
          (hI_ws t ⟨rem, m1, m2, some a, hvar, hstk, hrel⟩) (hI_ws t' hI')⟩)
    (fun t ht _ => hI_ws t ht)
  have hs₁_I : I s₁ := by
    refine ⟨(s.stk src).tail, [], [], (s.stk src).head?, rfl, ?_, ?_⟩
    · change Function.update s.stk src (s.stk src).tail = _
      funext j
      by_cases hj2 : j = dst2
      · subst j; simp [Function.update, Ne.symm h2]
      · by_cases hj1 : j = dst1
        · subst j; simp [Function.update, Ne.symm h1, hj2]
        · simp [Function.update, hj1, hj2]
    · cases hsk : s.stk src with
      | nil => simp
      | cons a as => simp [List.reverse_cons]
  rcases hloop s₁ hs₁_I with ⟨u, hu, huf, hrun⟩
  rcases hu with ⟨rem, m1, m2, held, hvar_u, hstk_u, hrel_u⟩
  have hheld : held = none := by
    rw [hvar_u, sl.get_set] at huf; cases held <;> simp at huf ⊢
  subst hheld
  rcases hrel_u with ⟨rfl, rfl, rfl⟩
  have hu_eq : u = ⟨sl.set s.var none,
      Function.update (Function.update (Function.update s.stk src []) dst1 (((s.stk src).map f1).reverse ++ s.stk dst1))
        dst2 (((s.stk src).map f2).reverse ++ s.stk dst2)⟩ := by
    cases u; exact (Store.mk.injEq ..).mpr ⟨hvar_u, hstk_u⟩
  rw [hu_eq] at hrun
  have hΦs₁ : Φ s₁ = (s.stk src).length := by
    dsimp [Φ, s₁, act0, Action.run]; rw [sl.get_set, Function.update_self]
    cases s.stk src <;> simp
  have hseq := r0.seq hrun
  rw [hΦs₁] at hseq
  exact hseq.mono (by omega) (by simp) (by simp)

/-- Pop every bit from `src` (which holds `l.reverse`), pushing `b` then `false` onto `dst`
(so `dst' = doubleBits l ++ dst`!). When `dst = k₁` (output stack), peak working space does NOT
increase at all! Runs in `2 * l.length + 2` steps and depth `0`. -/
def doublePrependProg (src dst : K) (hsrc : Γ src = Bool) (hdst : Γ dst = Bool)
    (sl : Slot σ Bool) : Prog P Γ σ :=
  .seq
    (.act (.pop src (fun v o => sl.set v (o.map (cast hsrc))) .done))
    (.loop (fun v => (sl.get v).isSome)
      (.act (.push dst (fun v => cast hdst.symm ((sl.get v).getD false))
        (.push dst (fun _ => cast hdst.symm false)
          (.pop src (fun v o => sl.set v (o.map (cast hsrc))) .done)))))

omit [DecidableEq K] [Fintype K] in
lemma doublePrependProg_noPush (src dst k : K) (hne : dst ≠ k)
    (hsrc : Γ src = Bool) (hdst : Γ dst = Bool) (sl : Slot σ Bool) :
    (doublePrependProg (P := P) src dst hsrc hdst sl).noPush k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma doublePrependProg_noPop (src dst k : K) (hne : src ≠ k)
    (hsrc : Γ src = Bool) (hdst : Γ dst = Bool) (sl : Slot σ Bool) :
    (doublePrependProg (P := P) src dst hsrc hdst sl).noPop k :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

theorem doublePrependProg_spec (src dst : K) (hne : src ≠ dst)
    (hsrc : Γ src = Bool) (hdst : Γ dst = Bool) (sl : Slot σ Bool) (s : Store Γ σ)
    (l : List Bool) (hl : s.stk src = l.reverse.map (cast hsrc.symm)) :
    RunsWithin k₀ k₁ body (doublePrependProg src dst hsrc hdst sl) s
      (2 * l.length + 2) 0
      (storeWorkSpace k₀ k₁ s + if dst = k₀ ∨ dst = k₁ then 0 else 2 * l.length)
      ⟨sl.set s.var none,
        Function.update (Function.update s.stk src []) dst
          ((doubleBits l).map (cast hdst.symm) ++ s.stk dst)⟩ := by
  -- Work by specializing `cast` cleanly via `Γ src = Bool`, `Γ dst = Bool`:
  -- Use `eSrc`/`eDst` style helper or direct induction on `l.reverse`!
  set extra : ℕ := if dst = k₀ ∨ dst = k₁ then 0 else 2 * l.length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : σ) (rem : List Bool) (acc : List Bool),
      rem.length ≤ l.length → acc.length ≤ 2 * l.length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src (rem.map (cast hsrc.symm))) dst
          (acc.map (cast hdst.symm) ++ s.stk dst)⟩ ≤ S := by
    intro v rem acc hrem hacc
    let s1 : Store Γ σ := ⟨v, Function.update s.stk src (rem.map (cast hsrc.symm))⟩
    have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s := by
      refine storeWorkSpace_update_of_le s v src _ ?_
      rw [hl]; simp [hrem]
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc.map (cast hdst.symm) ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc.map (cast hdst.symm) ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2
        (acc.map (cast hdst.symm) ++ s.stk dst)
      have hs1d : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
      rw [hs1d, List.length_append, List.length_map] at hw2
      have hex : extra = 2 * l.length := by
        dsimp [extra]
        have : ¬ (dst = k₀ ∨ dst = k₁) := fun h => h.elim hdst_io.1 hdst_io.2
        simp [this]
      dsimp only [s1, S] at *; omega
  let act0 : Action Γ σ := .pop src (fun v o => sl.set v (o.map (cast hsrc))) .done
  let stepAct : Action Γ σ :=
    .push dst (fun v => cast hdst.symm ((sl.get v).getD false))
      (.push dst (fun _ => cast hdst.symm false)
        (.pop src (fun v o => sl.set v (o.map (cast hsrc))) .done))
  let s₁ : Store Γ σ := act0.run s
  have r0 : RunsWithin k₀ k₁ body (.act act0) s 1 0 S s₁ :=
    RunsWithin.act_le act0 s (by omega) (le_trans (storeWorkSpace_pop_le s _ src) (by omega))
  -- Induction on `rem` directly!
  have hloop_ind : ∀ (rem acc : List Bool) (held : Option Bool),
      (match held with
        | none => rem = [] ∧ acc = doubleBits l
        | some b => doubleBits rem.reverse ++ (false :: b :: acc) = doubleBits l) →
      RunsWithin k₀ k₁ body (.loop (fun v => (sl.get v).isSome) (.act stepAct))
        ⟨sl.set s.var held,
          Function.update (Function.update s.stk src (rem.map (cast hsrc.symm))) dst
            (acc.map (cast hdst.symm) ++ s.stk dst)⟩
        (2 * (rem.length + if held.isSome then 1 else 0) + 1) 0 S
        ⟨sl.set s.var none,
          Function.update (Function.update s.stk src []) dst
            ((doubleBits l).map (cast hdst.symm) ++ s.stk dst)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc held hrel
      cases held with
      | none =>
        rcases hrel with ⟨_, rfl⟩
        have hws := hws_bd (sl.set s.var none) [] (doubleBits l) (by simp) (by rw [doubleBits_length])
        exact (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v => (sl.get v).isSome) (p := .act stepAct) (by simp [sl.get_set])).mono
          (by simp) le_rfl hws
      | some b =>
        simp only [List.reverse_nil, doubleBits, List.nil_append] at hrel
        let stIn : Store Γ σ := ⟨sl.set s.var (some b),
          Function.update (Function.update s.stk src []) dst (acc.map (cast hdst.symm) ++ s.stk dst)⟩
        let stOut : Store Γ σ := ⟨sl.set s.var none,
          Function.update (Function.update s.stk src []) dst
            ((doubleBits l).map (cast hdst.symm) ++ s.stk dst)⟩
        have hstep : stepAct.run stIn = stOut := by
          refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
          · dsimp only [stepAct, Action.run, stIn, stOut]
            rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne,
              Function.update_self]
            simp [sl.set_set]
          · dsimp only [stepAct, Action.run, stIn, stOut]
            rw [sl.get_set, Option.getD_some, Function.update_of_ne hne, Function.update_of_ne hne,
              Function.update_of_ne hne, Function.update_self, Function.update_self, Function.update_self]
            funext j
            by_cases hjd : j = dst
            · subst j
              simp [Function.update, Ne.symm hne, ← hrel]
            · by_cases hjs : j = src
              · subst j; simp [Function.update, hne]
              · simp [Function.update, hjd, hjs]
        have hlen_acc : acc.length ≤ 2 * l.length := by
          have := congrArg List.length hrel; simp [doubleBits_length] at this; omega
        have hwsIn := hws_bd (sl.set s.var (some b)) [] acc (by simp) hlen_acc
        have hwsOut := hws_bd (sl.set s.var none) [] (doubleBits l) (by simp) (by rw [doubleBits_length])
        have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stOut := by
          rw [← hstep]; exact RunsWithin.act_le stepAct stIn hwsIn (by rw [hstep]; exact hwsOut)
        have r2 : RunsWithin k₀ k₁ body (.loop (fun v => (sl.get v).isSome) (.act stepAct))
            stOut 1 0 S stOut :=
          (RunsWithin.loop_false (by simp [stOut, sl.get_set])).mono le_rfl le_rfl hwsOut
        exact (RunsWithin.loop_true (by simp [stIn, sl.get_set]) r1 r2).mono
          (by simp) (by simp) (max_le le_rfl le_rfl)
    | cons b' bs ih =>
      intro acc held hrel
      cases held with
      | none => rcases hrel with ⟨hnil, _⟩; cases hnil
      | some b =>
        let stIn : Store Γ σ := ⟨sl.set s.var (some b),
          Function.update (Function.update s.stk src ((b' :: bs).map (cast hsrc.symm))) dst
            (acc.map (cast hdst.symm) ++ s.stk dst)⟩
        let stNext : Store Γ σ := ⟨sl.set s.var (some b'),
          Function.update (Function.update s.stk src (bs.map (cast hsrc.symm))) dst
            ((false :: b :: acc).map (cast hdst.symm) ++ s.stk dst)⟩
        have hstep : stepAct.run stIn = stNext := by
          refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
          · dsimp only [stepAct, Action.run, stIn, stNext]
            rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne,
              Function.update_self]
            simp [sl.set_set, cast_cast]
          · dsimp only [stepAct, Action.run, stIn, stNext]
            rw [sl.get_set, Option.getD_some, Function.update_of_ne hne, Function.update_of_ne hne,
              Function.update_of_ne hne, Function.update_self, Function.update_self, Function.update_self]
            funext j
            by_cases hjd : j = dst
            · subst j; simp [Function.update, Ne.symm hne]
            · by_cases hjs : j = src
              · subst j; simp [Function.update, hne]
              · simp [Function.update, hjd, hjs]
        have hlen_rel := congrArg List.length hrel
        simp only [List.length_append, doubleBits_length, List.length_reverse, List.length_cons] at hlen_rel
        have hwsIn := hws_bd (sl.set s.var (some b)) (b' :: bs) acc (by simp; omega) (by omega)
        have hwsNext := hws_bd (sl.set s.var (some b')) bs (false :: b :: acc) (by omega) (by simp; omega)
        have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stNext := by
          rw [← hstep]; exact RunsWithin.act_le stepAct stIn hwsIn (by rw [hstep]; exact hwsNext)
        have hdouble_append : ∀ u v : List Bool, doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
          intro u v; induction u with | nil => rfl | cons x xs ihu => simp [doubleBits, ihu]
        have hrel' : doubleBits bs.reverse ++ (false :: b' :: false :: b :: acc) = doubleBits l := by
          rw [List.reverse_cons, hdouble_append] at hrel
          simpa [doubleBits, List.append_assoc] using hrel
        have rRest := ih (false :: b :: acc) (some b') hrel'
        exact (RunsWithin.loop_true (by simp [stIn, sl.get_set]) r1 rRest).mono
          (by simp; omega) (by simp) (max_le le_rfl le_rfl)
  -- Match `s₁` to `hloop_ind`
  cases hrev : l.reverse with
  | nil =>
    have hl_nil : l = [] := List.reverse_eq_nil_iff.mp hrev
    subst hl_nil
    have hs1_eq : s₁ = ⟨sl.set s.var none,
        Function.update (Function.update s.stk src ([].map (cast hsrc.symm))) dst
          ([].map (cast hdst.symm) ++ s.stk dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [hl], ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst j; simp [Function.update, Ne.symm hne]
      · by_cases hjs : j = src
        · subst j; simp [hl, Function.update, hne]
        · simp [Function.update, hjd, hjs]
    have rL := hloop_ind [] [] none ⟨rfl, rfl⟩
    rw [← hs1_eq] at rL
    exact (r0.seq rL).mono (by simp) (by simp) (by simp)
  | cons b bs =>
    have hs1_eq : s₁ = ⟨sl.set s.var (some b),
        Function.update (Function.update s.stk src (bs.map (cast hsrc.symm))) dst
          ([].map (cast hdst.symm) ++ s.stk dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [hl, hrev, cast_cast], ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst j; simp [Function.update, Ne.symm hne]
      · by_cases hjs : j = src
        · subst j; simp [hl, hrev, Function.update, hne]
        · simp [Function.update, hjd, hjs]
    have hdouble_append : ∀ u v : List Bool, doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
      intro u v; induction u with | nil => rfl | cons x xs ihu => simp [doubleBits, ihu]
    have hrel0 : doubleBits bs.reverse ++ (false :: b :: []) = doubleBits l := by
      have hl_eq : l = bs.reverse ++ [b] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      rw [hl_eq, hdouble_append]; rfl
    have rL := hloop_ind bs [] (some b) hrel0
    rw [← hs1_eq] at rL
    have hlen_bs : bs.length + 1 = l.length := by
      have := congrArg List.length hrev; simp at this; omega
    exact (r0.seq rL).mono (by simp; omega) (by simp) (by simp)

end ExtraStackPrimitives

/-! ### Combinator 5: Constant Machine (`TM2Spec.const`) -/

private inductive ConstK | kIn | kOut deriving DecidableEq
private instance : Fintype ConstK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def constΓ (αΓ βΓ : Type) : ConstK → Type
  | .kIn => αΓ
  | .kOut => βΓ

private def constPushList {αΓ βΓ : Type} : List βΓ → Action (constΓ αΓ βΓ) (Option αΓ)
  | [] => .done
  | b :: bs => .push .kOut (fun _ => b) (constPushList bs)

lemma constPushList_noPush {αΓ βΓ : Type} (l : List βΓ) :
    (constPushList (αΓ := αΓ) l).noPush .kIn := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ⟨by decide, ih⟩

lemma constPushList_noPop {αΓ βΓ : Type} (l : List βΓ) :
    (constPushList (αΓ := αΓ) l).noPop .kOut := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ih

lemma constPushList_run {αΓ βΓ : Type} (l : List βΓ) (s : Store (constΓ αΓ βΓ) (Option αΓ)) :
    (constPushList l).run s = ⟨s.var, Function.update s.stk .kOut (l.reverse ++ s.stk .kOut)⟩ := by
  induction l generalizing s with
  | nil =>
    cases s with | mk v stk =>
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
  | cons b bs ih =>
    simp only [constPushList, Action.run]
    rw [ih]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [Function.update, List.reverse_cons, List.append_assoc]

/-- Constant function machine `a ↦ c`: clears `kIn` and pushes `eb c` onto `kOut` in a single
action! Runs in `2 * |ea a| + 5` steps and total space `|ea a| + |eb c| + 1`. -/
noncomputable def TM2Spec.const {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (c : β) :
    TM2Spec ea eb (fun _ => c) := by
  let sl : Slot (Option αΓ) αΓ := ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (constΓ αΓ βΓ) (Option αΓ) :=
    .seq (clearStackProg ConstK.kIn sl) (.act (constPushList (eb c).reverse))
  refine TM2Spec.of_stackProg (K := ConstK) (Γ := constΓ αΓ βΓ) (σ := Option αΓ) (P := Unit)
    ea eb (fun _ => c) .kIn .kOut none (Equiv.refl αΓ) (Equiv.refl βΓ)
    (fun _ => prog) ()
    (fun _ => ⟨clearStackProg_noPush _ _ _, constPushList_noPush _⟩)
    (fun _ => ⟨clearStackProg_noPop _ _ (by decide) _, constPushList_noPop _⟩)
    (fun a => 2 * (ea a).length + 3) 0 (fun _ => 0)
    (fun a => ?_)
  have hws0 : ∀ st : Store (constΓ αΓ βΓ) (Option αΓ), storeWorkSpace ConstK.kIn ConstK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hfilt : (Finset.univ.filter (fun k : ConstK => k ≠ ConstK.kIn ∧ k ≠ ConstK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hfilt, Finset.sum_empty]
  let s0 : Store (constΓ αΓ βΓ) (Option αΓ) :=
    initStore (K := ConstK) (Γ := constΓ αΓ βΓ) .kIn none ((ea a).map (Equiv.refl αΓ))
  have r1 := clearStackProg_spec (k₀ := ConstK.kIn) (k₁ := ConstK.kOut) (body := fun _ => prog)
    ConstK.kIn sl s0
  rw [hws0] at r1
  have hlen : (s0.stk ConstK.kIn).length = (ea a).length := by simp [s0, initStore]
  rw [hlen] at r1
  let s1 : Store (constΓ αΓ βΓ) (Option αΓ) := ⟨none, Function.update s0.stk ConstK.kIn []⟩
  have r2 : RunsWithin ConstK.kIn ConstK.kOut (fun _ => prog)
      (.act (constPushList (eb c).reverse)) s1 1 0 0
      (haltStore ConstK.kOut none ((eb c).map (Equiv.refl βΓ))) := by
    refine runsWithin_congr_end (RunsWithin.act_le _ s1 (by rw [hws0]) (by rw [hws0])) ?_
    rw [constPushList_run]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s1, s0, initStore, Function.update]
  exact (r1.seq r2).mono (by omega) (by simp) (by simp)

/-! ### Combinators 6 & 7: Pair Projections (`TM2Spec.fst`, `TM2Spec.snd`) -/

private inductive ProjK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype ProjK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def projΓ : ProjK → Type := fun _ => Bool

/-- Register for projection scan: `(optBit, loopingFlag, curTag)`. -/
private abbrev Projσ := Option Bool × Bool × Bool

private def projSl : Slot Projσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- Pop one pair `(b0, b1)` from `kIn`: if `b0 = false`, push `b1` onto `kTmp` (when `save = true`)
and keep `looping = true`; if `b0 = true`, set `looping = false`. -/
private def popPairStep (save : Bool) : Action projΓ Projσ :=
  .pop .kIn (fun v o => (v.1, v.2.1, o.getD true))
    (.pop .kIn (fun v o => (o, !v.2.2, v.2.2))
      (.branch (fun v => v.2.1 && save)
        (.push .kTmp (fun v => v.1.getD false) (.load (fun v => (none, v.2.1, false)) .done))
        (.load (fun v => (none, v.2.1, false)) .done)))

lemma popPairStep_noPush (save : Bool) : (popPairStep save).noPush .kIn :=
  ⟨⟨by decide, trivial⟩, trivial⟩

lemma popPairStep_noPop (save : Bool) : (popPairStep save).noPop .kOut :=
  ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩

private lemma popPairLoop_spec (save : Bool) (body : Unit → Prog Unit projΓ Projσ)
    (l1 l2 : List Bool) (acc : List Bool) (B : ℕ) (hB : (if save then l1.length else 0) + acc.length ≤ B) :
    RunsWithin ProjK.kIn ProjK.kOut body
      (.loop (fun v => v.2.1) (.act (popPairStep save)))
      ⟨(none, true, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => acc | .kOut => []⟩
      (2 * l1.length + 3) 0 B
      ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp => (if save then l1.reverse else []) ++ acc | .kOut => []⟩ := by
  have hfilt : (Finset.univ.filter (fun k : ProjK => k ≠ ProjK.kIn ∧ k ≠ ProjK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws : ∀ (v : Projσ) (sIn sTmp sOut : List Bool),
      storeWorkSpace ProjK.kIn ProjK.kOut (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ : Store projΓ Projσ) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
  induction l1 generalizing acc with
  | nil =>
    let stIn : Store projΓ Projσ :=
      ⟨(none, true, false), fun k => match k with | .kIn => [true, false] ++ l2 | .kTmp => acc | .kOut => []⟩
    let stOut : Store projΓ Projσ :=
      ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp => acc | .kOut => []⟩
    have hrun : (popPairStep save).run stIn = stOut := by
      dsimp only [popPairStep, Action.run, stIn]
      simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
        Bool.not_true, Bool.false_and]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin ProjK.kIn ProjK.kOut body (.act (popPairStep save)) stIn 1 0 B stOut := by
      rw [← hrun]
      exact RunsWithin.act_le _ stIn (by rw [hws]; omega) (by rw [hrun, hws]; omega)
    have r2 : RunsWithin ProjK.kIn ProjK.kOut body (.loop (fun v => v.2.1) (.act (popPairStep save)))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [hws]; omega)
    simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | cons b bs ih =>
    let stIn : Store projΓ Projσ :=
      ⟨(none, true, false), fun k => match k with
        | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ l2) | .kTmp => acc | .kOut => []⟩
    let acc' : List Bool := if save then b :: acc else acc
    let stNext : Store projΓ Projσ :=
      ⟨(none, true, false), fun k => match k with
        | .kIn => doubleBits bs ++ [true, false] ++ l2 | .kTmp => acc' | .kOut => []⟩
    have hrun : (popPairStep save).run stIn = stNext := by
      dsimp only [popPairStep, Action.run, stIn]
      cases save with
      | false =>
        simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false,
          Bool.and_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [acc', Function.update]
      | true =>
        simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false,
          Bool.and_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [acc', Function.update]
    have hwsIn : storeWorkSpace ProjK.kIn ProjK.kOut stIn ≤ B := by
      rw [hws]; cases save <;> simp at hB ⊢ <;> omega
    have hwsNext : storeWorkSpace ProjK.kIn ProjK.kOut stNext ≤ B := by
      rw [hws]; cases save <;> simp [acc'] at hB ⊢ <;> omega
    have r1 : RunsWithin ProjK.kIn ProjK.kOut body (.act (popPairStep save)) stIn 1 0 B stNext := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hrun]; exact hwsNext)
    have hB' : (if save then bs.length else 0) + acc'.length ≤ B := by
      cases save <;> simp [acc'] at hB ⊢ <;> omega
    have rRest := ih acc' hB'
    have happ : (if save then bs.reverse else []) ++ acc' = (if save then (b :: bs).reverse else []) ++ acc := by
      cases save <;> simp [acc', List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [doubleBits, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- First projection `TM2Spec.fst : pairBitEnc ea eb → ea` in linear time and space! -/
noncomputable def TM2Spec.fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc ea eb) ea Prod.fst := by
  let prog : Prog Unit projΓ Projσ :=
    .seq (.act (.load (fun _ => (none, true, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act (popPairStep true)))
    (.seq (clearStackProg ProjK.kIn projSl)
          (transferMapStackProg ProjK.kTmp ProjK.kOut _root_.id projSl)))
  refine TM2Spec.of_stackProg (K := ProjK) (Γ := projΓ) (σ := Projσ) (P := Unit)
    (pairBitEnc ea eb) ea Prod.fst .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨popPairStep_noPush true, ⟨clearStackProg_noPush _ _ _,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨popPairStep_noPop true, ⟨clearStackProg_noPop _ _ (by decide) _,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun p => 4 * (ea p.1).length + 2 * (eb p.2).length + 8) 0 (fun p => (ea p.1).length)
    (fun p => ?_)
  set l1 := ea p.1; set l2 := eb p.2
  have hfilt : (Finset.univ.filter (fun k : ProjK => k ≠ ProjK.kIn ∧ k ≠ ProjK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws : ∀ (v : Projσ) (sIn sTmp sOut : List Bool),
      storeWorkSpace ProjK.kIn ProjK.kOut (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ : Store projΓ Projσ) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
  let s0 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | .kOut => []⟩
  let s1 : Store projΓ Projσ :=
    ⟨(none, true, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | .kOut => []⟩
  let s2 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp => l1.reverse | .kOut => []⟩
  let s3 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => l1.reverse | .kOut => []⟩
  let s4 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => l1⟩
  have hs0 : initStore ProjK.kIn (none, false, false) ((pairBitEnc ea eb p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs4 : s4 = haltStore ProjK.kOut (none, false, false) ((ea p.1).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [l1]
  have r0 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog) (.act (.load (fun _ => (none, true, false)) .done))
      s0 1 0 l1.length s1 :=
    RunsWithin.act_le _ s0 (by rw [hws]; simp) (by change storeWorkSpace ProjK.kIn ProjK.kOut s1 ≤ l1.length; rw [hws]; simp)
  have r1 := popPairLoop_spec true (fun _ => prog) l1 l2 [] l1.length (by simp)
  have r2 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog) (clearStackProg ProjK.kIn projSl)
      s2 (2 * l2.length + 2) 0 l1.length s3 := by
    have hr := clearStackProg_spec (k₀ := ProjK.kIn) (k₁ := ProjK.kOut) (body := fun _ => prog) ProjK.kIn projSl s2
    have hws2 : storeWorkSpace ProjK.kIn ProjK.kOut s2 = l1.length := by rw [hws]; simp
    have hlen2 : (s2.stk ProjK.kIn).length = l2.length := rfl
    rw [hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog)
      (transferMapStackProg ProjK.kTmp ProjK.kOut _root_.id projSl) s3 (2 * l1.length + 2) 0 l1.length s4 := by
    have hr := transferMapStackProg_spec (k₀ := ProjK.kIn) (k₁ := ProjK.kOut) (body := fun _ => prog)
      ProjK.kTmp ProjK.kOut (by decide) _root_.id projSl s3
    have hws3 : storeWorkSpace ProjK.kIn ProjK.kOut s3 = l1.length := by rw [hws]; simp
    have hlen3 : (s3.stk ProjK.kTmp).length = l1.length := by simp [s3]
    simp only [or_true, ↓reduceIte, add_zero, hws3, hlen3] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update]
  rw [hs0, ← hs4]
  have r1' : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act (popPairStep true)))
      s1 (2 * l1.length + 3) 0 l1.length s2 := by simpa [s1, s2] using r1
  exact (r0.seq (r1'.seq (r2.seq r3))).mono (by omega) (by simp) (by simp)

/-- Second projection `TM2Spec.snd : pairBitEnc ea eb → eb` in linear time and space! -/
noncomputable def TM2Spec.snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc ea eb) eb Prod.snd := by
  let prog : Prog Unit projΓ Projσ :=
    .seq (.act (.load (fun _ => (none, true, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act (popPairStep false)))
    (.seq (transferMapStackProg ProjK.kIn ProjK.kTmp _root_.id projSl)
          (transferMapStackProg ProjK.kTmp ProjK.kOut _root_.id projSl)))
  refine TM2Spec.of_stackProg (K := ProjK) (Γ := projΓ) (σ := Projσ) (P := Unit)
    (pairBitEnc ea eb) eb Prod.snd .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨popPairStep_noPush false, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨popPairStep_noPop false, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun p => 2 * (ea p.1).length + 4 * (eb p.2).length + 8) 0 (fun p => (eb p.2).length)
    (fun p => ?_)
  set l1 := ea p.1; set l2 := eb p.2
  have hfilt : (Finset.univ.filter (fun k : ProjK => k ≠ ProjK.kIn ∧ k ≠ ProjK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws : ∀ (v : Projσ) (sIn sTmp sOut : List Bool),
      storeWorkSpace ProjK.kIn ProjK.kOut (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ : Store projΓ Projσ) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
  let s0 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | .kOut => []⟩
  let s1 : Store projΓ Projσ :=
    ⟨(none, true, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | .kOut => []⟩
  let s2 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp => [] | .kOut => []⟩
  let s3 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => l2.reverse | .kOut => []⟩
  let s4 : Store projΓ Projσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => l2⟩
  have hs0 : initStore ProjK.kIn (none, false, false) ((pairBitEnc ea eb p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs4 : s4 = haltStore ProjK.kOut (none, false, false) ((eb p.2).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [l2]
  have r0 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog) (.act (.load (fun _ => (none, true, false)) .done))
      s0 1 0 l2.length s1 :=
    RunsWithin.act_le _ s0 (by rw [hws]; simp) (by change storeWorkSpace ProjK.kIn ProjK.kOut s1 ≤ l2.length; rw [hws]; simp)
  have r1 := popPairLoop_spec false (fun _ => prog) l1 l2 [] l2.length (by simp)
  have r2 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog)
      (transferMapStackProg ProjK.kIn ProjK.kTmp _root_.id projSl) s2 (2 * l2.length + 2) 0 l2.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := ProjK.kIn) (k₁ := ProjK.kOut) (body := fun _ => prog)
      ProjK.kIn ProjK.kTmp (by decide) _root_.id projSl s2
    have hws2 : storeWorkSpace ProjK.kIn ProjK.kOut s2 = 0 := by rw [hws]; rfl
    have hlen2 : (s2.stk ProjK.kIn).length = l2.length := rfl
    have hcond : ¬ ((ProjK.kIn ≠ ProjK.kIn ∧ ProjK.kIn ≠ ProjK.kOut) ∨ ProjK.kTmp = ProjK.kIn ∨ ProjK.kTmp = ProjK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws2, zero_add, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog)
      (transferMapStackProg ProjK.kTmp ProjK.kOut _root_.id projSl) s3 (2 * l2.length + 2) 0 l2.length s4 := by
    have hr := transferMapStackProg_spec (k₀ := ProjK.kIn) (k₁ := ProjK.kOut) (body := fun _ => prog)
      ProjK.kTmp ProjK.kOut (by decide) _root_.id projSl s3
    have hws3 : storeWorkSpace ProjK.kIn ProjK.kOut s3 = l2.length := by rw [hws]; simp
    have hlen3 : (s3.stk ProjK.kTmp).length = l2.length := by simp [s3]
    simp only [or_true, ↓reduceIte, add_zero, hws3, hlen3] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update]
  rw [hs0, ← hs4]
  have r1' : RunsWithin ProjK.kIn ProjK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act (popPairStep false)))
      s1 (2 * l1.length + 3) 0 l2.length s2 := by simpa [s1, s2] using r1
  exact (r0.seq (r1'.seq (r2.seq r3))).mono (by omega) (by simp) (by simp)

/-! ### Combinator 8: Tight-Space Pairing (`TM2Spec.pair`) -/

private inductive PairK | kIn | kSave | kTmp | kOut deriving DecidableEq
private instance : Fintype PairK where
  elems := {.kIn, .kSave, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def pairΓ : PairK → Type := fun _ => Bool

private abbrev Pairσ := Option Bool

private def pairSl : Slot Pairσ Bool where
  get v := v
  set _ o := o
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- **Tight-Space Pairing (`TM2Spec.pair`):**
Computes `a ↦ (f a, g a)` encoded as `pairBitEnc eb ec (f a, g a)`!
Strategy (minimal working space):
1. Duplicate `kIn` into `kSave` and `kTmp` (both reversed).
2. Move `kTmp → M₂.k₀` (restores `a`), run `M₂`, move `M₂.k₁ → kTmp → kOut` (`kOut = ec (g a)`).
3. Push `false` then `true` onto `kOut` (`kOut = [true, false] ++ ec (g a)`).
4. Move `kSave → M₁.k₀` (restores `a`), run `M₁`, move `M₁.k₁ → kTmp` (`kTmp = (eb (f a)).reverse`).
5. `doublePrependProg kTmp kOut` (`kOut = doubleBits (eb (f a)) ++ [true, false] ++ ec (g a)`).
Peak working space is `max (M₂.spaceOf a + |ea a|) (max (M₁.spaceOf a) (max (2 * |ea a|) (max |eb (f a)| |ec (g a)|)))`! -/
noncomputable def TM2Spec.pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) :
    TM2Spec ea (pairBitEnc eb ec) (fun a => (f a, g a)) := by
  let subs : Bool → FinTM2 := fun b => if b then M₂.tm else M₁.tm
  letI : Inhabited (FamΓ pairΓ subs (.inl .kSave)) := ⟨false⟩
  letI : Inhabited (FamΓ pairΓ subs (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ pairΓ subs (.inl .kOut)) := ⟨false⟩
  letI : Inhabited (FamΓ pairΓ subs (.inr ⟨false, M₁.tm.k₀⟩)) := ⟨M₁.inputAlphabet.symm false⟩
  letI : Inhabited (FamΓ pairΓ subs (.inr ⟨true, M₂.tm.k₀⟩)) := ⟨M₂.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ Pairσ subs) (FamΓ pairΓ subs (.inl .kIn)) := pairSl.liftFamEquiv (Equiv.refl Bool)
  let slSave : Slot (Famσ Pairσ subs) (FamΓ pairΓ subs (.inl .kSave)) := pairSl.liftFamEquiv (Equiv.refl Bool)
  let slTmp : Slot (Famσ Pairσ subs) (FamΓ pairΓ subs (.inl .kTmp)) := pairSl.liftFamEquiv (Equiv.refl Bool)
  let slM1Out : Slot (Famσ Pairσ subs) (FamΓ pairΓ subs (.inr ⟨false, M₁.tm.k₁⟩)) :=
    pairSl.liftFamEquiv M₁.outputAlphabet
  let slM2Out : Slot (Famσ Pairσ subs) (FamΓ pairΓ subs (.inr ⟨true, M₂.tm.k₁⟩)) :=
    pairSl.liftFamEquiv M₂.outputAlphabet
  let slBoolFam : Slot (Famσ Pairσ subs) Bool := pairSl.liftFamEquiv (Equiv.refl Bool)
  let pushSepAct : Action (FamΓ pairΓ subs) (Famσ Pairσ subs) :=
    .push (.inl PairK.kOut) (fun _ => false) (.push (.inl PairK.kOut) (fun _ => true) .done)
  let prog : Prog Unit (FamΓ pairΓ subs) (Famσ Pairσ subs) :=
    .seq (dupMapStackProg (.inl PairK.kIn) (.inl PairK.kSave) (.inl PairK.kTmp) _root_.id _root_.id slIn)
    (.seq (transferMapStackProg (.inl PairK.kTmp) (.inr ⟨true, M₂.tm.k₀⟩) M₂.inputAlphabet.invFun slTmp)
    (.seq (runFamilyProg subs true)
    (.seq (transferMapStackProg (.inr ⟨true, M₂.tm.k₁⟩) (.inl PairK.kTmp) M₂.outputAlphabet slM2Out)
    (.seq (transferMapStackProg (.inl PairK.kTmp) (.inl PairK.kOut) _root_.id slTmp)
    (.seq (.act pushSepAct)
    (.seq (transferMapStackProg (.inl PairK.kSave) (.inr ⟨false, M₁.tm.k₀⟩) M₁.inputAlphabet.invFun slSave)
    (.seq (runFamilyProg subs false)
    (.seq (transferMapStackProg (.inr ⟨false, M₁.tm.k₁⟩) (.inl PairK.kTmp) M₁.outputAlphabet slM1Out)
          (doublePrependProg (.inl PairK.kTmp) (.inl PairK.kOut) rfl rfl slBoolFam)))))))))
  refine TM2Spec.of_stackProg
    (K := FamK PairK subs) (Γ := FamΓ pairΓ subs) (σ := Famσ Pairσ subs) (P := Unit)
    ea (pairBitEnc eb ec) (fun a => (f a, g a)) (.inl .kIn) (.inl .kOut) (none, none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨dupMapStackProg_noPush _ _ _ _ (by simp) (by simp) _ _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush subs true PairK.kIn,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush subs false PairK.kIn,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
       doublePrependProg_noPush _ _ _ (by simp) rfl rfl _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨dupMapStackProg_noPop _ _ _ _ (by simp) _ _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop subs true PairK.kOut,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop subs false PairK.kOut,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
       doublePrependProg_noPop _ _ _ (by simp) rfl rfl _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun a => 2 * M₁.timeOf a + 2 * M₂.timeOf a +
      6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 20)
    0
    (fun a => max (M₂.spaceOf a + (ea a).length)
      (max (M₁.spaceOf a) (max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length))))
    (fun a => ?_)
  let _ := M₁.tm.kDecidableEq; let _ := M₁.tm.kFin
  let _ := M₂.tm.kDecidableEq; let _ := M₂.tm.kFin
  set la := ea a; set lb := eb (f a); set lc := ec (g a)
  rcases M₁.runs a with ⟨hM1, hsp1⟩
  rcases M₂.runs a with ⟨hM2, hsp2⟩
  set S : ℕ := max (M₂.spaceOf a + la.length)
    (max (M₁.spaceOf a) (max (2 * la.length) (max lb.length lc.length + la.length)))
  have hfilt : (Finset.univ.filter (fun k : PairK => k ≠ PairK.kIn ∧ k ≠ PairK.kOut)) = {.kSave, .kTmp} := by
    ext k; cases k <;> simp
  have hwsHost : ∀ (sIn sSave sTmp sOut : List Bool),
      storeWorkSpace PairK.kIn PairK.kOut
        (⟨none, fun k => match k with | .kIn => sIn | .kSave => sSave | .kTmp => sTmp | .kOut => sOut⟩ : Store pairΓ Pairσ) =
        sSave.length + sTmp.length := by
    intro sIn sSave sTmp sOut; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]
  let mkH : List Bool → List Bool → List Bool → List Bool → ∀ k : PairK, List (pairΓ k) :=
    fun sIn sSave sTmp sOut k => match k with | .kIn => sIn | .kSave => sSave | .kTmp => sTmp | .kOut => sOut
  let s0 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH la [] [] []) (emptyFamStk subs)⟩
  let s1 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse la.reverse []) (emptyFamStk subs)⟩
  let s2 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse [] []) (Function.update (emptyFamStk subs) true (initList M₂.tm (la.map M₂.inputAlphabet.invFun)).stk)⟩
  let s3 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse [] []) (Function.update (emptyFamStk subs) true (haltList M₂.tm (lc.map M₂.outputAlphabet.invFun)).stk)⟩
  let s4 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse lc.reverse []) (emptyFamStk subs)⟩
  let s5 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse [] lc) (emptyFamStk subs)⟩
  let s6 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] la.reverse [] ([true, false] ++ lc)) (emptyFamStk subs)⟩
  let s7 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] [] [] ([true, false] ++ lc)) (Function.update (emptyFamStk subs) false (initList M₁.tm (la.map M₁.inputAlphabet.invFun)).stk)⟩
  let s8 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] [] [] ([true, false] ++ lc)) (Function.update (emptyFamStk subs) false (haltList M₁.tm (lb.map M₁.outputAlphabet.invFun)).stk)⟩
  let s9 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] [] lb.reverse ([true, false] ++ lc)) (emptyFamStk subs)⟩
  let s10 : Store (FamΓ pairΓ subs) (Famσ Pairσ subs) := ⟨(none, none), combineFamStk subs (mkH [] [] [] (doubleBits lb ++ [true, false] ++ lc)) (emptyFamStk subs)⟩
  have hs0 : initStore (.inl PairK.kIn) ((none, none) : Famσ Pairσ subs) (la.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [mkH, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have hs10 : s10 = haltStore (.inl PairK.kOut) ((none, none) : Famσ Pairσ subs) ((pairBitEnc eb ec (f a, g a)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [mkH, combineFamStk, pairBitEnc, lb, lc]
    · simp [combineFamStk, emptyFamStk]
  -- 1. dup kIn -> kSave, kTmp
  have r1 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (dupMapStackProg (.inl PairK.kIn) (.inl PairK.kSave) (.inl PairK.kTmp) _root_.id _root_.id slIn)
      s0 (2 * la.length + 2) 0 S s1 := by
    have hr := dupMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inl PairK.kIn) (.inl PairK.kSave) (.inl PairK.kTmp) (by simp) (by simp) (by simp) _root_.id _root_.id slIn s0
    have hws0 : storeWorkSpace (.inl PairK.kIn) (.inl PairK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsHost]; simp
    have hlen : (s0.stk (.inl PairK.kIn)).length = la.length := rfl
    rw [hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s0, mkH, combineFamStk, Function.update]
    · simp [s0, combineFamStk, Function.update]
  -- 2. kTmp -> M₂.k₀
  have r2 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl PairK.kTmp) (.inr ⟨true, M₂.tm.k₀⟩) M₂.inputAlphabet.invFun slTmp)
      s1 (2 * la.length + 2) 0 S s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inl PairK.kTmp) (.inr ⟨true, M₂.tm.k₀⟩) Sum.inl_ne_inr M₂.inputAlphabet.invFun slTmp s1
    have hlen : (s1.stk (.inl PairK.kTmp)).length = la.length := by simp [s1, combineFamStk, mkH]
    have hcond : ((Sum.inl PairK.kTmp : FamK PairK subs) ≠ .inl PairK.kIn ∧
        (Sum.inl PairK.kTmp : FamK PairK subs) ≠ .inl PairK.kOut) ∨
        (Sum.inr ⟨true, M₂.tm.k₀⟩ : FamK PairK subs) = .inl PairK.kIn ∨
        (Sum.inr ⟨true, M₂.tm.k₀⟩ : FamK PairK subs) = .inl PairK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s1, mkH, combineFamStk, Function.update]
    · cases b with
      | false => simp [s1, combineFamStk, emptyFamStk, Function.update]
      | true =>
        by_cases hk : k = M₂.tm.k₀
        · subst k; simp [s1, mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
        · have hne : (Sum.inr ⟨true, k⟩ : FamK PairK subs) ≠ .inr ⟨true, M₂.tm.k₀⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  -- 3. run M₂
  have r3 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (runFamilyProg subs true) s2 (2 * M₂.timeOf a + 2) 0 S s3 := by
    have hr := runFamilyProg_spec (K := PairK) (Γ := pairΓ) (σ := Pairσ)
      subs true PairK.kIn PairK.kOut (fun _ => prog) none (mkH [] la.reverse [] []) hM2 hsp2
    rw [hwsHost] at hr
    exact hr.mono le_rfl le_rfl (by simp; omega)
  -- 4. M₂.k₁ -> kTmp
  have r4 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨true, M₂.tm.k₁⟩) (.inl PairK.kTmp) M₂.outputAlphabet slM2Out)
      s3 (2 * lc.length + 2) 0 S s4 := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inr ⟨true, M₂.tm.k₁⟩) (.inl PairK.kTmp) Sum.inr_ne_inl M₂.outputAlphabet slM2Out s3
    have hlen : (s3.stk (.inr ⟨true, M₂.tm.k₁⟩)).length = lc.length := by
      change ((Function.update (emptyFamStk subs) true (haltList M₂.tm (lc.map M₂.outputAlphabet.invFun)).stk) true M₂.tm.k₁).length = _
      simp [haltList]
    have hcond : ((Sum.inr ⟨true, M₂.tm.k₁⟩ : FamK PairK subs) ≠ .inl PairK.kIn ∧
        (Sum.inr ⟨true, M₂.tm.k₁⟩ : FamK PairK subs) ≠ .inl PairK.kOut) ∨
        (Sum.inl PairK.kTmp : FamK PairK subs) = .inl PairK.kIn ∨
        (Sum.inl PairK.kTmp : FamK PairK subs) = .inl PairK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s3, mkH, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
    · cases b with
      | false => simp [s3, combineFamStk, emptyFamStk, Function.update]
      | true =>
        by_cases hk : k = M₂.tm.k₁
        · subst k; simp [combineFamStk, emptyFamStk, Function.update]
        · have hne : (Sum.inr ⟨true, k⟩ : FamK PairK subs) ≠ .inr ⟨true, M₂.tm.k₁⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  -- 5. kTmp -> kOut
  have r5 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl PairK.kTmp) (.inl PairK.kOut) _root_.id slTmp)
      s4 (2 * lc.length + 2) 0 S s5 := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inl PairK.kTmp) (.inl PairK.kOut) (by simp) _root_.id slTmp s4
    have hlen : (s4.stk (.inl PairK.kTmp)).length = lc.length := by simp [s4, combineFamStk, mkH]
    simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s4, mkH, combineFamStk, Function.update]
    · simp [s4, combineFamStk, Function.update]
  -- 6. pushSepAct (`[true, false]`) onto kOut
  have r6 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (.act pushSepAct) s5 1 0 S s6 := by
    have hrun : pushSepAct.run s5 = s6 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s5, mkH, combineFamStk, Function.update]
      · simp [s5, combineFamStk, Function.update]
    rw [← hrun]
    refine RunsWithin.act_le pushSepAct s5 r5.end_le_space ?_
    rw [hrun, storeWorkSpace_combineFam, totalFamSpace_empty, hwsHost]; simp; omega
  -- 7. kSave -> M₁.k₀
  have r7 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl PairK.kSave) (.inr ⟨false, M₁.tm.k₀⟩) M₁.inputAlphabet.invFun slSave)
      s6 (2 * la.length + 2) 0 S s7 := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inl PairK.kSave) (.inr ⟨false, M₁.tm.k₀⟩) Sum.inl_ne_inr M₁.inputAlphabet.invFun slSave s6
    have hlen : (s6.stk (.inl PairK.kSave)).length = la.length := by simp [s6, combineFamStk, mkH]
    have hcond : ((Sum.inl PairK.kSave : FamK PairK subs) ≠ .inl PairK.kIn ∧
        (Sum.inl PairK.kSave : FamK PairK subs) ≠ .inl PairK.kOut) ∨
        (Sum.inr ⟨false, M₁.tm.k₀⟩ : FamK PairK subs) = .inl PairK.kIn ∨
        (Sum.inr ⟨false, M₁.tm.k₀⟩ : FamK PairK subs) = .inl PairK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r6.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s6, mkH, combineFamStk, Function.update]
    · cases b with
      | true => simp [s6, combineFamStk, emptyFamStk, Function.update]
      | false =>
        by_cases hk : k = M₁.tm.k₀
        · subst k; simp [s6, mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
        · have hne : (Sum.inr ⟨false, k⟩ : FamK PairK subs) ≠ .inr ⟨false, M₁.tm.k₀⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s6, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  -- 8. run M₁
  have r8 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (runFamilyProg subs false) s7 (2 * M₁.timeOf a + 2) 0 S s8 := by
    have hr := runFamilyProg_spec (K := PairK) (Γ := pairΓ) (σ := Pairσ)
      subs false PairK.kIn PairK.kOut (fun _ => prog) none (mkH [] [] [] ([true, false] ++ lc)) hM1 hsp1
    rw [hwsHost] at hr; exact hr.mono le_rfl le_rfl (by simp; omega)
  -- 9. M₁.k₁ -> kTmp
  have r9 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨false, M₁.tm.k₁⟩) (.inl PairK.kTmp) M₁.outputAlphabet slM1Out)
      s8 (2 * lb.length + 2) 0 S s9 := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inr ⟨false, M₁.tm.k₁⟩) (.inl PairK.kTmp) Sum.inr_ne_inl M₁.outputAlphabet slM1Out s8
    have hlen : (s8.stk (.inr ⟨false, M₁.tm.k₁⟩)).length = lb.length := by
      change ((Function.update (emptyFamStk subs) false (haltList M₁.tm (lb.map M₁.outputAlphabet.invFun)).stk) false M₁.tm.k₁).length = _
      simp [haltList]
    have hcond : ((Sum.inr ⟨false, M₁.tm.k₁⟩ : FamK PairK subs) ≠ .inl PairK.kIn ∧
        (Sum.inr ⟨false, M₁.tm.k₁⟩ : FamK PairK subs) ≠ .inl PairK.kOut) ∨
        (Sum.inl PairK.kTmp : FamK PairK subs) = .inl PairK.kIn ∨
        (Sum.inl PairK.kTmp : FamK PairK subs) = .inl PairK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r8.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s8, mkH, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
    · cases b with
      | true => simp [s8, combineFamStk, emptyFamStk, Function.update]
      | false =>
        by_cases hk : k = M₁.tm.k₁
        · subst k; simp [combineFamStk, emptyFamStk, Function.update]
        · have hne : (Sum.inr ⟨false, k⟩ : FamK PairK subs) ≠ .inr ⟨false, M₁.tm.k₁⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s8, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  -- 10. doublePrependProg kTmp -> kOut
  have r10 : RunsWithin (.inl PairK.kIn) (.inl PairK.kOut) (fun _ => prog)
      (doublePrependProg (.inl PairK.kTmp) (.inl PairK.kOut) rfl rfl slBoolFam)
      s9 (2 * lb.length + 2) 0 S s10 := by
    have hcast_id : (cast (Eq.symm (rfl : FamΓ pairΓ subs (.inl PairK.kTmp) = Bool))) = _root_.id :=
      funext fun _ => rfl
    have hcast_id2 : (cast (Eq.symm (rfl : FamΓ pairΓ subs (.inl PairK.kOut) = Bool))) = _root_.id :=
      funext fun _ => rfl
    have hr := doublePrependProg_spec (k₀ := .inl PairK.kIn) (k₁ := .inl PairK.kOut) (body := fun _ => prog)
      (.inl PairK.kTmp) (.inl PairK.kOut) (by simp) rfl rfl slBoolFam s9 lb
      (by simp [s9, combineFamStk, mkH, hcast_id])
    simp only [or_true, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r9.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s9, mkH, combineFamStk, Function.update, hcast_id2, List.append_assoc]
    · simp [s9, combineFamStk, Function.update]
  rw [hs0, ← hs10]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))).mono
    (by omega) (by simp) (by simp)

/-! ### Combinator 9: Tight-Space Conditional (`TM2Spec.cond`) -/

private inductive CondK | kIn | kSave | kTmp | kOut deriving DecidableEq
private instance : Fintype CondK where
  elems := {.kIn, .kSave, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def condΓ : CondK → Type := fun _ => Bool

private abbrev Condσ := Option Bool × Bool

private def condSl : Slot Condσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- **Tight-Space Conditional (`TM2Spec.cond`):**
Computes `a ↦ if p a then f a else g a` with `max`-based peak space reuse! -/
noncomputable def TM2Spec.cond {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p)
    (M_t : TM2Spec ea eb f)
    (M_f : TM2Spec ea eb g) :
    TM2Spec ea eb (fun a => if p a then f a else g a) := by
  let subs : Fin 3 → FinTM2 := fun i => match i with | 0 => M_test.tm | 1 => M_t.tm | 2 => M_f.tm
  letI : Inhabited (FamΓ condΓ subs (.inl .kSave)) := ⟨false⟩
  letI : Inhabited (FamΓ condΓ subs (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ condΓ subs (.inl .kOut)) := ⟨false⟩
  letI : Inhabited (FamΓ condΓ subs (.inr ⟨0, M_test.tm.k₀⟩)) := ⟨M_test.inputAlphabet.symm false⟩
  letI : Inhabited (FamΓ condΓ subs (.inr ⟨1, M_t.tm.k₀⟩)) := ⟨M_t.inputAlphabet.symm false⟩
  letI : Inhabited (FamΓ condΓ subs (.inr ⟨2, M_f.tm.k₀⟩)) := ⟨M_f.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ Condσ subs) (FamΓ condΓ subs (.inl .kIn)) := condSl.liftFamEquiv (Equiv.refl Bool)
  let slSave : Slot (Famσ Condσ subs) (FamΓ condΓ subs (.inl .kSave)) := condSl.liftFamEquiv (Equiv.refl Bool)
  let slTmp : Slot (Famσ Condσ subs) (FamΓ condΓ subs (.inl .kTmp)) := condSl.liftFamEquiv (Equiv.refl Bool)
  let slTOut : Slot (Famσ Condσ subs) (FamΓ condΓ subs (.inr ⟨1, M_t.tm.k₁⟩)) :=
    condSl.liftFamEquiv M_t.outputAlphabet
  let slFOut : Slot (Famσ Condσ subs) (FamΓ condΓ subs (.inr ⟨2, M_f.tm.k₁⟩)) :=
    condSl.liftFamEquiv M_f.outputAlphabet
  let popCondAct : Action (FamΓ condΓ subs) (Famσ Condσ subs) :=
    .pop (.inr ⟨0, M_test.tm.k₁⟩)
      (fun v o => ((none, match o with | some x => M_test.outputAlphabet x | none => false), v.2))
      .done
  let resetFlagAct : Action (FamΓ condΓ subs) (Famσ Condσ subs) :=
    .load (fun v => ((none, false), v.2)) .done
  let prog : Prog Unit (FamΓ condΓ subs) (Famσ Condσ subs) :=
    .seq (dupMapStackProg (.inl CondK.kIn) (.inl CondK.kSave) (.inl CondK.kTmp) _root_.id _root_.id slIn)
    (.seq (transferMapStackProg (.inl CondK.kTmp) (.inr ⟨0, M_test.tm.k₀⟩) M_test.inputAlphabet.invFun slTmp)
    (.seq (runFamilyProg subs 0)
    (.seq (.act popCondAct)
    (.seq
      (.cond (fun v => v.1.2)
        (.seq (transferMapStackProg (.inl CondK.kSave) (.inr ⟨1, M_t.tm.k₀⟩) M_t.inputAlphabet.invFun slSave)
        (.seq (runFamilyProg subs 1)
        (.seq (transferMapStackProg (.inr ⟨1, M_t.tm.k₁⟩) (.inl CondK.kTmp) M_t.outputAlphabet slTOut)
              (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp))))
        (.seq (transferMapStackProg (.inl CondK.kSave) (.inr ⟨2, M_f.tm.k₀⟩) M_f.inputAlphabet.invFun slSave)
        (.seq (runFamilyProg subs 2)
        (.seq (transferMapStackProg (.inr ⟨2, M_f.tm.k₁⟩) (.inl CondK.kTmp) M_f.outputAlphabet slFOut)
              (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp)))))
      (.act resetFlagAct)))))
  refine TM2Spec.of_stackProg
    (K := FamK CondK subs) (Γ := FamΓ condΓ subs) (σ := Famσ Condσ subs) (P := Unit)
    ea eb (fun a => if p a then f a else g a) (.inl .kIn) (.inl .kOut) ((none, false), none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨dupMapStackProg_noPush _ _ _ _ (by simp) (by simp) _ _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush subs 0 CondK.kIn,
      ⟨trivial,
      ⟨⟨⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         ⟨runFamilyProg_noPush subs 1 CondK.kIn,
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
           transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         ⟨runFamilyProg_noPush subs 2 CondK.kIn,
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
           transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩,
       trivial⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨dupMapStackProg_noPop _ _ _ _ (by simp) _ _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop subs 0 CondK.kOut,
      ⟨⟨Sum.inr_ne_inl, trivial⟩,
      ⟨⟨⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         ⟨runFamilyProg_noPop subs 1 CondK.kOut,
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
           transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         ⟨runFamilyProg_noPop subs 2 CondK.kOut,
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
           transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩,
       trivial⟩⟩⟩⟩⟩)
    (fun a => 2 * M_test.timeOf a + 2 * (if p a then M_t.timeOf a else M_f.timeOf a) +
      6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 18)
    0
    (fun a => max (M_test.spaceOf a + (ea a).length)
      (max (if p a then M_t.spaceOf a else M_f.spaceOf a)
        (max (2 * (ea a).length) (eb (if p a then f a else g a)).length)))
    (fun a => ?_)
  let _ := M_test.tm.kDecidableEq; let _ := M_test.tm.kFin
  let _ := M_t.tm.kDecidableEq; let _ := M_t.tm.kFin
  let _ := M_f.tm.kDecidableEq; let _ := M_f.tm.kFin
  set la := ea a
  set lb := eb (if p a then f a else g a)
  rcases M_test.runs a with ⟨hTest, hspTest⟩
  set S : ℕ := max (M_test.spaceOf a + la.length)
    (max (if p a then M_t.spaceOf a else M_f.spaceOf a) (max (2 * la.length) lb.length))
  have hfilt : (Finset.univ.filter (fun k : CondK => k ≠ CondK.kIn ∧ k ≠ CondK.kOut)) = {.kSave, .kTmp} := by
    ext k; cases k <;> simp
  have hwsHost : ∀ (v : Condσ) (sIn sSave sTmp sOut : List Bool),
      storeWorkSpace CondK.kIn CondK.kOut
        (⟨v, fun k => match k with | .kIn => sIn | .kSave => sSave | .kTmp => sTmp | .kOut => sOut⟩ : Store condΓ Condσ) =
        sSave.length + sTmp.length := by
    intro v sIn sSave sTmp sOut; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]
  let mkH : List Bool → List Bool → List Bool → List Bool → ∀ k : CondK, List (condΓ k) :=
    fun sIn sSave sTmp sOut k => match k with | .kIn => sIn | .kSave => sSave | .kTmp => sTmp | .kOut => sOut
  let s0 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH la [] [] []) (emptyFamStk subs)⟩
  let s1 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] la.reverse la.reverse []) (emptyFamStk subs)⟩
  let s2 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] la.reverse [] []) (Function.update (emptyFamStk subs) 0 (initList M_test.tm (la.map M_test.inputAlphabet.invFun)).stk)⟩
  let s3 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] la.reverse [] []) (Function.update (emptyFamStk subs) 0 (haltList M_test.tm ([p a].map M_test.outputAlphabet.invFun)).stk)⟩
  let s4 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, p a), none), combineFamStk subs (mkH [] la.reverse [] []) (emptyFamStk subs)⟩
  let s5 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, p a), none), combineFamStk subs (mkH [] [] [] lb) (emptyFamStk subs)⟩
  let s6 : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] [] [] lb) (emptyFamStk subs)⟩
  have hs0 : initStore (.inl CondK.kIn) (((none, false), none) : Famσ Condσ subs) (la.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨i, k⟩
    · cases k <;> simp [mkH, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have hs6 : s6 = haltStore (.inl CondK.kOut) (((none, false), none) : Famσ Condσ subs) (lb.map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨i, k⟩
    · cases k <;> simp [mkH, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have r1 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (dupMapStackProg (.inl CondK.kIn) (.inl CondK.kSave) (.inl CondK.kTmp) _root_.id _root_.id slIn)
      s0 (2 * la.length + 2) 0 S s1 := by
    have hr := dupMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
      (.inl CondK.kIn) (.inl CondK.kSave) (.inl CondK.kTmp) (by simp) (by simp) (by simp) _root_.id _root_.id slIn s0
    have hws0 : storeWorkSpace (.inl CondK.kIn) (.inl CondK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsHost]; simp
    have hlen : (s0.stk (.inl CondK.kIn)).length = la.length := rfl
    rw [hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨i, k⟩
    · cases k <;> simp [s0, mkH, combineFamStk, Function.update]
    · simp [s0, combineFamStk, Function.update]
  have r2 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl CondK.kTmp) (.inr ⟨0, M_test.tm.k₀⟩) M_test.inputAlphabet.invFun slTmp)
      s1 (2 * la.length + 2) 0 S s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
      (.inl CondK.kTmp) (.inr ⟨0, M_test.tm.k₀⟩) Sum.inl_ne_inr M_test.inputAlphabet.invFun slTmp s1
    have hlen : (s1.stk (.inl CondK.kTmp)).length = la.length := by simp [s1, combineFamStk, mkH]
    have hcond : ((Sum.inl CondK.kTmp : FamK CondK subs) ≠ .inl CondK.kIn ∧
        (Sum.inl CondK.kTmp : FamK CondK subs) ≠ .inl CondK.kOut) ∨
        (Sum.inr ⟨0, M_test.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kIn ∨
        (Sum.inr ⟨0, M_test.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨i, k⟩
    · cases k <;> simp [s1, mkH, combineFamStk, Function.update]
    · fin_cases i
      · by_cases hk : k = M_test.tm.k₀
        · subst k; simp [s1, mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
        · have hne : (Sum.inr ⟨0, k⟩ : FamK CondK subs) ≠ .inr ⟨0, M_test.tm.k₀⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      · simp [s1, combineFamStk, emptyFamStk, Function.update]
      · simp [s1, combineFamStk, emptyFamStk, Function.update]
  have r3 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (runFamilyProg subs 0) s2 (2 * M_test.timeOf a + 2) 0 S s3 := by
    have hr := runFamilyProg_spec (K := CondK) (Γ := condΓ) (σ := Condσ)
      subs 0 CondK.kIn CondK.kOut (fun _ => prog) (none, false) (mkH [] la.reverse [] []) hTest hspTest
    rw [hwsHost] at hr; exact hr.mono le_rfl le_rfl (by simp; omega)
  have r4 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (.act popCondAct) s3 1 0 S s4 := by
    have hpop : popCondAct.run s3 = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
      · simp [s3, combineFamStk, haltList, Equiv.invFun_as_coe]
      · funext j; rcases j with k | ⟨i, k⟩
        · simp [s3, combineFamStk, Function.update]
        · fin_cases i
          · by_cases hk : k = M_test.tm.k₁
            · subst k; simp [s3, combineFamStk, emptyFamStk, haltList, Function.update]
            · have hne : (Sum.inr ⟨0, k⟩ : FamK CondK subs) ≠ .inr ⟨0, M_test.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
          · simp [s3, combineFamStk, emptyFamStk, Function.update]
          · simp [s3, combineFamStk, emptyFamStk, Function.update]
    rw [← hpop]
    exact RunsWithin.act_le popCondAct s3 r3.end_le_space
      (by rw [hpop, storeWorkSpace_combineFam, totalFamSpace_empty, hwsHost]; simp; omega)
  -- Branch on `p a`
  have r5 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (.cond (fun v => v.1.2)
        (.seq (transferMapStackProg (.inl CondK.kSave) (.inr ⟨1, M_t.tm.k₀⟩) M_t.inputAlphabet.invFun slSave)
        (.seq (runFamilyProg subs 1)
        (.seq (transferMapStackProg (.inr ⟨1, M_t.tm.k₁⟩) (.inl CondK.kTmp) M_t.outputAlphabet slTOut)
              (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp))))
        (.seq (transferMapStackProg (.inl CondK.kSave) (.inr ⟨2, M_f.tm.k₀⟩) M_f.inputAlphabet.invFun slSave)
        (.seq (runFamilyProg subs 2)
        (.seq (transferMapStackProg (.inr ⟨2, M_f.tm.k₁⟩) (.inl CondK.kTmp) M_f.outputAlphabet slFOut)
              (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp)))))
      s4 (2 * (if p a then M_t.timeOf a else M_f.timeOf a) + 2 * la.length + 4 * lb.length + 9) 0 S s5 := by
    cases hpa : p a with
    | true =>
      have hlb : lb = eb (f a) := by simp [lb, hpa]
      rcases M_t.runs a with ⟨hMt, hspMt⟩
      let s4a : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, true), none), combineFamStk subs (mkH [] [] [] []) (Function.update (emptyFamStk subs) 1 (initList M_t.tm (la.map M_t.inputAlphabet.invFun)).stk)⟩
      let s4b : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, true), none), combineFamStk subs (mkH [] [] [] []) (Function.update (emptyFamStk subs) 1 (haltList M_t.tm (lb.map M_t.outputAlphabet.invFun)).stk)⟩
      let s4c : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, true), none), combineFamStk subs (mkH [] [] lb.reverse []) (emptyFamStk subs)⟩
      have s4eq : s4 = ⟨((none, true), none), combineFamStk subs (mkH [] la.reverse [] []) (emptyFamStk subs)⟩ := by simp [s4, hpa]
      have s5eq : s5 = ⟨((none, true), none), combineFamStk subs (mkH [] [] [] lb) (emptyFamStk subs)⟩ := by simp [s5, hpa]
      have b1 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl CondK.kSave) (.inr ⟨1, M_t.tm.k₀⟩) M_t.inputAlphabet.invFun slSave)
          s4 (2 * la.length + 2) 0 S s4a := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inl CondK.kSave) (.inr ⟨1, M_t.tm.k₀⟩) Sum.inl_ne_inr M_t.inputAlphabet.invFun slSave s4
        have hlen : (s4.stk (.inl CondK.kSave)).length = la.length := by simp [s4, combineFamStk, mkH]
        have hcond : ((Sum.inl CondK.kSave : FamK CondK subs) ≠ .inl CondK.kIn ∧
            (Sum.inl CondK.kSave : FamK CondK subs) ≠ .inl CondK.kOut) ∨
            (Sum.inr ⟨1, M_t.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kIn ∨
            (Sum.inr ⟨1, M_t.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨by simp [s4, hpa, slSave, condSl, Slot.liftFamEquiv], ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4, mkH, combineFamStk, Function.update]
        · fin_cases i
          · simp [s4, combineFamStk, emptyFamStk, Function.update]
          · by_cases hk : k = M_t.tm.k₀
            · subst k; simp [s4, mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
            · have hne : (Sum.inr ⟨1, k⟩ : FamK CondK subs) ≠ .inr ⟨1, M_t.tm.k₀⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s4, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
          · simp [s4, combineFamStk, emptyFamStk, Function.update]
      have b2 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (runFamilyProg subs 1) s4a (2 * M_t.timeOf a + 2) 0 S s4b := by
        have hr := runFamilyProg_spec (K := CondK) (Γ := condΓ) (σ := Condσ)
          subs 1 CondK.kIn CondK.kOut (fun _ => prog) (none, true) (mkH [] [] [] []) hMt hspMt
        rw [hwsHost] at hr; simp only [List.length_nil, add_zero, zero_add] at hr
        have hS_t : M_t.spaceOf a ≤ S := by dsimp only [S]; rw [hpa]; simp
        simpa [s4a, s4b, hlb] using hr.mono le_rfl le_rfl hS_t
      have b3 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨1, M_t.tm.k₁⟩) (.inl CondK.kTmp) M_t.outputAlphabet slTOut)
          s4b (2 * lb.length + 2) 0 S s4c := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inr ⟨1, M_t.tm.k₁⟩) (.inl CondK.kTmp) Sum.inr_ne_inl M_t.outputAlphabet slTOut s4b
        have hlen : (s4b.stk (.inr ⟨1, M_t.tm.k₁⟩)).length = lb.length := by
          change ((Function.update (emptyFamStk subs) 1 (haltList M_t.tm (lb.map M_t.outputAlphabet.invFun)).stk) 1 M_t.tm.k₁).length = _
          simp [haltList]
        have hcond : ((Sum.inr ⟨1, M_t.tm.k₁⟩ : FamK CondK subs) ≠ .inl CondK.kIn ∧
            (Sum.inr ⟨1, M_t.tm.k₁⟩ : FamK CondK subs) ≠ .inl CondK.kOut) ∨
            (Sum.inl CondK.kTmp : FamK CondK subs) = .inl CondK.kIn ∨
            (Sum.inl CondK.kTmp : FamK CondK subs) = .inl CondK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl b2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4b, mkH, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
        · fin_cases i
          · simp [s4b, combineFamStk, emptyFamStk, Function.update]
          · by_cases hk : k = M_t.tm.k₁
            · subst k; simp [combineFamStk, emptyFamStk, Function.update]
            · have hne : (Sum.inr ⟨1, k⟩ : FamK CondK subs) ≠ .inr ⟨1, M_t.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s4b, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
          · simp [s4b, combineFamStk, emptyFamStk, Function.update]
      have b4 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp)
          s4c (2 * lb.length + 2) 0 S s5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inl CondK.kTmp) (.inl CondK.kOut) (by simp) _root_.id slTmp s4c
        have hlen : (s4c.stk (.inl CondK.kTmp)).length = lb.length := by simp [s4c, combineFamStk, mkH]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl b3.end_le_space) ((Store.mk.injEq ..).mpr ⟨by simp [s4c, hpa, slTmp, condSl, Slot.liftFamEquiv], ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4c, mkH, combineFamStk, Function.update]
        · simp [s4c, combineFamStk, Function.update]
      exact (RunsWithin.cond_true (by simp [s4, hpa]) (b1.seq (b2.seq (b3.seq b4)))).mono
        (by simp; omega) (by simp) (by simp)
    | false =>
      have hlb : lb = eb (g a) := by simp [lb, hpa]
      rcases M_f.runs a with ⟨hMf, hspMf⟩
      let s4a : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] [] [] []) (Function.update (emptyFamStk subs) 2 (initList M_f.tm (la.map M_f.inputAlphabet.invFun)).stk)⟩
      let s4b : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] [] [] []) (Function.update (emptyFamStk subs) 2 (haltList M_f.tm (lb.map M_f.outputAlphabet.invFun)).stk)⟩
      let s4c : Store (FamΓ condΓ subs) (Famσ Condσ subs) := ⟨((none, false), none), combineFamStk subs (mkH [] [] lb.reverse []) (emptyFamStk subs)⟩
      have b1 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl CondK.kSave) (.inr ⟨2, M_f.tm.k₀⟩) M_f.inputAlphabet.invFun slSave)
          s4 (2 * la.length + 2) 0 S s4a := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inl CondK.kSave) (.inr ⟨2, M_f.tm.k₀⟩) Sum.inl_ne_inr M_f.inputAlphabet.invFun slSave s4
        have hlen : (s4.stk (.inl CondK.kSave)).length = la.length := by simp [s4, combineFamStk, mkH]
        have hcond : ((Sum.inl CondK.kSave : FamK CondK subs) ≠ .inl CondK.kIn ∧
            (Sum.inl CondK.kSave : FamK CondK subs) ≠ .inl CondK.kOut) ∨
            (Sum.inr ⟨2, M_f.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kIn ∨
            (Sum.inr ⟨2, M_f.tm.k₀⟩ : FamK CondK subs) = .inl CondK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨by simp [s4, hpa, slSave, condSl, Slot.liftFamEquiv], ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4, mkH, combineFamStk, Function.update]
        · fin_cases i
          · simp [s4, combineFamStk, emptyFamStk, Function.update]
          · simp [s4, combineFamStk, emptyFamStk, Function.update]
          · by_cases hk : k = M_f.tm.k₀
            · subst k; simp [s4, mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
            · have hne : (Sum.inr ⟨2, k⟩ : FamK CondK subs) ≠ .inr ⟨2, M_f.tm.k₀⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s4, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      have b2 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (runFamilyProg subs 2) s4a (2 * M_f.timeOf a + 2) 0 S s4b := by
        have hr := runFamilyProg_spec (K := CondK) (Γ := condΓ) (σ := Condσ)
          subs 2 CondK.kIn CondK.kOut (fun _ => prog) (none, false) (mkH [] [] [] []) hMf hspMf
        rw [hwsHost] at hr; simp only [List.length_nil, add_zero, zero_add] at hr
        have hS_f : M_f.spaceOf a ≤ S := by dsimp only [S]; rw [hpa]; simp
        simpa [s4a, s4b, hlb] using hr.mono le_rfl le_rfl hS_f
      have b3 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨2, M_f.tm.k₁⟩) (.inl CondK.kTmp) M_f.outputAlphabet slFOut)
          s4b (2 * lb.length + 2) 0 S s4c := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inr ⟨2, M_f.tm.k₁⟩) (.inl CondK.kTmp) Sum.inr_ne_inl M_f.outputAlphabet slFOut s4b
        have hlen : (s4b.stk (.inr ⟨2, M_f.tm.k₁⟩)).length = lb.length := by
          change ((Function.update (emptyFamStk subs) 2 (haltList M_f.tm (lb.map M_f.outputAlphabet.invFun)).stk) 2 M_f.tm.k₁).length = _
          simp [haltList]
        have hcond : ((Sum.inr ⟨2, M_f.tm.k₁⟩ : FamK CondK subs) ≠ .inl CondK.kIn ∧
            (Sum.inr ⟨2, M_f.tm.k₁⟩ : FamK CondK subs) ≠ .inl CondK.kOut) ∨
            (Sum.inl CondK.kTmp : FamK CondK subs) = .inl CondK.kIn ∨
            (Sum.inl CondK.kTmp : FamK CondK subs) = .inl CondK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl b2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4b, mkH, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
        · fin_cases i
          · simp [s4b, combineFamStk, emptyFamStk, Function.update]
          · simp [s4b, combineFamStk, emptyFamStk, Function.update]
          · by_cases hk : k = M_f.tm.k₁
            · subst k; simp [combineFamStk, emptyFamStk, Function.update]
            · have hne : (Sum.inr ⟨2, k⟩ : FamK CondK subs) ≠ .inr ⟨2, M_f.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [s4b, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have b4 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl CondK.kTmp) (.inl CondK.kOut) _root_.id slTmp)
          s4c (2 * lb.length + 2) 0 S s5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl CondK.kIn) (k₁ := .inl CondK.kOut) (body := fun _ => prog)
          (.inl CondK.kTmp) (.inl CondK.kOut) (by simp) _root_.id slTmp s4c
        have hlen : (s4c.stk (.inl CondK.kTmp)).length = lb.length := by simp [s4c, combineFamStk, mkH]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl b3.end_le_space) ((Store.mk.injEq ..).mpr ⟨by simp [s4c, hpa, slTmp, condSl, Slot.liftFamEquiv], ?_⟩)
        funext j; rcases j with k | ⟨i, k⟩
        · cases k <;> simp [s4c, mkH, combineFamStk, Function.update]
        · simp [s4c, combineFamStk, Function.update]
      exact (RunsWithin.cond_false (by simp [s4, hpa]) (b1.seq (b2.seq (b3.seq b4)))).mono
        (by simp; omega) (by simp) (by simp)
  have r6 : RunsWithin (.inl CondK.kIn) (.inl CondK.kOut) (fun _ => prog)
      (.act resetFlagAct) s5 1 0 S s6 :=
    RunsWithin.act_le resetFlagAct s5 r5.end_le_space r5.end_le_space
  rw [hs0, ← hs6]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).mono (by omega) (by simp) (by simp)

/-! ### Fast-Mul Bridge into Uniform `pairBitEnc` -/

private inductive BridgeK | kIn | kTmp1 | kTmp2 | kOut deriving DecidableEq
private instance : Fintype BridgeK where
  elems := {.kIn, .kTmp1, .kTmp2, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def bridgeΓ : BridgeK → Type
  | .kIn => Bool
  | .kTmp1 => Bool
  | .kTmp2 => Bool
  | .kOut => Bool ⊕ Bool

private abbrev Bridgeσ := Option Bool × Bool × Bool

private def bridgeSl : Slot Bridgeσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def bridgePopPair : Action bridgeΓ Bridgeσ :=
  .pop .kIn (fun v o => (v.1, v.2.1, o.getD true))
    (.pop .kIn (fun v o => (o, !v.2.2, v.2.2))
      (.branch (fun v => v.2.1)
        (.push .kTmp1 (fun v => v.1.getD false) (.load (fun _ => (none, true, false)) .done))
        (.load (fun _ => (none, false, false)) .done)))

/-- Linear-time adapter converting `pairBitEnc encodingNatBool.encode encodingNatBool.encode` into
`pairEnc` (`Bool ⊕ Bool`), ready to compose with any `MulInTime κ` machine! -/
noncomputable def TM2Spec.pairBitToProd :
    TM2Spec (pairBitEnc encodingNatBool.encode encodingNatBool.encode) pairEnc _root_.id := by
  let prog : Prog Unit bridgeΓ Bridgeσ :=
    .seq (.act (.load (fun _ => (none, true, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act bridgePopPair))
    (.seq (transferMapStackProg BridgeK.kIn BridgeK.kTmp2 _root_.id bridgeSl)
    (.seq (transferMapStackProg BridgeK.kTmp2 BridgeK.kOut Sum.inr bridgeSl)
          (transferMapStackProg BridgeK.kTmp1 BridgeK.kOut Sum.inl bridgeSl))))
  refine TM2Spec.of_stackProg (K := BridgeK) (Γ := bridgeΓ) (σ := Bridgeσ) (P := Unit)
    (pairBitEnc encodingNatBool.encode encodingNatBool.encode) pairEnc _root_.id
    .kIn .kOut (none, false, false) (Equiv.refl Bool) (Equiv.refl (Bool ⊕ Bool))
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun p => 4 * (encodingNatBool.encode p.1).length + 4 * (encodingNatBool.encode p.2).length + 10)
    0
    (fun p => (encodingNatBool.encode p.1).length + (encodingNatBool.encode p.2).length)
    (fun p => ?_)
  set l1 := encodingNatBool.encode p.1; set l2 := encodingNatBool.encode p.2
  have hfilt : (Finset.univ.filter (fun k : BridgeK => k ≠ BridgeK.kIn ∧ k ≠ BridgeK.kOut)) = {.kTmp1, .kTmp2} := by
    ext k; cases k <;> simp
  have hws : ∀ (v : Bridgeσ) (sIn s1 s2 : List Bool) (sOut : List (Bool ⊕ Bool)),
      storeWorkSpace BridgeK.kIn BridgeK.kOut
        (⟨v, fun k => match k with | .kIn => sIn | .kTmp1 => s1 | .kTmp2 => s2 | .kOut => sOut⟩ : Store bridgeΓ Bridgeσ) =
        s1.length + s2.length := by
    intro v sIn s1 s2 sOut; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]
  -- Loop lemma for `bridgePopPair`
  have hloop : ∀ (xs acc : List Bool), xs.length + acc.length ≤ l1.length + l2.length →
      RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog)
        (.loop (fun v => v.2.1) (.act bridgePopPair))
        ⟨(none, true, false), fun k => match k with | .kIn => doubleBits xs ++ [true, false] ++ l2 | .kTmp1 => acc | .kTmp2 => [] | .kOut => []⟩
        (2 * xs.length + 3) 0 (l1.length + l2.length)
        ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp1 => xs.reverse ++ acc | .kTmp2 => [] | .kOut => []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB
      let stIn : Store bridgeΓ Bridgeσ := ⟨(none, true, false), fun k => match k with | .kIn => [true, false] ++ l2 | .kTmp1 => acc | .kTmp2 => [] | .kOut => []⟩
      let stOut : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp1 => acc | .kTmp2 => [] | .kOut => []⟩
      have hrun : bridgePopPair.run stIn = stOut := by
        dsimp only [bridgePopPair, Action.run, stIn]
        simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog) (.act bridgePopPair) stIn 1 0 (l1.length + l2.length) stOut := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [hws]; simp; omega) (by rw [hrun, hws]; simp; omega)
      have r2 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act bridgePopPair)) stOut 1 0 (l1.length + l2.length) stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [hws]; simp; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB
      let stIn : Store bridgeΓ Bridgeσ := ⟨(none, true, false), fun k => match k with | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ l2) | .kTmp1 => acc | .kTmp2 => [] | .kOut => []⟩
      let stNext : Store bridgeΓ Bridgeσ := ⟨(none, true, false), fun k => match k with | .kIn => doubleBits bs ++ [true, false] ++ l2 | .kTmp1 => b :: acc | .kTmp2 => [] | .kOut => []⟩
      have hrun : bridgePopPair.run stIn = stNext := by
        dsimp only [bridgePopPair, Action.run, stIn]
        simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog) (.act bridgePopPair) stIn 1 0 (l1.length + l2.length) stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [hws]; simp at hB ⊢; omega) (by rw [hrun, hws]; simp at hB ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp1 => [] | .kTmp2 => [] | .kOut => []⟩
  let s1 : Store bridgeΓ Bridgeσ := ⟨(none, true, false), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp1 => [] | .kTmp2 => [] | .kOut => []⟩
  let s2 : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => l2 | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => []⟩
  let s3 : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp1 => l1.reverse | .kTmp2 => l2.reverse | .kOut => []⟩
  let s4 : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => l2.map Sum.inr⟩
  let s5 : Store bridgeΓ Bridgeσ := ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => l1.map Sum.inl ++ l2.map Sum.inr⟩
  have hs0 : initStore BridgeK.kIn (none, false, false) ((pairBitEnc encodingNatBool.encode encodingNatBool.encode p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs5 : s5 = haltStore BridgeK.kOut (none, false, false) ((pairEnc p).map (Equiv.refl (Bool ⊕ Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairEnc, encodingProd, l1, l2]
  have r0 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog) (.act (.load (fun _ => (none, true, false)) .done))
      s0 1 0 (l1.length + l2.length) s1 :=
    RunsWithin.act_le _ s0 (by rw [hws]; simp) (by change storeWorkSpace BridgeK.kIn BridgeK.kOut s1 ≤ l1.length + l2.length; rw [hws]; simp)
  have r1 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act bridgePopPair))
      s1 (2 * l1.length + 3) 0 (l1.length + l2.length) s2 := by
    simpa [s1, s2] using hloop l1 [] (by simp)
  have r2 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog)
      (transferMapStackProg BridgeK.kIn BridgeK.kTmp2 _root_.id bridgeSl)
      s2 (2 * l2.length + 2) 0 (l1.length + l2.length) s3 := by
    have hr := transferMapStackProg_spec (k₀ := BridgeK.kIn) (k₁ := BridgeK.kOut) (body := fun _ => prog)
      BridgeK.kIn BridgeK.kTmp2 (by decide) _root_.id bridgeSl s2
    have hws2 : storeWorkSpace BridgeK.kIn BridgeK.kOut s2 = l1.length := by rw [hws]; simp
    have hlen2 : (s2.stk BridgeK.kIn).length = l2.length := rfl
    have hcond : ¬ ((BridgeK.kIn ≠ BridgeK.kIn ∧ BridgeK.kIn ≠ BridgeK.kOut) ∨ BridgeK.kTmp2 = BridgeK.kIn ∨ BridgeK.kTmp2 = BridgeK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog)
      (transferMapStackProg BridgeK.kTmp2 BridgeK.kOut Sum.inr bridgeSl)
      s3 (2 * l2.length + 2) 0 (l1.length + l2.length) s4 := by
    have hr := transferMapStackProg_spec (k₀ := BridgeK.kIn) (k₁ := BridgeK.kOut) (body := fun _ => prog)
      BridgeK.kTmp2 BridgeK.kOut (by decide) Sum.inr bridgeSl s3
    have hws3 : storeWorkSpace BridgeK.kIn BridgeK.kOut s3 = l1.length + l2.length := by rw [hws]; simp
    have hlen3 : (s3.stk BridgeK.kTmp2).length = l2.length := by simp [s3]
    simp only [or_true, ↓reduceIte, add_zero, hws3, hlen3] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update, List.map_reverse]
  have r4 : RunsWithin BridgeK.kIn BridgeK.kOut (fun _ => prog)
      (transferMapStackProg BridgeK.kTmp1 BridgeK.kOut Sum.inl bridgeSl)
      s4 (2 * l1.length + 2) 0 (l1.length + l2.length) s5 := by
    have hr := transferMapStackProg_spec (k₀ := BridgeK.kIn) (k₁ := BridgeK.kOut) (body := fun _ => prog)
      BridgeK.kTmp1 BridgeK.kOut (by decide) Sum.inl bridgeSl s4
    have hws4 : storeWorkSpace BridgeK.kIn BridgeK.kOut s4 = l1.length := by rw [hws]; simp
    have hlen4 : (s4.stk BridgeK.kTmp1).length = l1.length := by simp [s4]
    simp only [or_true, ↓reduceIte, add_zero, hws4, hlen4] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, Function.update, List.map_reverse]
  dsimp only [_root_.id]
  rw [hs0, ← hs5]
  exact (r0.seq (r1.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)

/-- Ready-to-compose fast integer multiplier over uniform `pairBitEnc`, built directly from ANY
black-box `M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p => p.1 * p.2)`! -/
noncomputable def TM2Spec.fastMulBit
    (M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc encodingNatBool.encode encodingNatBool.encode) encodingNatBool.encode
      (fun p : ℕ × ℕ => p.1 * p.2) :=
  TM2Spec.comp TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTime M)

end PrimeDirichletTM2.TM2
