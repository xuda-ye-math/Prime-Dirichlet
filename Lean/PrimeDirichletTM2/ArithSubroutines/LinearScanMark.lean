import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic

/-!
# Linear-Scan Binary-Decrement-Counter Stride Marker (`LinearScanMark`)

Implements Paper Algorithm 2's single-pass linear-scan binary-decrement-counter stride marker
(`Paper/main.tex` lines 221–234, 285–293) directly on `StackProg` / `FinTM2`:

- `markStrideMask (mask len offset step : ℕ) : ℕ`:
  Pure specification setting bits `offset, offset + step, ... < len` of `mask` to `1`
  (`markStrideMask_testBit`, `natEnc_length_markStrideMask_le`).
- `tmMarkStride : TM2Spec nat4Enc natEnc (fun x => markStrideMask x.1.1 x.1.2 x.2.1 x.2.2)`:
  Single left-to-right pass over the `len` bits of `mask` using an LSB-first canonical binary
  decrement counter reloaded from `step - 1` upon hitting `0`.
  - Exact amortized potential bound (`tmMarkStride_cost`): for `1 ≤ step`,
    `time ≤ 120000 * (len + |mask| + (len / step + 1) * (Nat.log 2 step + 1) + |offset| + 1)`,
    `space ≤ 15000 * (len + |mask| + |offset| + |step| + 1)`.
  - Linear `O(len + 1)` corollary (`tmMarkStride_linear_cost`) and segmented-sieve `O(S + 1)`
    pass corollary (`tmMarkStride_sieve_cost`).
- Also exports the generic `StackProg` binary-decrement & pair-unpacking gadgets
  (`Lsσ`, `lsSl`, `lsPopPairLoop_spec`, `lsDecLoop_spec`) for reuse by `LinearScanSieve`.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Pure Stride-Marking Specification & Reload Bound -/

/-- Single-pass LSB-first bit-list stride marker: processes `rem` bits of `l`, setting bit `j`
to `true` whenever the decrement counter `c` reaches `0` and reloading `c ← stepM1`. -/
def markStrideAux : List Bool → ℕ → ℕ → ℕ → List Bool
  | l, 0, _, _ => l
  | l, rem + 1, 0, stepM1 => true :: markStrideAux l.tail rem stepM1 stepM1
  | l, rem + 1, c + 1, stepM1 => l.head?.getD false :: markStrideAux l.tail rem c stepM1

private def markStridePrefix : List Bool → ℕ → ℕ → ℕ → List Bool
  | _, 0, _, _ => []
  | l, rem + 1, 0, stepM1 => true :: markStridePrefix l.tail rem stepM1 stepM1
  | l, rem + 1, c + 1, stepM1 => l.head?.getD false :: markStridePrefix l.tail rem c stepM1

private def strideEndCnt : ℕ → ℕ → ℕ → ℕ
  | 0, c, _ => c
  | rem + 1, 0, stepM1 => strideEndCnt rem stepM1 stepM1
  | rem + 1, c + 1, stepM1 => strideEndCnt rem c stepM1

private lemma markStridePrefix_append_drop (l : List Bool) (rem c stepM1 : ℕ) :
    markStridePrefix l rem c stepM1 ++ l.drop rem = markStrideAux l rem c stepM1 := by
  induction rem generalizing l c with
  | zero => simp [markStridePrefix, markStrideAux]
  | succ rem ih =>
    have hdt : l.drop (rem + 1) = l.tail.drop rem := by cases l <;> simp
    cases c <;> simp only [markStridePrefix, markStrideAux, List.cons_append, hdt, ih]

private lemma strideEndCnt_le (rem c stepM1 : ℕ) :
    strideEndCnt rem c stepM1 ≤ max c stepM1 := by
  induction rem generalizing c with
  | zero => exact le_max_left _ _
  | succ rem ih =>
    cases c with
    | zero => exact le_trans (ih stepM1) (by simp)
    | succ c => exact le_trans (ih c) (by omega)

/-- Pure natural-number stride-marking function: sets bits `offset, offset + step, ... < len`
of `mask` to `1` (identity when `step = 0`). -/
def markStrideMask (mask len offset step : ℕ) : ℕ :=
  if step = 0 then mask
  else bitsToNat (markStrideAux (natEnc mask) len offset (step - 1))

lemma bitsToNat_testBit_zero (l : List Bool) :
    (bitsToNat l).testBit 0 = l.head?.getD false := by
  cases l with
  | nil => simp
  | cons b t => cases b <;> simp [bitsToNat]

lemma bitsToNat_testBit_succ (l : List Bool) (j : ℕ) :
    (bitsToNat l).testBit (j + 1) = (bitsToNat l.tail).testBit j := by
  cases l with
  | nil => simp
  | cons b t =>
    simp only [bitsToNat_cons, List.tail_cons, Nat.testBit_succ]
    cases b with
    | false => simp
    | true =>
      have hdiv : (1 + 2 * bitsToNat t) / 2 = bitsToNat t := by omega
      simp [hdiv]

lemma markStrideAux_testBit (l : List Bool) (len c stepM1 j : ℕ) :
    (bitsToNat (markStrideAux l len c stepM1)).testBit j =
      if j < len ∧ c ≤ j ∧ (j - c) % (stepM1 + 1) = 0 then true
      else (bitsToNat l).testBit j := by
  induction len generalizing l c j with
  | zero => simp [markStrideAux]
  | succ len ih =>
    cases c with
    | zero =>
      cases j with
      | zero => simp [markStrideAux]
      | succ j =>
        rw [markStrideAux, bitsToNat_testBit_succ, List.tail_cons, ih, bitsToNat_testBit_succ]
        have hcond : (j < len ∧ stepM1 ≤ j ∧ (j - stepM1) % (stepM1 + 1) = 0) ↔
            (j + 1 < len + 1 ∧ 0 ≤ j + 1 ∧ (j + 1 - 0) % (stepM1 + 1) = 0) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; refine ⟨by omega, Nat.zero_le _, ?_⟩
            have heq : j + 1 = (j - stepM1) + (stepM1 + 1) := by omega
            simp only [Nat.sub_zero, heq, Nat.add_mod_right, h3]
          · rintro ⟨h1, _, h3⟩; simp only [Nat.sub_zero] at h3
            have hge : stepM1 ≤ j := by
              by_contra hlt; rw [Nat.mod_eq_of_lt (by omega : j + 1 < stepM1 + 1)] at h3; omega
            have heq : j + 1 = (j - stepM1) + (stepM1 + 1) := by omega
            rw [heq, Nat.add_mod_right] at h3; exact ⟨by omega, hge, h3⟩
        by_cases hc : j < len ∧ stepM1 ≤ j ∧ (j - stepM1) % (stepM1 + 1) = 0
        · simp only [hc, hcond.mp hc]
        · have hc' : ¬ (j + 1 < len + 1 ∧ 0 ≤ j + 1 ∧ (j + 1 - 0) % (stepM1 + 1) = 0) := fun h => hc (hcond.mpr h)
          simp only [hc, hc', ↓reduceIte]
    | succ c =>
      cases j with
      | zero =>
        rw [markStrideAux, bitsToNat_testBit_zero, List.head?_cons, Option.getD_some,
          bitsToNat_testBit_zero]
        simp
      | succ j =>
        rw [markStrideAux, bitsToNat_testBit_succ, List.tail_cons, ih, bitsToNat_testBit_succ]
        simp only [Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- Exact bit-level characterization of `markStrideMask`: for `1 ≤ step`, bit `j` is set to `true`
iff `j < len`, `offset ≤ j`, and `step ∣ (j - offset)` (or it was already `true` in `mask`). -/
theorem markStrideMask_testBit {mask len offset step : ℕ} (hstep : 1 ≤ step) (j : ℕ) :
    (markStrideMask mask len offset step).testBit j =
      if j < len ∧ offset ≤ j ∧ (j - offset) % step = 0 then true
      else mask.testBit j := by
  have hne : step ≠ 0 := by omega
  unfold markStrideMask
  simp only [hne, ↓reduceIte, markStrideAux_testBit, bitsToNat_natEnc]
  have hs : step - 1 + 1 = step := by omega
  rw [hs]

lemma markStrideAux_length (l : List Bool) (len c stepM1 : ℕ) :
    (markStrideAux l len c stepM1).length = max l.length len := by
  induction len generalizing l c with
  | zero => simp [markStrideAux]
  | succ len ih =>
    cases c <;> (simp only [markStrideAux, List.length_cons, ih]; cases l <;> simp)

lemma stripTrailingFalse_length_le (l : List Bool) : (stripTrailingFalse l).length ≤ l.length := by
  induction l with
  | nil => simp [stripTrailingFalse]
  | cons b t ih =>
    simp only [stripTrailingFalse, List.length_cons]
    cases hst : stripTrailingFalse t with
    | nil => cases b <;> simp
    | cons x xs => rw [hst, List.length_cons] at ih; simp only [List.length_cons]; omega

/-- Bit-length preservation: `(natEnc (markStrideMask mask len offset step)).length ≤ max |mask| len`. -/
theorem natEnc_length_markStrideMask_le (mask len offset step : ℕ) :
    (natEnc (markStrideMask mask len offset step)).length ≤ max (natEnc mask).length len := by
  unfold markStrideMask
  split_ifs
  · exact le_max_left _ _
  · rw [natEnc_bitsToNat]
    exact le_trans (stripTrailingFalse_length_le _) (by rw [markStrideAux_length])

/-- Exact number of counter reloads (`c = 0` hits) during `rem` steps of `markStrideAux`. -/
def strideReloads : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | rem + 1, 0, stepM1 => 1 + strideReloads rem stepM1 stepM1
  | rem + 1, c + 1, stepM1 => strideReloads rem c stepM1

lemma strideReloads_exact_le (rem c stepM1 : ℕ) :
    strideReloads rem c stepM1 ≤ if rem ≤ c then 0 else (rem - c - 1) / (stepM1 + 1) + 1 := by
  induction rem generalizing c with
  | zero => simp [strideReloads]
  | succ rem ih =>
    cases c with
    | zero =>
      simp only [strideReloads, Nat.sub_zero, Nat.add_sub_cancel]
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have h := ih stepM1
      by_cases hle : rem ≤ stepM1
      · simp only [hle, ↓reduceIte] at h
        have := Nat.zero_le (rem / (stepM1 + 1)); omega
      · simp only [hle, ↓reduceIte] at h
        have hdiv : (rem - stepM1 - 1) / (stepM1 + 1) + 1 = rem / (stepM1 + 1) := by
          have h1 : rem = (rem - (stepM1 + 1)) + (stepM1 + 1) := by omega
          have h2 : rem - stepM1 - 1 = rem - (stepM1 + 1) := by omega
          conv_rhs => rw [h1, Nat.add_div_right _ (by omega : 0 < stepM1 + 1)]
          rw [h2]
        omega
    | succ c =>
      have h1 : rem + 1 ≤ c + 1 ↔ rem ≤ c := by omega
      have h2 : rem + 1 - (c + 1) = rem - c := by omega
      simp only [strideReloads, h1, h2]
      exact ih c

theorem strideReloads_le (rem c stepM1 : ℕ) :
    strideReloads rem c stepM1 ≤ rem / (stepM1 + 1) + 1 := by
  refine le_trans (strideReloads_exact_le rem c stepM1) ?_
  split_ifs
  · exact Nat.zero_le _
  · have h1 := Nat.div_le_div_right (c := stepM1 + 1) (by omega : rem - c - 1 ≤ rem)
    omega

/-! ## Section 2: Binary Counter Potential & Reusable `StackProg` Gadgets -/

def lsDecBits : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: t => false :: b :: t
  | false :: t => true :: lsDecBits t

def lsDecFlips : List Bool → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: t => lsDecFlips t + 1

def lsCountFalses : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 0 else 1) + lsCountFalses t

lemma lsCountFalses_le (l : List Bool) : lsCountFalses l ≤ l.length := by
  induction l with
  | nil => simp [lsCountFalses]
  | cons b t ih => cases b <;> simp [lsCountFalses] <;> omega

lemma lsDecBits_natEnc {n : ℕ} (hn : 0 < n) :
    lsDecBits (natEnc n) = natEnc (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hne : n ≠ 0 := by omega
    rw [natEnc_cons_div_mod hne]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hih := ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
      have hm : (n - 1) % 2 = 1 := by omega
      have hd : (n - 1) / 2 = n / 2 - 1 := by omega
      simp only [h0, zero_ne_one, decide_false, lsDecBits, hih]
      rw [natEnc_cons_div_mod (by omega : n - 1 ≠ 0), hm, hd]; rfl
    · simp only [h1, decide_true]
      by_cases hdiv0 : n / 2 = 0
      · have hn1 : n = 1 := by omega
        subst hn1; rfl
      · cases htail : natEnc (n / 2) with
        | nil => exact absurd (natEnc_eq_nil_iff.mp htail) hdiv0
        | cons b t =>
          have hm : (n - 1) % 2 = 0 := by omega
          have hd : (n - 1) / 2 = n / 2 := by omega
          simp only [lsDecBits]
          rw [natEnc_cons_div_mod (by omega : n - 1 ≠ 0), hm, hd, htail]; rfl

lemma lsDecFlips_pot (l : List Bool) :
    lsDecFlips l + lsCountFalses (lsDecBits l) ≤ lsCountFalses l + 1 := by
  induction l with
  | nil => simp [lsDecFlips, lsDecBits, lsCountFalses]
  | cons b t ih =>
    cases b with
    | false => simp [lsDecFlips, lsDecBits, lsCountFalses]; omega
    | true => cases t with
      | nil => simp [lsDecFlips, lsDecBits, lsCountFalses]
      | cons b' t' => simp [lsDecFlips, lsDecBits, lsCountFalses]; omega

lemma lsDecBits_rebuild (l : List Bool) :
    List.replicate (lsDecFlips l) true ++ (lsDecBits l).drop (lsDecFlips l) = lsDecBits l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => simp only [lsDecFlips, lsDecBits, List.replicate_succ, List.cons_append, List.drop_succ_cons, ih]
    | true => cases t <;> rfl

lemma lsDecBits_length_le (l : List Bool) : (lsDecBits l).length ≤ l.length := by
  induction l with
  | nil => simp [lsDecBits]
  | cons b t ih => cases b with
    | false => simp [lsDecBits]; omega
    | true => cases t <;> simp [lsDecBits]

/-- Shared register type `(opt1, opt2, outerFlag, innerFlag)` for linear-scan `StackProg`s. -/
abbrev Lsσ := Option Bool × Option Bool × Bool × Bool

def lsSl : Slot Lsσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def lsPopPairStep {K : Type} (src dst : K) : Action (fun _ : K => Bool) Lsσ :=
  .pop src (fun v o1 => (o1, v.2.1, v.2.2.1, v.2.2.2))
    (.pop src (fun v o2 => (v.1, o2, v.2.2.1, v.2.2.2))
      (.branch (fun v => match v.1, v.2.1 with | some true, some false => false | _, _ => true)
        (.push dst (fun v => v.2.1.getD false)
          (.load (fun v => (none, none, true, v.2.2.2)) .done))
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

lemma lsPopPairStep_noPush {K : Type} [DecidableEq K] {src dst k₀ : K} (hd : dst ≠ k₀) :
    (lsPopPairStep src dst).noPush k₀ := by simp [Action.noPush, lsPopPairStep, hd]

lemma lsPopPairStep_noPop {K : Type} [DecidableEq K] {src dst k₁ : K} (hs : src ≠ k₁) :
    (lsPopPairStep src dst).noPop k₁ := by simp [Action.noPop, lsPopPairStep, hs]

lemma rw_seq_flat {K : Type} [DecidableEq K] [Fintype K] {k₀ k₁ : K}
    {body : Unit → Prog Unit (fun _ : K => Bool) Lsσ}
    {p q : Prog Unit (fun _ : K => Bool) Lsσ} {s t u : Store (fun _ : K => Bool) Lsσ}
    {T₁ T₂ S : ℕ} (h1 : RunsWithin k₀ k₁ body p s T₁ 0 S t) (h2 : RunsWithin k₀ k₁ body q t T₂ 0 S u) :
    RunsWithin k₀ k₁ body (.seq p q) s (T₁ + T₂) 0 S u :=
  (h1.seq h2).mono le_rfl (by simp) (by simp)

lemma rw_loop_true {K : Type} [DecidableEq K] [Fintype K] {k₀ k₁ : K}
    {body : Unit → Prog Unit (fun _ : K => Bool) Lsσ} {f : Lsσ → Bool}
    {p : Prog Unit (fun _ : K => Bool) Lsσ} {s t u : Store (fun _ : K => Bool) Lsσ}
    {T₁ T₂ T S : ℕ} (hf : f s.var = true)
    (h1 : RunsWithin k₀ k₁ body p s T₁ 0 S t)
    (h2 : RunsWithin k₀ k₁ body (.loop f p) t T₂ 0 S u) (hT : T₁ + T₂ + 1 ≤ T) :
    RunsWithin k₀ k₁ body (.loop f p) s T 0 S u :=
  (RunsWithin.loop_true hf h1 h2).mono hT (by simp) (by simp)

lemma lsPopPairLoop_spec {K : Type} [DecidableEq K] [Fintype K] {k₀ k₁ : K}
    (body : Unit → Prog Unit (fun _ : K => Bool) Lsσ)
    (src dst : K) (hne : src ≠ dst) (l rest : List Bool) (S : ℕ)
    (st : K → List Bool) (hsrc : st src = doubleBits l ++ [true, false] ++ rest)
    (hS : storeWorkSpace k₀ k₁ (⟨(none, none, true, false), st⟩ : Store (fun _ : K => Bool) Lsσ) + l.length ≤ S) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (lsPopPairStep src dst)))
      ⟨(none, none, true, false), st⟩ (2 * l.length + 3) 0 S
      ⟨(none, none, false, false),
        Function.update (Function.update st src rest) dst (l.reverse ++ st dst)⟩ := by
  induction l generalizing st with
  | nil =>
    let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st⟩
    let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, false, false), Function.update st src rest⟩
    have hS0 : storeWorkSpace k₀ k₁ s0 ≤ S := by simpa [s0] using hS
    have hrun : (lsPopPairStep src dst).run s0 = s1 := by
      simp only [lsPopPairStep, Action.run, s0, s1, hsrc, doubleBits, List.nil_append,
        List.cons_append, List.head?_cons, List.tail_cons, Function.update_self, Function.update_idem]; rfl
    have hws1 : storeWorkSpace k₀ k₁ s1 ≤ S :=
      le_trans (storeWorkSpace_update_of_le s0 _ src rest (by change rest.length ≤ (st src).length; rw [hsrc]; simp [doubleBits]; omega)) hS0
    have hs1eq : s1 = ⟨(none, none, false, false), Function.update (Function.update st src rest) dst (([] : List Bool).reverse ++ st dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
      by_cases hk : k = dst
      · subst hk; simp [Ne.symm hne]
      · simp [hk]
    exact rw_loop_true rfl (by rw [← hs1eq, ← hrun]; exact RunsWithin.act_le _ s0 hS0 (by rw [hrun]; exact hws1))
      ((RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [← hs1eq]; exact hws1)) (by simp)
  | cons b t ih =>
    let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st⟩
    let st1 := Function.update (Function.update st src (doubleBits t ++ [true, false] ++ rest)) dst (b :: st dst)
    let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st1⟩
    have hS0 : storeWorkSpace k₀ k₁ s0 + (t.length + 1) ≤ S := by simpa [s0] using hS
    have hrun : (lsPopPairStep src dst).run s0 = s1 := by
      cases b <;> simp only [lsPopPairStep, Action.run, s0, s1, st1, hsrc, doubleBits, List.cons_append,
        List.head?_cons, List.tail_cons, Function.update_self, Function.update_idem,
        Option.getD_some, Function.update_of_ne (Ne.symm hne), ↓reduceIte]
    have hws1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s0 + 1 := by
      have h1 := storeWorkSpace_update_of_le (k₀ := k₀) (k₁ := k₁) s0 (none, none, true, false) src
        (doubleBits t ++ [true, false] ++ rest) (by change _ ≤ (st src).length; rw [hsrc]; simp [doubleBits]; omega)
      have h2 := storeWorkSpace_push_le (k₀ := k₀) (k₁ := k₁) (σ := Lsσ)
        ⟨(none, none, true, false), Function.update st src (doubleBits t ++ [true, false] ++ rest)⟩
        (none, none, true, false) dst b
      dsimp only at h2; rw [Function.update_of_ne (Ne.symm hne)] at h2
      exact le_trans (show storeWorkSpace k₀ k₁ s1 ≤ _ from h2) (Nat.add_le_add_right h1 1)
    have r2 := ih st1 (by simp [st1, hne]) (by change storeWorkSpace k₀ k₁ s1 + t.length ≤ S; omega)
    have hfin : (⟨(none, none, false, false), Function.update (Function.update st1 src rest) dst (t.reverse ++ st1 dst)⟩ : Store (fun _ : K => Bool) Lsσ) =
        ⟨(none, none, false, false), Function.update (Function.update st src rest) dst ((b :: t).reverse ++ st dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
      by_cases hkd : k = dst
      · subst hkd; simp [st1, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = src
        · subst hks; simp [st1, hkd]
        · simp only [st1, Function.update_of_ne hkd, Function.update_of_ne hks]
    rw [hfin] at r2
    have r1 : RunsWithin k₀ k₁ body (.act (lsPopPairStep src dst)) s0 1 0 S s1 := by
      rw [← hrun]; exact RunsWithin.act_le _ s0 (by omega) (by rw [hrun]; omega)
    exact rw_loop_true rfl r1 r2 (by simp only [List.length_cons]; omega)

def lsDecStep {K : Type} (cnt tmp : K) : Action (fun _ : K => Bool) Lsσ :=
  .pop cnt (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2))
    (.branch (fun v => match v.1 with | some false => true | _ => false)
      (.push tmp (fun _ => true) (.load (fun v => (none, none, v.2.2.1, true)) .done))
      (.peek cnt (fun v o => (none, o, v.2.2.1, false))
        (.branch (fun v => v.2.1.isSome)
          (.push cnt (fun _ => false) (.load (fun v => (none, none, v.2.2.1, false)) .done))
          (.load (fun v => (none, none, v.2.2.1, false)) .done))))

lemma lsDecStep_noPush {K : Type} [DecidableEq K] {cnt tmp k₀ : K} (hc : cnt ≠ k₀) (ht : tmp ≠ k₀) :
    (lsDecStep cnt tmp).noPush k₀ := by simp [Action.noPush, lsDecStep, hc, ht]

lemma lsDecStep_noPop {K : Type} [DecidableEq K] {cnt tmp k₁ : K} (hc : cnt ≠ k₁) :
    (lsDecStep cnt tmp).noPop k₁ := by simp [Action.noPop, lsDecStep, hc]

lemma lsDecLoop_spec {K : Type} [DecidableEq K] [Fintype K] {k₀ k₁ : K}
    (body : Unit → Prog Unit (fun _ : K => Bool) Lsσ)
    (cnt tmp : K) (hne : cnt ≠ tmp) (hc0 : cnt ≠ k₀) (hc1 : cnt ≠ k₁)
    (flag : Bool) (l : List Bool) (S : ℕ)
    (st : K → List Bool) (hcnt : st cnt = l)
    (hlast : ∀ h : l ≠ [], l.getLast h = true) (hne_l : l ≠ [])
    (hS : storeWorkSpace k₀ k₁ (⟨(none, none, flag, true), st⟩ : Store (fun _ : K => Bool) Lsσ) ≤ S) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.2) (.act (lsDecStep cnt tmp)))
      ⟨(none, none, flag, true), st⟩ (2 * lsDecFlips l + 3) 0 S
      ⟨(none, none, flag, false),
        Function.update (Function.update st cnt ((lsDecBits l).drop (lsDecFlips l))) tmp
          (List.replicate (lsDecFlips l) true ++ st tmp)⟩ := by
  induction l generalizing st with
  | nil => exact absurd rfl hne_l
  | cons b t ih =>
    cases b with
    | false =>
      have htne : t ≠ [] := by intro ht; subst ht; have := hlast (List.cons_ne_nil false []); simp at this
      have htlast : ∀ h : t ≠ [], t.getLast h = true := fun h => by
        simpa [List.getLast_cons h] using hlast (List.cons_ne_nil false t)
      let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, true), st⟩
      let st1 := Function.update (Function.update st cnt t) tmp (true :: st tmp)
      let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, true), st1⟩
      have hrun : (lsDecStep cnt tmp).run s0 = s1 := by
        simp only [lsDecStep, Action.run, s0, s1, st1, hcnt, List.head?_cons, List.tail_cons, Function.update_of_ne (Ne.symm hne)]; rfl
      have hws1 := storeWorkSpace_move_one_le (k₀ := k₀) (k₁ := k₁) s0 (none, none, flag, true) hne hc0 hc1 false t hcnt true
      have r2 := ih st1 (by simp [st1, hne]) htlast htne (le_trans hws1 hS)
      have hfin : (⟨(none, none, flag, false), Function.update (Function.update st1 cnt ((lsDecBits t).drop (lsDecFlips t))) tmp
            (List.replicate (lsDecFlips t) true ++ st1 tmp)⟩ : Store (fun _ : K => Bool) Lsσ) =
          ⟨(none, none, flag, false), Function.update (Function.update st cnt ((lsDecBits (false :: t)).drop (lsDecFlips (false :: t)))) tmp
            (List.replicate (lsDecFlips (false :: t)) true ++ st tmp)⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
        by_cases hkt : k = tmp
        · subst hkt; simp [st1, lsDecFlips, List.replicate_succ', List.append_assoc]
        · by_cases hkc : k = cnt
          · subst hkc; simp [st1, hkt, lsDecBits, lsDecFlips]
          · simp [st1, hkt, hkc]
      rw [hfin] at r2
      have r1 : RunsWithin k₀ k₁ body (.act (lsDecStep cnt tmp)) s0 1 0 S s1 := by
        rw [← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact le_trans hws1 hS)
      exact rw_loop_true rfl r1 r2 (by simp only [lsDecFlips]; omega)
    | true =>
      cases t with
      | nil =>
        let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, true), st⟩
        let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, false), Function.update st cnt []⟩
        have hrun : (lsDecStep cnt tmp).run s0 = s1 := by
          simp only [lsDecStep, Action.run, s0, s1, hcnt, List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil]; rfl
        have hws1 : storeWorkSpace k₀ k₁ s1 ≤ S :=
          le_trans (storeWorkSpace_update_of_le s0 _ cnt [] (by change 0 ≤ (st cnt).length; rw [hcnt]; simp)) hS
        have hfin : s1 = ⟨(none, none, flag, false), Function.update (Function.update st cnt ((lsDecBits [true]).drop (lsDecFlips [true]))) tmp
            (List.replicate (lsDecFlips [true]) true ++ st tmp)⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
          by_cases hkt : k = tmp
          · subst hkt; simp [lsDecFlips, Ne.symm hne]
          · simp [lsDecBits, lsDecFlips, hkt]
        exact rw_loop_true rfl (by rw [← hfin, ← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact hws1))
          ((RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [← hfin]; exact hws1)) (by simp [lsDecFlips])
      | cons b' t' =>
        let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, true), st⟩
        let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, flag, false), Function.update st cnt (false :: b' :: t')⟩
        have hrun : (lsDecStep cnt tmp).run s0 = s1 := by
          simp only [lsDecStep, Action.run, s0, s1, hcnt, List.head?_cons, List.tail_cons, Function.update_self, Function.update_idem]; rfl
        have hws1 : storeWorkSpace k₀ k₁ s1 ≤ S :=
          le_trans (storeWorkSpace_update_of_le s0 _ cnt (false :: b' :: t') (by change _ ≤ (st cnt).length; rw [hcnt]; simp)) hS
        have hfin : s1 = ⟨(none, none, flag, false), Function.update (Function.update st cnt ((lsDecBits (true :: b' :: t')).drop (lsDecFlips (true :: b' :: t')))) tmp
            (List.replicate (lsDecFlips (true :: b' :: t')) true ++ st tmp)⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
          by_cases hkt : k = tmp
          · subst hkt; simp [lsDecFlips, Ne.symm hne]
          · simp [lsDecBits, lsDecFlips, hkt]
        exact rw_loop_true rfl (by rw [← hfin, ← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact hws1))
          ((RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [← hfin]; exact hws1)) (by simp [lsDecFlips])

private def lsStripStep {K : Type} (src : K) : Action (fun _ : K => Bool) Lsσ :=
  .peek src (fun _ o => (o, none, false, false))
    (.branch (fun v => match v.1 with | some false => true | _ => false)
      (.pop src (fun _ _ => (none, none, true, false)) .done)
      (.load (fun _ => (none, none, false, false)) .done))

private lemma lsStripLoop_spec {K : Type} [DecidableEq K] [Fintype K] {k₀ k₁ : K}
    (body : Unit → Prog Unit (fun _ : K => Bool) Lsσ)
    (src : K) (l : List Bool) (S : ℕ) (st : K → List Bool) (hsrc : st src = l)
    (hS : storeWorkSpace k₀ k₁ (⟨(none, none, true, false), st⟩ : Store (fun _ : K => Bool) Lsσ) ≤ S) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (lsStripStep src)))
      ⟨(none, none, true, false), st⟩ (2 * l.length + 3) 0 S
      ⟨(none, none, false, false), Function.update st src (stripLeadingFalse l)⟩ := by
  induction l generalizing st with
  | nil =>
    let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st⟩
    let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, false, false), st⟩
    have hrun : (lsStripStep src).run s0 = s1 := by simp only [lsStripStep, Action.run, s0, s1, hsrc, List.head?_nil]; rfl
    have hs1eq : s1 = ⟨(none, none, false, false), Function.update st src (stripLeadingFalse [])⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
      by_cases hk : k = src
      · subst hk; simp [hsrc, stripLeadingFalse]
      · simp [hk]
    exact rw_loop_true rfl (by rw [← hs1eq, ← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact hS))
      ((RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [← hs1eq]; exact hS)) (by simp)
  | cons b t ih =>
    cases b with
    | true =>
      let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st⟩
      let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, false, false), st⟩
      have hrun : (lsStripStep src).run s0 = s1 := by simp only [lsStripStep, Action.run, s0, s1, hsrc, List.head?_cons]; rfl
      have hs1eq : s1 = ⟨(none, none, false, false), Function.update st src (stripLeadingFalse (true :: t))⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
        by_cases hk : k = src
        · subst hk; simp [hsrc, stripLeadingFalse]
        · simp [hk]
      exact rw_loop_true rfl (by rw [← hs1eq, ← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact hS))
        ((RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [← hs1eq]; exact hS)) (by simp only [List.length_cons]; omega)
    | false =>
      let s0 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st⟩
      let st1 := Function.update st src t
      let s1 : Store (fun _ : K => Bool) Lsσ := ⟨(none, none, true, false), st1⟩
      have hrun : (lsStripStep src).run s0 = s1 := by simp only [lsStripStep, Action.run, s0, s1, st1, hsrc, List.head?_cons, List.tail_cons]; rfl
      have hws1 : storeWorkSpace k₀ k₁ s1 ≤ S :=
        le_trans (storeWorkSpace_update_of_le s0 _ src t (by change t.length ≤ (st src).length; rw [hsrc]; simp)) hS
      have r2 := ih st1 (by simp [st1]) hws1
      have hfin : (⟨(none, none, false, false), Function.update st1 src (stripLeadingFalse t)⟩ : Store (fun _ : K => Bool) Lsσ) =
          ⟨(none, none, false, false), Function.update st src (stripLeadingFalse (false :: t))⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
        by_cases hk : k = src
        · subst hk; simp [st1, stripLeadingFalse]
        · simp only [st1, Function.update_of_ne hk]
      rw [hfin] at r2
      have r1 : RunsWithin k₀ k₁ body (.act (lsStripStep src)) s0 1 0 S s1 := by
        rw [← hrun]; exact RunsWithin.act_le _ s0 hS (by rw [hrun]; exact hws1)
      exact rw_loop_true rfl r1 r2 (by simp only [List.length_cons]; omega)

/-! ## Section 3: Single-Pass Linear-Scan Stride Marker (`tmMarkStride`) -/

private inductive MsK | kIn | kOut | kMask | kRem | kCnt | kStep | kTmp | kRes
  deriving DecidableEq

private instance : Fintype MsK where
  elems := {.kIn, .kOut, .kMask, .kRem, .kCnt, .kStep, .kTmp, .kRes}
  complete x := by cases x <;> simp

private lemma ms_ws (s : Store (fun _ : MsK => Bool) Lsσ) :
    storeWorkSpace MsK.kIn MsK.kOut s =
      (s.stk .kMask).length + (s.stk .kRem).length + (s.stk .kCnt).length +
      (s.stk .kStep).length + (s.stk .kTmp).length + (s.stk .kRes).length := by
  have hfilt : (Finset.univ.filter (fun k : MsK => k ≠ MsK.kIn ∧ k ≠ MsK.kOut)) =
      {.kMask, .kRem, .kCnt, .kStep, .kTmp, .kRes} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega

private def msSetOuter : Action (fun _ : MsK => Bool) Lsσ := .load (fun _ => (none, none, true, false)) .done
private def msSetInner : Action (fun _ : MsK => Bool) Lsσ := .load (fun v => (none, none, v.2.2.1, true)) .done
private def msPeekRem : Action (fun _ : MsK => Bool) Lsσ := .peek .kRem (fun _ o => (none, none, o.isSome, false)) .done
private def msPeekCnt : Action (fun _ : MsK => Bool) Lsσ := .peek .kCnt (fun v o => (none, none, v.2.2.1, o.isSome)) .done
private def msMarkBit : Action (fun _ : MsK => Bool) Lsσ := .pop .kMask (fun _ _ => (none, none, true, false)) (.push .kRes (fun _ => true) .done)
private def msCopyBit : Action (fun _ : MsK => Bool) Lsσ :=
  .pop .kMask (fun v o => (o, none, v.2.2.1, v.2.2.2))
    (.push .kRes (fun v => v.1.getD false) (.load (fun v => (none, none, v.2.2.1, v.2.2.2)) .done))

private def msBranchPos : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq (.act msCopyBit)
  (.seq (.loop (fun v => v.2.2.2) (.act (lsDecStep MsK.kCnt MsK.kTmp)))
        (transferMapStackProg MsK.kTmp MsK.kCnt _root_.id lsSl))

private def msBranchZero : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq (.act msMarkBit)
  (.seq (dupMapStackProg MsK.kStep MsK.kTmp MsK.kCnt _root_.id _root_.id lsSl)
        (transferMapStackProg MsK.kTmp MsK.kStep _root_.id lsSl))

private def msOuterBody : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq (.act msSetInner)
  (.seq (.loop (fun v => v.2.2.2) (.act (lsDecStep MsK.kRem MsK.kTmp)))
  (.seq (transferMapStackProg MsK.kTmp MsK.kRem _root_.id lsSl)
  (.seq (.act msPeekCnt)
  (.seq (.cond (fun v => v.2.2.2) msBranchPos msBranchZero)
        (.act msPeekRem)))))

private def msUnpackProg : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq (.act msSetOuter)
  (.seq (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kIn MsK.kTmp)))
  (.seq (transferMapStackProg MsK.kTmp MsK.kRes _root_.id lsSl)
  (.seq (.act msSetOuter)
  (.seq (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kRes MsK.kTmp)))
  (.seq (transferMapStackProg MsK.kTmp MsK.kMask _root_.id lsSl)
  (.seq (transferMapStackProg MsK.kRes MsK.kTmp _root_.id lsSl)
  (.seq (transferMapStackProg MsK.kTmp MsK.kRem _root_.id lsSl)
  (.seq (.act msSetOuter)
  (.seq (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kIn MsK.kTmp)))
  (.seq (transferMapStackProg MsK.kTmp MsK.kCnt _root_.id lsSl)
  (.seq (transferMapStackProg MsK.kIn MsK.kStep _root_.id lsSl)
        (.act msPeekRem))))))))))))

private def msFinishProg : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq (clearStackProg MsK.kCnt lsSl)
  (.seq (clearStackProg MsK.kStep lsSl)
  (.seq (transferMapStackProg MsK.kMask MsK.kRes _root_.id lsSl)
  (.seq (.act msSetOuter)
  (.seq (.loop (fun v => v.2.2.1) (.act (lsStripStep MsK.kRes)))
        (transferMapStackProg MsK.kRes MsK.kOut _root_.id lsSl)))))

private def msProg : Prog Unit (fun _ : MsK => Bool) Lsσ :=
  .seq msUnpackProg (.seq (.loop (fun v => v.2.2.1) msOuterBody) msFinishProg)

private lemma msProg_noPush_u : msUnpackProg.noPush MsK.kIn :=
  ⟨trivial, ⟨lsPopPairStep_noPush (src := MsK.kIn) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
  ⟨trivial, ⟨lsPopPairStep_noPush (src := MsK.kRes) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
  ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
  ⟨trivial, ⟨lsPopPairStep_noPush (src := MsK.kIn) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
  ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, by simp [Prog.noPush, Action.noPush, msPeekRem]⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma msProg_noPush : msProg.noPush MsK.kIn :=
  ⟨msProg_noPush_u, ⟨⟨trivial, ⟨lsDecStep_noPush (by decide) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨by simp [Prog.noPush, Action.noPush, msPeekCnt], ⟨⟨⟨by simp [Prog.noPush, Action.noPush, msCopyBit],
      ⟨lsDecStep_noPush (by decide) (by decide), transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩,
      ⟨by simp [Prog.noPush, Action.noPush, msMarkBit], ⟨dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _,
        transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩, by simp [Prog.noPush, Action.noPush, msPeekRem]⟩⟩⟩⟩⟩,
   ⟨clearStackProg_noPush _ _ _, ⟨clearStackProg_noPush _ _ _, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial, ⟨by simp [Prog.noPush, Action.noPush, lsStripStep], transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩

private lemma msProg_noPop : msProg.noPop MsK.kOut :=
  ⟨⟨trivial, ⟨lsPopPairStep_noPop (dst := MsK.kTmp) (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial, ⟨lsPopPairStep_noPop (dst := MsK.kTmp) (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial, ⟨lsPopPairStep_noPop (dst := MsK.kTmp) (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, by simp [Prog.noPop, Action.noPop, msPeekRem]⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨trivial, ⟨lsDecStep_noPop (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨by simp [Prog.noPop, Action.noPop, msPeekCnt], ⟨⟨⟨by simp [Prog.noPop, Action.noPop, msCopyBit],
      ⟨lsDecStep_noPop (by decide), transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩,
      ⟨by simp [Prog.noPop, Action.noPop, msMarkBit], ⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
        transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩, by simp [Prog.noPop, Action.noPop, msPeekRem]⟩⟩⟩⟩⟩,
   ⟨clearStackProg_noPop _ _ (by decide) _, ⟨clearStackProg_noPop _ _ (by decide) _, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial, ⟨by simp [Prog.noPop, Action.noPop, lsStripStep], transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩

private lemma msAct {a : Action (fun _ : MsK => Bool) Lsσ} {s t : Store (fun _ : MsK => Bool) Lsσ} {S : ℕ}
    (hr : a.run s = t) (hs : storeWorkSpace MsK.kIn MsK.kOut s ≤ S) (ht : storeWorkSpace MsK.kIn MsK.kOut t ≤ S) :
    RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act a) s 1 0 S t := by
  rw [← hr]; exact RunsWithin.act_le a s hs (by rw [hr]; exact ht)

private lemma msTransfer {src dst : MsK} (hne : src ≠ dst) {s t : Store (fun _ : MsK => Bool) Lsσ} {T S : ℕ}
    (hT : 2 * (s.stk src).length + 2 ≤ T)
    (hS : storeWorkSpace MsK.kIn MsK.kOut s +
      (if src = MsK.kIn ∨ src = MsK.kOut then (s.stk src).length else 0) ≤ S)
    (heq : ⟨lsSl.set s.var none, Function.update (Function.update s.stk src []) dst ((s.stk src).reverse ++ s.stk dst)⟩ = t) :
    RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (transferMapStackProg src dst _root_.id lsSl) s T 0 S t := by
  refine runsWithin_congr_end
    ((transferMapStackProg_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (body := fun _ => msProg) src dst hne _root_.id lsSl s).mono
      hT le_rfl ?_) (by simpa [List.map_id] using heq)
  by_cases h1 : src = MsK.kIn ∨ src = MsK.kOut
  · simp_all; split_ifs <;> omega
  · simp_all

private lemma natEnc_head?_isSome (n : ℕ) : (natEnc n).head?.isSome = decide (n ≠ 0) := by
  cases h : natEnc n with
  | nil => simp [natEnc_eq_nil_iff.mp h]
  | cons b t =>
    have hne : n ≠ 0 := fun h0 => by rw [h0, natEnc_zero] at h; cases h
    simp [hne]

private lemma msOuter_spec (x : (ℕ × ℕ) × (ℕ × ℕ)) (rem : ℕ) :
    ∀ (c : ℕ) (mask res : List Bool),
      (natEnc rem).length ≤ (natEnc x.1.2).length →
      (natEnc c).length ≤ max (natEnc x.2.1).length (natEnc x.2.2).length →
      mask.length + res.length + rem ≤ (natEnc x.1.1).length + x.1.2 →
      RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.1) msOuterBody)
        ⟨(none, none, decide (rem ≠ 0), false), fun k => match k with
          | .kMask => mask | .kRem => natEnc rem | .kCnt => natEnc c
          | .kStep => (natEnc x.2.2).reverse | .kRes => res | _ => []⟩
        (36 * rem + 6 * lsCountFalses (natEnc rem) + 6 * lsCountFalses (natEnc c) +
          strideReloads rem c x.2.2 * (12 * (natEnc x.2.2).length + 20) + 1) 0
        (3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
          (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6)
        ⟨(none, none, false, false), fun k => match k with
          | .kMask => mask.drop rem | .kCnt => natEnc (strideEndCnt rem c x.2.2)
          | .kStep => (natEnc x.2.2).reverse | .kRes => (markStridePrefix mask rem c x.2.2).reverse ++ res
          | _ => []⟩ := by
  set lm := natEnc x.1.1; set ll := natEnc x.1.2; set lo := natEnc x.2.1; set ls := natEnc x.2.2
  set S := 3 * lm.length + x.1.2 + 2 * ll.length + lo.length + 3 * ls.length + 6
  induction rem with
  | zero =>
    intro c mask res _ hcl hml
    have heq : (⟨(none, none, decide (0 ≠ 0), false), fun k => match k with
        | .kMask => mask | .kRem => natEnc 0 | .kCnt => natEnc c
        | .kStep => ls.reverse | .kRes => res | _ => []⟩ : Store (fun _ : MsK => Bool) Lsσ) =
        ⟨(none, none, false, false), fun k => match k with
          | .kMask => mask.drop 0 | .kCnt => natEnc (strideEndCnt 0 c x.2.2)
          | .kStep => ls.reverse | .kRes => (markStridePrefix mask 0 c x.2.2).reverse ++ res | _ => []⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [natEnc_zero, strideEndCnt, markStridePrefix]
    rw [heq]; exact (RunsWithin.loop_false rfl).mono (by omega) le_rfl (by rw [ms_ws]; simp [strideEndCnt, markStridePrefix]; omega)
  | succ rem ih =>
    intro c mask res hrl hcl hml
    have hneR : natEnc (rem + 1) ≠ [] := fun hz => Nat.succ_ne_zero rem (natEnc_eq_nil_iff.mp hz)
    have hdecR : lsDecBits (natEnc (rem + 1)) = natEnc rem := by simpa using lsDecBits_natEnc (Nat.succ_pos rem)
    have hrl' : (natEnc rem).length ≤ ll.length := le_trans (by rw [← hdecR]; exact lsDecBits_length_le _) hrl
    have hpotR := lsDecFlips_pot (natEnc (rem + 1)); rw [hdecR] at hpotR
    let s0 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
      | .kMask => mask | .kRem => natEnc (rem + 1) | .kCnt => natEnc c | .kStep => ls.reverse | .kRes => res | _ => []⟩
    let s1 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, true), fun k => match k with
      | .kMask => mask | .kRem => natEnc (rem + 1) | .kCnt => natEnc c | .kStep => ls.reverse | .kRes => res | _ => []⟩
    let s2 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
      | .kMask => mask | .kRem => (natEnc rem).drop (lsDecFlips (natEnc (rem + 1))) | .kCnt => natEnc c
      | .kStep => ls.reverse | .kRes => res | .kTmp => List.replicate (lsDecFlips (natEnc (rem + 1))) true | _ => []⟩
    let s3 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
      | .kMask => mask | .kRem => natEnc rem | .kCnt => natEnc c | .kStep => ls.reverse | .kRes => res | _ => []⟩
    let s4 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, decide (c ≠ 0)), fun k => match k with
      | .kMask => mask | .kRem => natEnc rem | .kCnt => natEnc c | .kStep => ls.reverse | .kRes => res | _ => []⟩
    have rSetIn : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msSetInner) s0 1 0 S s1 :=
      msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩)
        (by rw [ms_ws]; simp [s0]; omega) (by rw [ms_ws]; simp [s1]; omega)
    have rDecR : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.2) (.act (lsDecStep MsK.kRem MsK.kTmp)))
        s1 (2 * lsDecFlips (natEnc (rem + 1)) + 3) 0 S s2 := by
      refine runsWithin_congr_end (lsDecLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg)
        MsK.kRem MsK.kTmp (by decide) (by decide) (by decide) true (natEnc (rem + 1)) S s1.stk rfl
        (fun h => natEnc_getLast h) hneR (by rw [ms_ws]; simp [s1]; omega)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s1, hdecR]⟩
    have rBackR : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (transferMapStackProg MsK.kTmp MsK.kRem _root_.id lsSl)
        s2 (2 * lsDecFlips (natEnc (rem + 1)) + 2) 0 S s3 := by
      refine msTransfer (by decide) (by simp [s2]) (by
        rw [ms_ws]; simp only [s2, List.length_replicate, List.length_drop, List.length_reverse]
        have hfl : lsDecFlips (natEnc (rem + 1)) + ((natEnc rem).drop (lsDecFlips (natEnc (rem + 1)))).length = (natEnc rem).length := by
          have := congrArg List.length (lsDecBits_rebuild (natEnc (rem + 1)))
          rw [hdecR, List.length_append, List.length_replicate] at this; exact this
        simp only [reduceCtorEq, or_self, ↓reduceIte]; omega) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s2]; simpa [hdecR] using lsDecBits_rebuild (natEnc (rem + 1))⟩
    have rPeekC : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msPeekCnt) s3 1 0 S s4 :=
      msAct ((Store.mk.injEq ..).mpr ⟨by simp [s3, natEnc_head?_isSome], funext fun k => by cases k <;> rfl⟩)
        (by rw [ms_ws]; simp [s3]; omega) (by rw [ms_ws]; simp [s4]; omega)
    have hdrop : mask.tail.drop rem = mask.drop (rem + 1) := by cases mask <;> simp
    have hml' : mask.tail.length + (res.length + 1) + rem ≤ lm.length + x.1.2 := by cases mask <;> simp at hml ⊢ <;> omega
    cases c with
    | zero =>
      let s5 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => [] | .kStep => ls.reverse | .kRes => true :: res | _ => []⟩
      let s6 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => ls | .kStep => [] | .kTmp => ls | .kRes => true :: res | _ => []⟩
      let s7 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => ls | .kStep => ls.reverse | .kRes => true :: res | _ => []⟩
      let s8 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, decide (rem ≠ 0), false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => ls | .kStep => ls.reverse | .kRes => true :: res | _ => []⟩
      have rMark : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msMarkBit) s4 1 0 S s5 :=
        msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s4, natEnc_zero]⟩)
          (by rw [ms_ws]; simp [s4]; omega) (by rw [ms_ws]; simp [s5]; omega)
      have rDup : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (dupMapStackProg MsK.kStep MsK.kTmp MsK.kCnt _root_.id _root_.id lsSl)
          s5 (2 * ls.length + 2) 0 S s6 :=
        runsWithin_congr_end ((dupMapStackProg_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (body := fun _ => msProg)
          MsK.kStep MsK.kTmp MsK.kCnt (by decide) (by decide) (by decide) _root_.id _root_.id lsSl s5).mono
          (by simp [s5]) le_rfl (by rw [ms_ws]; simp [s5]; omega))
          ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s5]⟩)
      have rRest : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (transferMapStackProg MsK.kTmp MsK.kStep _root_.id lsSl)
          s6 (2 * ls.length + 2) 0 S s7 :=
        msTransfer (by decide) (by simp [s6]) (by rw [ms_ws]; simp [s6]; omega)
          ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s6]⟩)
      have rBr : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.cond (fun v => v.2.2.2) msBranchPos msBranchZero)
          s4 (4 * ls.length + 6) 0 S s7 :=
        (RunsWithin.cond_false (p := msBranchPos) (by simp [s4]) (rw_seq_flat rMark (rw_seq_flat rDup rRest))).mono (by omega) le_rfl le_rfl
      have rPeekR : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msPeekRem) s7 1 0 S s8 :=
        msAct ((Store.mk.injEq ..).mpr ⟨by simp [s7, natEnc_head?_isSome], funext fun k => by cases k <;> rfl⟩)
          (by rw [ms_ws]; simp [s7]; omega) (by rw [ms_ws]; simp [s8]; omega)
      have rBody : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) msOuterBody s0
          (4 * lsDecFlips (natEnc (rem + 1)) + 4 * ls.length + 14) 0 S s8 :=
        (rw_seq_flat rSetIn (rw_seq_flat rDecR (rw_seq_flat rBackR (rw_seq_flat rPeekC (rw_seq_flat rBr rPeekR))))).mono (by omega) le_rfl le_rfl
      have rRec := ih x.2.2 mask.tail (true :: res) hrl' (le_max_right _ _) (by simpa using hml')
      have hfin : (⟨(none, none, false, false), fun k => match k with
          | .kMask => mask.tail.drop rem | .kCnt => natEnc (strideEndCnt rem x.2.2 x.2.2)
          | .kStep => ls.reverse | .kRes => (markStridePrefix mask.tail rem x.2.2 x.2.2).reverse ++ (true :: res) | _ => []⟩ :
          Store (fun _ : MsK => Bool) Lsσ) =
          ⟨(none, none, false, false), fun k => match k with
            | .kMask => mask.drop (rem + 1) | .kCnt => natEnc (strideEndCnt (rem + 1) 0 x.2.2)
            | .kStep => ls.reverse | .kRes => (markStridePrefix mask (rem + 1) 0 x.2.2).reverse ++ res | _ => []⟩ :=
        (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [hdrop, strideEndCnt, markStridePrefix, List.append_assoc]⟩
      rw [hfin] at rRec
      have hcf_ls := lsCountFalses_le (natEnc x.2.2)
      have hrel : strideReloads (rem + 1) 0 x.2.2 = 1 + strideReloads rem x.2.2 x.2.2 := rfl
      have hmul : (1 + strideReloads rem x.2.2 x.2.2) * (12 * (natEnc x.2.2).length + 20) =
          12 * (natEnc x.2.2).length + 20 + strideReloads rem x.2.2 x.2.2 * (12 * (natEnc x.2.2).length + 20) := by ring
      exact rw_loop_true rfl rBody rRec (by rw [hrel, hmul]; dsimp only [ls]; omega)
    | succ c =>
      have hneC : natEnc (c + 1) ≠ [] := fun hz => Nat.succ_ne_zero c (natEnc_eq_nil_iff.mp hz)
      have hdecC : lsDecBits (natEnc (c + 1)) = natEnc c := by simpa using lsDecBits_natEnc (Nat.succ_pos c)
      have hcl' : (natEnc c).length ≤ max lo.length ls.length := le_trans (by rw [← hdecC]; exact lsDecBits_length_le _) hcl
      have hpotC := lsDecFlips_pot (natEnc (c + 1)); rw [hdecC] at hpotC
      let s5 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, true), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => natEnc (c + 1)
        | .kStep => ls.reverse | .kRes => mask.head?.getD false :: res | _ => []⟩
      let s6 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => (natEnc c).drop (lsDecFlips (natEnc (c + 1)))
        | .kStep => ls.reverse | .kRes => mask.head?.getD false :: res
        | .kTmp => List.replicate (lsDecFlips (natEnc (c + 1))) true | _ => []⟩
      let s7 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => natEnc c
        | .kStep => ls.reverse | .kRes => mask.head?.getD false :: res | _ => []⟩
      let s8 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, decide (rem ≠ 0), false), fun k => match k with
        | .kMask => mask.tail | .kRem => natEnc rem | .kCnt => natEnc c
        | .kStep => ls.reverse | .kRes => mask.head?.getD false :: res | _ => []⟩
      have rCopy : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msCopyBit) s4 1 0 S s5 :=
        msAct ((Store.mk.injEq ..).mpr ⟨by simp [s4], funext fun k => by cases k <;> simp [s4]⟩)
          (by rw [ms_ws]; simp [s4]; omega) (by rw [ms_ws]; simp [s5]; omega)
      have rDecC : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.2) (.act (lsDecStep MsK.kCnt MsK.kTmp)))
          s5 (2 * lsDecFlips (natEnc (c + 1)) + 3) 0 S s6 :=
        runsWithin_congr_end (lsDecLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg)
          MsK.kCnt MsK.kTmp (by decide) (by decide) (by decide) true (natEnc (c + 1)) S s5.stk rfl
          (fun h => natEnc_getLast h) hneC (by rw [ms_ws]; simp [s5]; omega))
          ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s5, hdecC]⟩)
      have rBackC : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (transferMapStackProg MsK.kTmp MsK.kCnt _root_.id lsSl)
          s6 (2 * lsDecFlips (natEnc (c + 1)) + 2) 0 S s7 := by
        refine msTransfer (by decide) (by simp [s6]) (by
          rw [ms_ws]; simp only [s6, List.length_replicate, List.length_drop, List.length_reverse, List.length_cons]
          have hfl : lsDecFlips (natEnc (c + 1)) + ((natEnc c).drop (lsDecFlips (natEnc (c + 1)))).length = (natEnc c).length := by
            have := congrArg List.length (lsDecBits_rebuild (natEnc (c + 1)))
            rw [hdecC, List.length_append, List.length_replicate] at this; exact this
          simp only [reduceCtorEq, or_self, ↓reduceIte]; omega) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s6]; simpa [hdecC] using lsDecBits_rebuild (natEnc (c + 1))⟩
      have rBr : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.cond (fun v => v.2.2.2) msBranchPos msBranchZero)
          s4 (4 * lsDecFlips (natEnc (c + 1)) + 7) 0 S s7 :=
        (RunsWithin.cond_true (q := msBranchZero) (by simp [s4]) (rw_seq_flat rCopy (rw_seq_flat rDecC rBackC))).mono (by omega) le_rfl le_rfl
      have rPeekR : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msPeekRem) s7 1 0 S s8 :=
        msAct ((Store.mk.injEq ..).mpr ⟨by simp [s7, natEnc_head?_isSome], funext fun k => by cases k <;> rfl⟩)
          (by rw [ms_ws]; simp [s7]; omega) (by rw [ms_ws]; simp [s8]; omega)
      have rBody : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) msOuterBody s0
          (4 * lsDecFlips (natEnc (rem + 1)) + 4 * lsDecFlips (natEnc (c + 1)) + 15) 0 S s8 :=
        (rw_seq_flat rSetIn (rw_seq_flat rDecR (rw_seq_flat rBackR (rw_seq_flat rPeekC (rw_seq_flat rBr rPeekR))))).mono (by omega) le_rfl le_rfl
      have rRec := ih c mask.tail (mask.head?.getD false :: res) hrl' hcl' (by simpa using hml')
      have hfin : (⟨(none, none, false, false), fun k => match k with
          | .kMask => mask.tail.drop rem | .kCnt => natEnc (strideEndCnt rem c x.2.2)
          | .kStep => ls.reverse | .kRes => (markStridePrefix mask.tail rem c x.2.2).reverse ++ (mask.head?.getD false :: res) | _ => []⟩ :
          Store (fun _ : MsK => Bool) Lsσ) =
          ⟨(none, none, false, false), fun k => match k with
            | .kMask => mask.drop (rem + 1) | .kCnt => natEnc (strideEndCnt (rem + 1) (c + 1) x.2.2)
            | .kStep => ls.reverse | .kRes => (markStridePrefix mask (rem + 1) (c + 1) x.2.2).reverse ++ res | _ => []⟩ :=
        (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [hdrop, strideEndCnt, markStridePrefix, List.append_assoc]⟩
      rw [hfin] at rRec
      exact rw_loop_true rfl rBody rRec (by simp only [strideReloads]; omega)

private lemma msUnpack_spec (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) msUnpackProg
      (initStore MsK.kIn (none, none, false, false) ((nat4Enc x).map (Equiv.refl Bool)))
      (12 * (natEnc x.1.1).length + 8 * (natEnc x.1.2).length +
        4 * (natEnc x.2.1).length + 2 * (natEnc x.2.2).length + 34)
      0
      (3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
        (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6)
      ⟨(none, none, decide (x.1.2 ≠ 0), false), fun k => match k with
        | .kMask => natEnc x.1.1 | .kRem => natEnc x.1.2 | .kCnt => natEnc x.2.1
        | .kStep => (natEnc x.2.2).reverse | _ => []⟩ := by
  set lm := natEnc x.1.1; set ll := natEnc x.1.2; set lo := natEnc x.2.1; set ls := natEnc x.2.2
  set S := 3 * lm.length + x.1.2 + 2 * ll.length + lo.length + 3 * ls.length + 6
  set p1 := nat2Enc x.1; set p2 := nat2Enc x.2
  have hp1_len : p1.length = 2 * lm.length + 2 + ll.length := pairBitEnc_length natEnc natEnc x.1
  let u0 : Store (fun _ : MsK => Bool) Lsσ := initStore MsK.kIn (none, none, false, false) ((nat4Enc x).map (Equiv.refl Bool))
  let u1 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kIn => nat4Enc x | _ => []⟩
  let u2 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kTmp => p1.reverse | _ => []⟩
  let u3 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kRes => p1 | _ => []⟩
  let u4 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kIn => p2 | .kRes => p1 | _ => []⟩
  let u5 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kRes => ll | .kTmp => lm.reverse | _ => []⟩
  let u6 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kRes => ll | .kMask => lm | _ => []⟩
  let u7 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kTmp => ll.reverse | .kMask => lm | _ => []⟩
  let u8 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kRem => ll | .kMask => lm | _ => []⟩
  let u9 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kIn => p2 | .kRem => ll | .kMask => lm | _ => []⟩
  let u10 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => ls | .kRem => ll | .kMask => lm | .kTmp => lo.reverse | _ => []⟩
  let u11 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => ls | .kRem => ll | .kMask => lm | .kCnt => lo | _ => []⟩
  let u12 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kRem => ll | .kMask => lm | .kCnt => lo | .kStep => ls.reverse | _ => []⟩
  let u13 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, decide (x.1.2 ≠ 0), false), fun k => match k with | .kMask => lm | .kRem => ll | .kCnt => lo | .kStep => ls.reverse | _ => []⟩
  have r01 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msSetOuter) u0 1 0 S u1 :=
    msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0, initStore]⟩) (by rw [ms_ws]; simp [u0, initStore]) (by rw [ms_ws]; simp [u1])
  have r12 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kIn MsK.kTmp))) u1 (2 * p1.length + 3) 0 S u2 :=
    runsWithin_congr_end (lsPopPairLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg) MsK.kIn MsK.kTmp (by decide) p1 p2 S u1.stk rfl (by rw [ms_ws]; simp [u1, hp1_len]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u1]⟩)
  have r23 := msTransfer (src := MsK.kTmp) (dst := MsK.kRes) (by decide) (s := u2) (t := u3) (T := 2 * p1.length + 2) (S := S) (by simp [u2]) (by rw [ms_ws]; simp [u2, hp1_len]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u2]⟩)
  have r34 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msSetOuter) u3 1 0 S u4 :=
    msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩) (by rw [ms_ws]; simp [u3, hp1_len]; omega) (by rw [ms_ws]; simp [u4, hp1_len]; omega)
  have r45 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kRes MsK.kTmp))) u4 (2 * lm.length + 3) 0 S u5 :=
    runsWithin_congr_end (lsPopPairLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg) MsK.kRes MsK.kTmp (by decide) lm ll S u4.stk rfl (by rw [ms_ws]; simp [u4, hp1_len]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u4]⟩)
  have r56 := msTransfer (src := MsK.kTmp) (dst := MsK.kMask) (by decide) (s := u5) (t := u6) (T := 2 * lm.length + 2) (S := S) (by simp [u5]) (by rw [ms_ws]; simp [u5]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u5]⟩)
  have r67 := msTransfer (src := MsK.kRes) (dst := MsK.kTmp) (by decide) (s := u6) (t := u7) (T := 2 * ll.length + 2) (S := S) (by simp [u6]) (by rw [ms_ws]; simp [u6]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u6]⟩)
  have r78 := msTransfer (src := MsK.kTmp) (dst := MsK.kRem) (by decide) (s := u7) (t := u8) (T := 2 * ll.length + 2) (S := S) (by simp [u7]) (by rw [ms_ws]; simp [u7]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u7]⟩)
  have r89 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msSetOuter) u8 1 0 S u9 :=
    msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩) (by rw [ms_ws]; simp [u8]; omega) (by rw [ms_ws]; simp [u9]; omega)
  have r910 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.1) (.act (lsPopPairStep MsK.kIn MsK.kTmp))) u9 (2 * lo.length + 3) 0 S u10 :=
    runsWithin_congr_end (lsPopPairLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg) MsK.kIn MsK.kTmp (by decide) lo ls S u9.stk rfl (by rw [ms_ws]; simp [u9]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u9]⟩)
  have r1011 := msTransfer (src := MsK.kTmp) (dst := MsK.kCnt) (by decide) (s := u10) (t := u11) (T := 2 * lo.length + 2) (S := S) (by simp [u10]) (by rw [ms_ws]; simp [u10]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u10]⟩)
  have r1112 := msTransfer (src := MsK.kIn) (dst := MsK.kStep) (by decide) (s := u11) (t := u12) (T := 2 * ls.length + 2) (S := S) (by simp [u11]) (by rw [ms_ws]; simp [u11]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u11]⟩)
  have r1213 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msPeekRem) u12 1 0 S u13 :=
    msAct ((Store.mk.injEq ..).mpr ⟨by simp [u12, ll, natEnc_head?_isSome], funext fun k => by cases k <;> rfl⟩) (by rw [ms_ws]; simp [u12]; omega) (by rw [ms_ws]; simp [u13]; omega)
  refine (rw_seq_flat r01 (rw_seq_flat r12 (rw_seq_flat r23 (rw_seq_flat r34 (rw_seq_flat r45
    (rw_seq_flat r56 (rw_seq_flat r67 (rw_seq_flat r78 (rw_seq_flat r89 (rw_seq_flat r910
    (rw_seq_flat r1011 (rw_seq_flat r1112 r1213)))))))))))).mono (by omega) le_rfl le_rfl

private lemma msFinish_spec (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) msFinishProg
      ⟨(none, none, false, false), fun k => match k with
        | .kMask => (natEnc x.1.1).drop x.1.2 | .kCnt => natEnc (strideEndCnt x.1.2 x.2.1 x.2.2)
        | .kStep => (natEnc x.2.2).reverse | .kRes => (markStridePrefix (natEnc x.1.1) x.1.2 x.2.1 x.2.2).reverse | _ => []⟩
      (4 * x.1.2 + 6 * (natEnc x.1.1).length + 2 * (natEnc x.2.1).length + 4 * (natEnc x.2.2).length + 12)
      0
      (3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
        (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6)
      (haltStore MsK.kOut (none, none, false, false)
        ((natEnc (bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2))).map (Equiv.refl Bool))) := by
  set lm := natEnc x.1.1; set ll := natEnc x.1.2; set lo := natEnc x.2.1; set ls := natEnc x.2.2
  set S := 3 * lm.length + x.1.2 + 2 * ll.length + lo.length + 3 * ls.length + 6
  let rawOut := markStrideAux lm x.1.2 x.2.1 x.2.2
  have hrawLen : rawOut.length ≤ lm.length + x.1.2 := by
    have := markStrideAux_length lm x.1.2 x.2.1 x.2.2; dsimp only [rawOut]; omega
  have hendLen : (natEnc (strideEndCnt x.1.2 x.2.1 x.2.2)).length ≤ lo.length + ls.length := by
    have hle := natEnc_length_mono (strideEndCnt_le x.1.2 x.2.1 x.2.2)
    rcases le_or_gt x.2.1 x.2.2 with h | h
    · rw [Nat.max_eq_right h] at hle; exact le_trans hle (Nat.le_add_left _ _)
    · rw [Nat.max_eq_left (by omega)] at hle; exact le_trans hle (Nat.le_add_right _ _)
  have hpreLen : (markStridePrefix lm x.1.2 x.2.1 x.2.2).length + (lm.drop x.1.2).length = rawOut.length := by
    have := congrArg List.length (markStridePrefix_append_drop lm x.1.2 x.2.1 x.2.2)
    rw [List.length_append] at this; exact this
  let u14 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm.drop x.1.2 | .kCnt => natEnc (strideEndCnt x.1.2 x.2.1 x.2.2) | .kStep => ls.reverse | .kRes => (markStridePrefix lm x.1.2 x.2.1 x.2.2).reverse | _ => []⟩
  let u15 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm.drop x.1.2 | .kStep => ls.reverse | .kRes => (markStridePrefix lm x.1.2 x.2.1 x.2.2).reverse | _ => []⟩
  let u16 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm.drop x.1.2 | .kRes => (markStridePrefix lm x.1.2 x.2.1 x.2.2).reverse | _ => []⟩
  let u17 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kRes => rawOut.reverse | _ => []⟩
  let u18 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kRes => rawOut.reverse | _ => []⟩
  let u19 : Store (fun _ : MsK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kRes => stripLeadingFalse rawOut.reverse | _ => []⟩
  let u20 : Store (fun _ : MsK => Bool) Lsσ := haltStore MsK.kOut (none, none, false, false) ((natEnc (bitsToNat rawOut)).map (Equiv.refl Bool))
  have r1415 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (clearStackProg MsK.kCnt lsSl) u14 (2 * (lo.length + ls.length) + 2) 0 S u15 :=
    runsWithin_congr_end ((clearStackProg_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (body := fun _ => msProg)
      MsK.kCnt lsSl u14).mono (by simp [u14]; omega) le_rfl (by rw [ms_ws]; simp [u14]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u14]⟩)
  have r1516 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (clearStackProg MsK.kStep lsSl) u15 (2 * ls.length + 2) 0 S u16 :=
    runsWithin_congr_end ((clearStackProg_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (body := fun _ => msProg)
      MsK.kStep lsSl u15).mono (by simp [u15]) le_rfl (by rw [ms_ws]; simp [u15]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u15]⟩)
  have r1617 := msTransfer (src := MsK.kMask) (dst := MsK.kRes) (by decide) (s := u16) (t := u17) (T := 2 * lm.length + 2) (S := S)
    (by simp [u16]) (by rw [ms_ws]; simp [u16]; omega)
    ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u16]; rw [← List.reverse_append, markStridePrefix_append_drop]⟩)
  have r1718 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.act msSetOuter) u17 1 0 S u18 :=
    msAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩)
      (by rw [ms_ws]; simp [u17]; omega) (by rw [ms_ws]; simp [u18]; omega)
  have r1819 : RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) (.loop (fun v => v.2.2.1) (.act (lsStripStep MsK.kRes))) u18 (2 * (lm.length + x.1.2) + 3) 0 S u19 :=
    runsWithin_congr_end ((lsStripLoop_spec (k₀ := MsK.kIn) (k₁ := MsK.kOut) (fun _ => msProg)
      MsK.kRes rawOut.reverse S u18.stk rfl (by rw [ms_ws]; simp [u18]; omega)).mono (by simp; omega) le_rfl le_rfl)
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u18]⟩)
  have hstLen : (stripLeadingFalse rawOut.reverse).length ≤ rawOut.length := by
    rw [show (stripLeadingFalse rawOut.reverse).length = (stripTrailingFalse rawOut).length by rw [← stripLeadingFalse_reverse, List.length_reverse]]
    exact stripTrailingFalse_length_le rawOut
  have r1920 := msTransfer (src := MsK.kRes) (dst := MsK.kOut) (by decide) (s := u19) (t := u20) (T := 2 * (lm.length + x.1.2) + 2) (S := S)
    (by simp [u19]; omega) (by rw [ms_ws]; simp [u19]; omega)
    ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u19]; rw [stripLeadingFalse_reverse, ← natEnc_bitsToNat]⟩)
  exact (rw_seq_flat r1415 (rw_seq_flat r1516 (rw_seq_flat r1617 (rw_seq_flat r1718 (rw_seq_flat r1819 r1920))))).mono (by omega) le_rfl le_rfl

private lemma msProg_spec (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    RunsWithin MsK.kIn MsK.kOut (fun _ => msProg) msProg
      (initStore MsK.kIn (none, none, false, false) ((nat4Enc x).map (Equiv.refl Bool)))
      (44 * x.1.2 + 30 * (natEnc x.1.1).length + 30 * (natEnc x.1.2).length +
        20 * (natEnc x.2.1).length + 20 * (natEnc x.2.2).length +
        (x.1.2 / (x.2.2 + 1) + 1) * (12 * (natEnc x.2.2).length + 20) + 100)
      0
      (3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
        (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6)
      (haltStore MsK.kOut (none, none, false, false)
        ((natEnc (bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2))).map (Equiv.refl Bool))) := by
  have r1 := msUnpack_spec x
  have r2 := msOuter_spec x x.1.2 x.2.1 (natEnc x.1.1) [] le_rfl (le_max_left _ _) (by simp)
  have hcf1 := lsCountFalses_le (natEnc x.1.2); have hcf2 := lsCountFalses_le (natEnc x.2.1)
  have hmul := Nat.mul_le_mul_right (12 * (natEnc x.2.2).length + 20) (strideReloads_le x.1.2 x.2.1 x.2.2)
  have hu1 : (⟨(none, none, decide (x.1.2 ≠ 0), false), fun k => match k with
      | .kMask => natEnc x.1.1 | .kRem => natEnc x.1.2 | .kCnt => natEnc x.2.1
      | .kStep => (natEnc x.2.2).reverse | _ => []⟩ : Store (fun _ : MsK => Bool) Lsσ) =
      ⟨(none, none, decide (x.1.2 ≠ 0), false), fun k => match k with
        | .kMask => natEnc x.1.1 | .kRem => natEnc x.1.2 | .kCnt => natEnc x.2.1
        | .kStep => (natEnc x.2.2).reverse | .kRes => [] | _ => []⟩ :=
    (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
  have hu2 : (⟨(none, none, false, false), fun k => match k with
      | .kMask => (natEnc x.1.1).drop x.1.2 | .kCnt => natEnc (strideEndCnt x.1.2 x.2.1 x.2.2)
      | .kStep => (natEnc x.2.2).reverse | .kRes => (markStridePrefix (natEnc x.1.1) x.1.2 x.2.1 x.2.2).reverse ++ [] | _ => []⟩ :
      Store (fun _ : MsK => Bool) Lsσ) =
      ⟨(none, none, false, false), fun k => match k with
        | .kMask => (natEnc x.1.1).drop x.1.2 | .kCnt => natEnc (strideEndCnt x.1.2 x.2.1 x.2.2)
        | .kStep => (natEnc x.2.2).reverse | .kRes => (markStridePrefix (natEnc x.1.1) x.1.2 x.2.1 x.2.2).reverse | _ => []⟩ :=
    (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩
  rw [hu1] at r1
  exact (rw_seq_flat r1 (rw_seq_flat (runsWithin_congr_end r2 hu2) (msFinish_spec x))).mono (by omega) le_rfl le_rfl

/-- Core single-pass `StackProg` machine for `((mask, len), (offset, stepM1)) ↦
bitsToNat (markStrideAux (natEnc mask) len offset stepM1)`. -/
private noncomputable def tmMarkStrideCore :
    TM2Spec nat4Enc natEnc (fun x => bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2)) :=
  TM2Spec.of_stackProg (K := MsK) (Γ := fun _ => Bool) (σ := Lsσ) (P := Unit)
    nat4Enc natEnc (fun x => bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2))
    MsK.kIn MsK.kOut (none, none, false, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => msProg) ()
    (fun _ => msProg_noPush) (fun _ => msProg_noPop)
    (fun x => 44 * x.1.2 + 30 * (natEnc x.1.1).length + 30 * (natEnc x.1.2).length +
      20 * (natEnc x.2.1).length + 20 * (natEnc x.2.2).length +
      (x.1.2 / (x.2.2 + 1) + 1) * (12 * (natEnc x.2.2).length + 20) + 100)
    0
    (fun x => 3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
      (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6)
    msProg_spec

private lemma tmMarkStrideCore_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmMarkStrideCore.timeOf x =
      44 * x.1.2 + 30 * (natEnc x.1.1).length + 30 * (natEnc x.1.2).length +
      20 * (natEnc x.2.1).length + 20 * (natEnc x.2.2).length +
      (x.1.2 / (x.2.2 + 1) + 1) * (12 * (natEnc x.2.2).length + 20) + 102 ∧
    tmMarkStrideCore.spaceOf x =
      3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
      (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 7 +
      (nat4Enc x).length + (natEnc (bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2))).length := by
  exact ⟨rfl, by
    change 3 * (natEnc x.1.1).length + x.1.2 + 2 * (natEnc x.1.2).length +
      (natEnc x.2.1).length + 3 * (natEnc x.2.2).length + 6 + 0 + 1 +
      (nat4Enc x).length + (natEnc (bitsToNat (markStrideAux (natEnc x.1.1) x.1.2 x.2.1 x.2.2))).length = _
    omega⟩

attribute [irreducible] tmMarkStrideCore

/-- **Paper Algorithm 2 Single-Pass Linear-Scan Stride Marker (`tmMarkStride`)**:
Given `((mask, len), (offset, step))` encoded by `nat4Enc`, marks bits `offset, offset + step, ... < len`
in ONE linear pass via a canonical LSB-first binary decrement counter. -/
noncomputable def tmMarkStride :
    TM2Spec nat4Enc natEnc (fun x => markStrideMask x.1.1 x.1.2 x.2.1 x.2.2) :=
  let mP4 := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mP3 := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mP1 := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mStep0 : TM2Spec nat4Enc boolBitEnc (fun x => decide (x.2.2 = 0)) :=
    TM2Spec.comp (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq
  let mStepM1 : TM2Spec nat4Enc natEnc (fun x => x.2.2 - 1) :=
    TM2Spec.comp (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub
  let mPrep : TM2Spec nat4Enc nat4Enc (fun x => (x.1, (x.2.1, x.2.2 - 1))) :=
    TM2Spec.pair (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.pair mP3 mStepM1)
  let raw := TM2Spec.cond mStep0 mP1 (TM2Spec.comp mPrep tmMarkStrideCore)
  raw.weaken (fun x => by unfold markStrideMask; by_cases h : x.2.2 = 0 <;> simp [h])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma ls_nat2_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma ls_nat4_len (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc x).length =
      4 * (natEnc x.1.1).length + 2 * (natEnc x.1.2).length +
      2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-- **Exact Paper Algorithm 2 single-pass time and working-space bounds for `tmMarkStride`**:
For any `1 ≤ step`:
- Time: `O(len + |mask| + (len / step + 1) * (Nat.log 2 step + 1) + |offset| + 1)`.
- Space: `O(len + |mask| + |offset| + |step| + 1)`. -/
theorem tmMarkStride_cost {mask len offset step : ℕ} (hstep : 1 ≤ step) :
    let x := ((mask, len), (offset, step))
    tmMarkStride.timeOf x ≤
      120000 * (len + (natEnc mask).length + (len / step + 1) * (Nat.log 2 step + 1) +
        (natEnc offset).length + 1) ∧
    tmMarkStride.spaceOf x ≤
      15000 * (len + (natEnc mask).length + (natEnc offset).length + (natEnc step).length + 1) := by
  intro x
  let mP4 := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mP3 := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mP1 := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mStep0 := TM2Spec.comp (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq
  let mStepM1 := TM2Spec.comp (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub
  let mPrep := TM2Spec.pair (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.pair mP3 mStepM1)
  have hne : step ≠ 0 := by omega
  have hsm1 : step - 1 + 1 = step := by omega
  have hlen_l := natEnc_length_le_self len; have hlen_s := natEnc_length_le_log2_add_one step
  have hlen_sm1 := natEnc_length_sub_le step 1
  have hlog_le : (natEnc step).length ≤ (len / step + 1) * (Nat.log 2 step + 1) := by
    have := Nat.mul_le_mul_right (Nat.log 2 step + 1) (Nat.le_add_left 1 (len / step)); omega
  have houtL : (natEnc (markStrideMask mask len offset step)).length ≤ (natEnc mask).length + len :=
    le_trans (natEnc_length_markStrideMask_le mask len offset step) (by omega)
  have hcoreOutL : (natEnc (bitsToNat (markStrideAux (natEnc mask) len offset (step - 1)))).length ≤ (natEnc mask).length + len := by
    rw [show bitsToNat (markStrideAux (natEnc mask) len offset (step - 1)) = markStrideMask mask len offset step by unfold markStrideMask; simp [hne]]
    exact houtL
  set W := (natEnc mask).length + (natEnc len).length + (natEnc offset).length + (natEnc step).length + 1
  have hxL : (nat4Enc x).length ≤ 8 * W := by simp only [x, ls_nat4_len]; dsimp only [W]; omega
  have hxpL : (nat4Enc ((mask, len), (offset, step - 1))).length ≤ 8 * W := by simp only [ls_nat4_len]; dsimp only [W]; omega
  have hP4t : mP4.timeOf x ≤ 200 * W := by
    have h := tm2Spec_comp_timeOf (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x
    simp only [tm2Spec_snd_timeOf, x, ls_nat4_len, ls_nat2_len] at h
    exact le_trans (le_of_eq h) (by dsimp only [x, W]; omega)
  have hP4s : mP4.spaceOf x ≤ 100 * W := by
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x
    simp only [tm2Spec_snd_spaceOf, ls_nat2_len] at h
    exact le_trans h (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hxL ⊢; omega)
  have hP3t : mP3.timeOf x ≤ 200 * W := by
    have h := tm2Spec_comp_timeOf (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, ls_nat2_len] at h
    exact le_trans (le_of_eq h) (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hxL ⊢; omega)
  have hP3s : mP3.spaceOf x ≤ 100 * W := by
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x
    simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, ls_nat2_len] at h
    exact le_trans h (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hxL ⊢; omega)
  have hS0t : mStep0.timeOf x ≤ 2500 * W := by
    have h1 := tm2Spec_comp_timeOf (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq x
    have h2 := tm2Spec_pair_timeOf mP4 (TM2Spec.const nat4Enc natEnc 0) x
    have heq := tmNatEq_timeOf_le (step, 0)
    simp only [tm2Spec_const_timeOf, ls_nat2_len, natEnc_length_zero, boolBitEnc, List.length_cons, List.length_nil] at h1 h2 heq
    exact le_trans (le_of_eq h1) (by rw [h2]; dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hP4t hxL ⊢; omega)
  have hS0s : mStep0.spaceOf x ≤ 400 * W := by
    have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq x
    have h2 := tm2Spec_pair_spaceOf_le mP4 (TM2Spec.const nat4Enc natEnc 0) x
    have heq := tmNatEq_spaceOf_le (step, 0)
    simp only [tm2Spec_const_spaceOf, ls_nat2_len, natEnc_length_zero, boolBitEnc, List.length_cons, List.length_nil] at h1 h2 heq
    exact le_trans h1 (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hP4s hxL h2 ⊢; omega)
  have hSM1t : mStepM1.timeOf x ≤ 2500 * W := by
    have h1 := tm2Spec_comp_timeOf (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub x
    have h2 := tm2Spec_pair_timeOf mP4 (TM2Spec.const nat4Enc natEnc 1) x
    have hsub := tmNatSub_timeOf_le (step, 1)
    simp only [tm2Spec_const_timeOf, ls_nat2_len, natEnc_length_one] at h1 h2 hsub
    exact le_trans (le_of_eq h1) (by rw [h2]; dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hP4t hxL hlen_sm1 ⊢; omega)
  have hSM1s : mStepM1.spaceOf x ≤ 400 * W := by
    have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mP4 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub x
    have h2 := tm2Spec_pair_spaceOf_le mP4 (TM2Spec.const nat4Enc natEnc 1) x
    have hsub := tmNatSub_spaceOf_le (step, 1)
    simp only [tm2Spec_const_spaceOf, ls_nat2_len, natEnc_length_one] at h1 h2 hsub
    exact le_trans h1 (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hP4s hxL h2 hlen_sm1 ⊢; omega)
  have hPrept : mPrep.timeOf x ≤ 15000 * W := by
    have h1 := tm2Spec_pair_timeOf (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.pair mP3 mStepM1) x
    have h2 := tm2Spec_pair_timeOf mP3 mStepM1 x
    simp only [tm2Spec_fst_timeOf, ls_nat2_len] at h1 h2
    exact le_trans (le_of_eq h1) (by rw [h2]; dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hxL hP3t hSM1t hlen_sm1 ⊢; omega)
  have hPreps : mPrep.spaceOf x ≤ 1500 * W := by
    have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.pair mP3 mStepM1) x
    have h2 := tm2Spec_pair_spaceOf_le mP3 mStepM1 x
    simp only [tm2Spec_fst_spaceOf, ls_nat2_len] at h1 h2
    exact le_trans h1 (by dsimp only [nat4Enc] at hxL; dsimp only [x, W] at hxL hP3s hSM1s h2 hlen_sm1 ⊢; omega)
  have hCore := tmMarkStrideCore_cost ((mask, len), (offset, step - 1))
  dsimp only at hCore
  have hCoreT : tmMarkStrideCore.timeOf ((mask, len), (offset, step - 1)) ≤
      44 * len + 30 * (natEnc mask).length + 30 * (natEnc len).length +
      20 * (natEnc offset).length + 20 * (natEnc step).length +
      32 * ((len / step + 1) * (Nat.log 2 step + 1)) + 102 := by
    rw [hCore.1, hsm1]
    have h2 := Nat.mul_le_mul_left (len / step + 1)
      (by omega : 12 * (natEnc (step - 1)).length + 20 ≤ 32 * (Nat.log 2 step + 1))
    have h3 : (len / step + 1) * (32 * (Nat.log 2 step + 1)) = 32 * ((len / step + 1) * (Nat.log 2 step + 1)) := by ring
    omega
  have hCoreS : tmMarkStrideCore.spaceOf ((mask, len), (offset, step - 1)) ≤
      3 * len + 4 * (natEnc mask).length + 2 * (natEnc len).length +
      (natEnc offset).length + 3 * (natEnc step).length + 8 * W + 7 := by
    rw [hCore.2]; omega
  have hCompT : (TM2Spec.comp mPrep tmMarkStrideCore).timeOf x ≤
      2 * (15000 * W) + 2 * tmMarkStrideCore.timeOf ((mask, len), (offset, step - 1)) +
      4 * (nat4Enc x).length + 4 * (nat4Enc ((mask, len), (offset, step - 1))).length +
      4 * ((natEnc mask).length + len) + 18 := by
    have h := tm2Spec_comp_timeOf mPrep tmMarkStrideCore x
    dsimp only [x, nat4Enc, nat2Enc] at h hPrept hxL hxpL ⊢
    exact le_trans (le_of_eq h) (by omega)
  have hCompS : (TM2Spec.comp mPrep tmMarkStrideCore).spaceOf x ≤
      1500 * W + tmMarkStrideCore.spaceOf ((mask, len), (offset, step - 1)) +
      2 * (nat4Enc x).length + (nat4Enc ((mask, len), (offset, step - 1))).length +
      2 * ((natEnc mask).length + len) + 1 := by
    have h := tm2Spec_comp_spaceOf_le mPrep tmMarkStrideCore x
    dsimp only [x, nat4Enc, nat2Enc] at h hPreps hxL hxpL ⊢
    exact le_trans h (by omega)
  constructor
  · have h := tm2Spec_cond_timeOf mStep0 mP1 (TM2Spec.comp mPrep tmMarkStrideCore) x
    simp only [x, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only [x, W, nat4Enc, nat2Enc] at h hxL hxpL hS0t hCoreT hCompT ⊢
    exact le_trans (le_of_eq h) (by omega)
  · have h := tm2Spec_cond_spaceOf_le mStep0 mP1 (TM2Spec.comp mPrep tmMarkStrideCore) x
    simp only [x, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only [x, W, nat4Enc, nat2Enc] at h hxL hxpL hS0s hCoreS hCompS ⊢
    exact le_trans h (by omega)

/-- **Linear `O(len + 1)` single-pass corollary**: when `2 ≤ step`, `offset ≤ len`,
`(natEnc mask).length ≤ len`, and `Nat.log 2 step ≤ len` (e.g. `step ≤ len + 1`),
`tmMarkStride` runs in `O(len + 1)` bit operations and `O(len + 1)` working space. -/
theorem tmMarkStride_linear_cost {mask len offset step : ℕ}
    (hstep : 2 ≤ step) (hmask : (natEnc mask).length ≤ len)
    (hoff : offset ≤ len) (hlog : Nat.log 2 step ≤ len) :
    let x := ((mask, len), (offset, step))
    tmMarkStride.timeOf x ≤ 600000 * (len + 1) ∧
    tmMarkStride.spaceOf x ≤ 75000 * (len + 1) := by
  intro x
  have hc := tmMarkStride_cost (mask := mask) (len := len) (offset := offset) (by omega : 1 ≤ step)
  have hlog_le_step : Nat.log 2 step + 1 ≤ step := by
    have h1 := natEnc_length_eq_log2_add_one (by omega : step ≠ 0)
    have h2 := natEnc_length_le_self step; omega
  have hdiv : (len / step) * (Nat.log 2 step + 1) ≤ len :=
    le_trans (Nat.mul_le_mul_left _ hlog_le_step) (Nat.div_mul_le_self len step)
  have hprod : (len / step + 1) * (Nat.log 2 step + 1) ≤ 2 * len + 1 := by
    have : (len / step + 1) * (Nat.log 2 step + 1) = (len / step) * (Nat.log 2 step + 1) + (Nat.log 2 step + 1) := by ring
    omega
  have hoffL : (natEnc offset).length ≤ len := le_trans (natEnc_length_le_self offset) hoff
  have hstepL : (natEnc step).length ≤ len + 1 := le_trans (natEnc_length_le_log2_add_one step) (by omega)
  exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩

/-- **Segmented-sieve `O(S + 1)` pass corollary**: for any `1 ≤ step ≤ S`, `len ≤ S + 1`,
`(natEnc mask).length ≤ S + 1`, and `offset ≤ S + 1` (including short final segments where
`len < step ≤ S`), `tmMarkStride` runs in `O(S + 1)` bit time and `O(S + 1)` space. -/
theorem tmMarkStride_sieve_cost {mask len offset step S : ℕ}
    (hstep1 : 1 ≤ step) (hstepS : step ≤ S) (hlen : len ≤ S + 1)
    (hmask : (natEnc mask).length ≤ S + 1) (hoff : offset ≤ S + 1) :
    let x := ((mask, len), (offset, step))
    tmMarkStride.timeOf x ≤ 720000 * (S + 1) ∧
    tmMarkStride.spaceOf x ≤ 75000 * (S + 1) := by
  intro x
  have hc := tmMarkStride_cost (mask := mask) (len := len) (offset := offset) hstep1
  have hlog_le_step : Nat.log 2 step + 1 ≤ step := by
    have h1 := natEnc_length_eq_log2_add_one (by omega : step ≠ 0)
    have h2 := natEnc_length_le_self step; omega
  have hdiv : (len / step) * (Nat.log 2 step + 1) ≤ len :=
    le_trans (Nat.mul_le_mul_left _ hlog_le_step) (Nat.div_mul_le_self len step)
  have hprod : (len / step + 1) * (Nat.log 2 step + 1) ≤ 2 * (S + 1) := by
    have : (len / step + 1) * (Nat.log 2 step + 1) = (len / step) * (Nat.log 2 step + 1) + (Nat.log 2 step + 1) := by ring
    omega
  have hoffL : (natEnc offset).length ≤ S + 1 := le_trans (natEnc_length_le_self offset) hoff
  have hstepL : (natEnc step).length ≤ S + 1 := le_trans (natEnc_length_le_self step) (by omega)
  exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩

attribute [irreducible] tmMarkStride

end PrimeDirichletTM2.TM2.ArithSubroutines
