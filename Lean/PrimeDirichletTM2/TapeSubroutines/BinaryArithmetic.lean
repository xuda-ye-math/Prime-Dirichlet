import PrimeDirichletTM2.StackMachine.PairAndConditional
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

/-!
# Binary Arithmetic & Structural `TM2Spec` Primitives

Provides a tight-space, reusable library of `TM2Spec` primitives over Mathlib's canonical stripped
LSB-first binary encoding `natEnc := Computability.encodingNatBool.encode`, `boolBitEnc`,
`pairBitEnc`, `sumBitEnc`, and `listBitEnc`:

1. Exact LSB-first bit-list algebra for `natEnc` (`bitsToNat`, `stripTrailingFalse`,
   `stripLeadingFalse`, exact length `Nat.size`, bounds on `+`, `-`, `*`, `/`, `%`, `^^^`).
2. `TM2Spec` exact cost-unfolding lemmas, loop wrappers (`tmCastEnc`, `tmLoopBounded`,
   `loopTrace_of_measure`), bit-prepending (`tmInl`, `tmInr`, `tmBoolNot`), and structural tuple &
   list combinators (`tmPairSwap`, `tmPairAssocL`, `tmPairAssocR`, `tmPairFst`, `tmPairSnd`,
   `tmListNil`, `tmListCons`, `tmListIsNil`, `tmListUncons`).
3. Core linear-time `StackProg`-backed binary arithmetic primitives (`tmNatAdd`, `tmNatSub`,
   `tmNatXor`, `tmNatEq`, `tmNatLe`, `tmNatLt`, `tmNatShiftL1`, `tmNatShiftR1`, `tmNatMod2`,
   `tmNatBitLen`) in $O(|a| + |b| + 1)$ time and $O(|a| + |b| + 1)$ space.
4. Fast-mul & composite `TM2Spec` arithmetic primitives (`tmNatMul`, `tmNatLog2`, `tmNatDivMod`,
   `tmNatISqrt`, `tmNatPowMod`, `tmNatGcd`) with clean `*_timeOf_le` and `*_spaceOf_le` lemmas.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg

namespace PrimeDirichletTM2.TM2.TapeSubroutines

/-! ## Section 1: Exact LSB-First Bit-List Algebra for `natEnc` -/

/-- Canonical stripped LSB-first binary encoding of `ℕ` (`0 ↦ []`, `1 ↦ [true]`, `2 ↦ [false, true]`). -/
abbrev natEnc : ℕ → List Bool := Computability.encodingNatBool.encode

/-- Interpret an arbitrary LSB-first bit list as a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Strip trailing `false` bits from an LSB-first bit list to obtain canonical stripped form. -/
def stripTrailingFalse : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match stripTrailingFalse bs with
    | [] => if b then [true] else []
    | rs => b :: rs

/-- Strip leading `false` bits from an MSB-first bit list. -/
def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: bs => stripLeadingFalse bs
  | true :: bs => true :: bs

lemma natEnc_zero : natEnc 0 = [] := rfl

lemma natEnc_one : natEnc 1 = [true] := rfl

private lemma encodePosNum_eq_cons_div_mod (p : PosNum) :
    encodePosNum p = decide ((p : ℕ) % 2 = 1) :: natEnc ((p : ℕ) / 2) := by
  cases p with
  | one => rfl
  | bit0 q =>
    have hval : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    have hmod : ((PosNum.bit0 q : PosNum) : ℕ) % 2 = 0 := by omega
    have hdiv : ((PosNum.bit0 q : PosNum) : ℕ) / 2 = (q : ℕ) := by omega
    have hq : natEnc (q : ℕ) = encodePosNum q := by
      change encodeNum ((q : ℕ) : Num) = encodePosNum q
      rw [PosNum.of_to_nat q]; rfl
    rw [encodePosNum, hmod, hdiv, hq]; rfl
  | bit1 q =>
    have hval : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
      simp [PosNum.cast_bit1, two_mul]
    have hmod : ((PosNum.bit1 q : PosNum) : ℕ) % 2 = 1 := by omega
    have hdiv : ((PosNum.bit1 q : PosNum) : ℕ) / 2 = (q : ℕ) := by omega
    have hq : natEnc (q : ℕ) = encodePosNum q := by
      change encodeNum ((q : ℕ) : Num) = encodePosNum q
      rw [PosNum.of_to_nat q]; rfl
    rw [encodePosNum, hmod, hdiv, hq]; rfl

/-- Recursive LSB-first characterization of `natEnc n` for every `n ≠ 0`. -/
theorem natEnc_cons_div_mod {n : ℕ} (hn : n ≠ 0) :
    natEnc n = decide (n % 2 = 1) :: natEnc (n / 2) := by
  change encodeNum (n : Num) = _
  cases hnum : (n : Num) with
  | zero =>
    have hn0 : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this
    exact absurd hn0 hn
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this.symm
    simpa [encodeNum, hp] using encodePosNum_eq_cons_div_mod p

theorem natEnc_eq_nil_iff {n : ℕ} : natEnc n = [] ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    rw [natEnc_cons_div_mod hn] at h
    cases h
  · rintro rfl; rfl

theorem natEnc_bit (n : ℕ) (b : Bool) (h : n ≠ 0 ∨ b = true) :
    natEnc (2 * n + if b then 1 else 0) = b :: natEnc n := by
  have hne : 2 * n + (if b then 1 else 0) ≠ 0 := by
    cases b with
    | false =>
      rcases h with hn | hb
      · omega
      · cases hb
    | true => simp
  rw [natEnc_cons_div_mod hne]
  cases b with
  | false =>
    have hmod : (2 * n + (if false then 1 else 0)) % 2 = 0 := by simp
    have hdiv : (2 * n + (if false then 1 else 0)) / 2 = n := by simp
    rw [hmod, hdiv]; rfl
  | true =>
    have hmod : (2 * n + (if true then 1 else 0)) % 2 = 1 := by simp
    have hdiv : (2 * n + (if true then 1 else 0)) / 2 = n := by simp; omega
    rw [hmod, hdiv]; rfl

theorem natEnc_two_mul {n : ℕ} (hn : n ≠ 0) : natEnc (2 * n) = false :: natEnc n := by
  simpa using natEnc_bit n false (.inl hn)

theorem natEnc_two_mul_add_one (n : ℕ) : natEnc (2 * n + 1) = true :: natEnc n := by
  simpa using natEnc_bit n true (.inr rfl)

theorem natEnc_div_two (n : ℕ) : natEnc (n / 2) = (natEnc n).tail := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [natEnc_cons_div_mod hn]; rfl

theorem natEnc_head?_eq (n : ℕ) :
    (natEnc n).head?.getD false = decide (n % 2 = 1) := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [natEnc_cons_div_mod hn]; rfl

theorem natEnc_length_zero : (natEnc 0).length = 0 := rfl

theorem natEnc_length_one : (natEnc 1).length = 1 := rfl

theorem natEnc_length_pos_iff {n : ℕ} : 0 < (natEnc n).length ↔ n ≠ 0 := by
  rw [List.length_pos_iff, ne_eq, natEnc_eq_nil_iff]

theorem lt_two_pow_natEnc_length (n : ℕ) : n < 2 ^ (natEnc n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [natEnc_zero]
    · rw [natEnc_cons_div_mod hn, List.length_cons, Nat.pow_succ]
      have h1 := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega

theorem two_pow_natEnc_length_sub_one_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ((natEnc n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [natEnc_cons_div_mod hn, List.length_cons]
    by_cases hdiv : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst hn1; simp [natEnc_zero]
    · have hih := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) hdiv
      have hpos : 0 < (natEnc (n / 2)).length := natEnc_length_pos_iff.mpr hdiv
      have hsub : (natEnc (n / 2)).length + 1 - 1 = (natEnc (n / 2)).length - 1 + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega

/-- Exact encoded bit-length equals Mathlib's `Nat.size n`. -/
theorem natEnc_length (n : ℕ) : (natEnc n).length = Nat.size n := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_zero]
  · have hle : Nat.size n ≤ (natEnc n).length := Nat.size_le.mpr (lt_two_pow_natEnc_length n)
    have hge : (natEnc n).length ≤ Nat.size n := by
      have h1 : 2 ^ ((natEnc n).length - 1) ≤ n := two_pow_natEnc_length_sub_one_le hn
      have h2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
      have hlt : (natEnc n).length - 1 < Nat.size n :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
      omega
    omega

theorem natEnc_length_le_log2_add_one (n : ℕ) : (natEnc n).length ≤ Nat.log 2 n + 1 := by
  rw [natEnc_length]
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)

theorem natEnc_length_eq_log2_add_one {n : ℕ} (hn : n ≠ 0) :
    (natEnc n).length = Nat.log 2 n + 1 := by
  have hle := natEnc_length_le_log2_add_one n
  have hge : Nat.log 2 n + 1 ≤ (natEnc n).length := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have h2 : n < 2 ^ (natEnc n).length := lt_two_pow_natEnc_length n
    have hlt : Nat.log 2 n < (natEnc n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
    omega
  omega

theorem natLog2_eq_natEnc_length_sub_one (n : ℕ) :
    Nat.log 2 n = (natEnc n).length - 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_zero]
  · rw [natEnc_length_eq_log2_add_one hn]; omega

theorem natEnc_length_mono {a b : ℕ} (h : a ≤ b) : (natEnc a).length ≤ (natEnc b).length := by
  rw [natEnc_length, natEnc_length]
  exact Nat.size_le_size h

theorem natEnc_length_le_self (n : ℕ) : (natEnc n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [natEnc_zero]
    · rw [natEnc_cons_div_mod hn, List.length_cons]
      have h1 := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega

theorem natEnc_length_add_le (a b : ℕ) :
    (natEnc (a + b)).length ≤ max (natEnc a).length (natEnc b).length + 1 := by
  rw [natEnc_length, Nat.size_le]
  set m := max (natEnc a).length (natEnc b).length
  have ha : a < 2 ^ m := lt_of_lt_of_le (lt_two_pow_natEnc_length a)
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ m := lt_of_lt_of_le (lt_two_pow_natEnc_length b)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [Nat.pow_succ]
  omega

theorem natEnc_length_mul_le (a b : ℕ) :
    (natEnc (a * b)).length ≤ (natEnc a).length + (natEnc b).length := by
  rw [natEnc_length, Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_natEnc_length a) (lt_two_pow_natEnc_length b)

theorem natEnc_length_sub_le (a b : ℕ) : (natEnc (a - b)).length ≤ (natEnc a).length :=
  natEnc_length_mono (Nat.sub_le a b)

theorem natEnc_length_div_le (a b : ℕ) : (natEnc (a / b)).length ≤ (natEnc a).length :=
  natEnc_length_mono (Nat.div_le_self a b)

theorem natEnc_length_mod_le (a b : ℕ) : (natEnc (a % b)).length ≤ (natEnc a).length :=
  natEnc_length_mono (Nat.mod_le a b)

theorem natEnc_length_mod_le_right {a b : ℕ} (hb : b ≠ 0) :
    (natEnc (a % b)).length ≤ (natEnc b).length :=
  natEnc_length_mono (le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hb)))

theorem natEnc_length_two_mul_le (n : ℕ) : (natEnc (2 * n)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_zero]
  · rw [natEnc_two_mul hn]; simp

theorem natEnc_length_lt_of_two_mul_lt {a b : ℕ} (h : 2 * a < b) :
    (natEnc a).length < (natEnc b).length := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by omega
    rw [natEnc_length_zero]
    exact natEnc_length_pos_iff.mpr hb
  · have h1 : (natEnc (2 * a)).length ≤ (natEnc b).length := natEnc_length_mono (le_of_lt h)
    rw [natEnc_two_mul ha, List.length_cons] at h1
    omega

/-- Strippedness: the last (MSB) bit of any nonempty `natEnc n` is `true`. -/
theorem natEnc_getLast {n : ℕ} (h : natEnc n ≠ []) : (natEnc n).getLast h = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : n ≠ 0 := fun hz => h (hz ▸ natEnc_zero)
    have hcons := natEnc_cons_div_mod hn
    by_cases hdiv : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst hn1; rfl
    · have htail_ne : natEnc (n / 2) ≠ [] := fun hz => hdiv (natEnc_eq_nil_iff.mp hz)
      have hlast : (decide (n % 2 = 1) :: natEnc (n / 2)).getLast (by simp) =
          (natEnc (n / 2)).getLast htail_ne :=
        List.getLast_cons htail_ne
      calc
        (natEnc n).getLast h = (decide (n % 2 = 1) :: natEnc (n / 2)).getLast (by simp) := by
          congr 1
        _ = (natEnc (n / 2)).getLast htail_ne := hlast
        _ = true := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) htail_ne

@[simp] lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

@[simp] lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

theorem bitsToNat_append (u v : List Bool) :
    bitsToNat (u ++ v) = bitsToNat u + 2 ^ u.length * bitsToNat v := by
  induction u with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, Nat.pow_succ]
    ring

theorem bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bitsToNat_natEnc (n : ℕ) : bitsToNat (natEnc n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [natEnc_cons_div_mod hn, bitsToNat_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

theorem stripTrailingFalse_natEnc (n : ℕ) : stripTrailingFalse (natEnc n) = natEnc n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [natEnc_cons_div_mod hn]
      simp only [stripTrailingFalse, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      cases htail : natEnc (n / 2) with
      | nil =>
        have hdiv0 : n / 2 = 0 := natEnc_eq_nil_iff.mp htail
        have hn1 : n = 1 := by omega
        subst hn1; rfl
      | cons x xs => rfl

theorem natEnc_bitsToNat (l : List Bool) : natEnc (bitsToNat l) = stripTrailingFalse l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsToNat_cons, stripTrailingFalse]
    rw [← ih]
    cases h : natEnc (bitsToNat bs) with
    | nil =>
      have hbs : bitsToNat bs = 0 := natEnc_eq_nil_iff.mp h
      rw [hbs]
      cases b <;> simp [natEnc_zero, natEnc_one]
    | cons x xs =>
      have hbs : bitsToNat bs ≠ 0 := fun hz => by rw [hz, natEnc_zero] at h; cases h
      have hbit := natEnc_bit (bitsToNat bs) b (.inl hbs)
      rw [Nat.add_comm] at hbit
      rw [hbit, h]

theorem bitsToNat_stripTrailingFalse (l : List Bool) :
    bitsToNat (stripTrailingFalse l) = bitsToNat l := by
  rw [← natEnc_bitsToNat, bitsToNat_natEnc]

private lemma stripLeadingFalse_append_true (u v : List Bool) :
    stripLeadingFalse (u ++ true :: v) =
      match stripLeadingFalse u with
      | [] => true :: v
      | r => r ++ true :: v := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simpa [stripLeadingFalse] using ih
    | true => simp [stripLeadingFalse]

private lemma stripLeadingFalse_append_false_of_nil {u : List Bool}
    (hu : stripLeadingFalse u = []) :
    stripLeadingFalse (u ++ [false]) = [] := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => exact ih hu
    | true => simp [stripLeadingFalse] at hu

private lemma stripLeadingFalse_append_false_of_cons {u : List Bool} {x : Bool} {xs : List Bool}
    (hu : stripLeadingFalse u = x :: xs) :
    stripLeadingFalse (u ++ [false]) = (x :: xs) ++ [false] := by
  induction u with
  | nil => simp [stripLeadingFalse] at hu
  | cons b bs ih =>
    cases b with
    | false => exact ih hu
    | true =>
      simp only [stripLeadingFalse, List.cons.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp [stripLeadingFalse]

/-- Reversing an LSB-first list, stripping leading `false`s (MSB-first), and reversing back equals
`stripTrailingFalse`! This connects single-pass MSB-first stack stripping directly to `natEnc`. -/
theorem stripLeadingFalse_reverse (l : List Bool) :
    (stripLeadingFalse l.reverse).reverse = stripTrailingFalse l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.reverse_cons, stripTrailingFalse]
    cases hst : stripLeadingFalse bs.reverse with
    | nil =>
      have htr : stripTrailingFalse bs = [] := by rw [← ih, hst]; rfl
      rw [htr]
      cases b with
      | false =>
        rw [stripLeadingFalse_append_false_of_nil hst]; rfl
      | true =>
        rw [stripLeadingFalse_append_true bs.reverse [], hst]; rfl
    | cons x xs =>
      have htr : stripTrailingFalse bs = (x :: xs).reverse := by rw [← ih, hst]
      have htr_ne : (x :: xs).reverse ≠ [] := by simp
      cases hrev : (x :: xs).reverse with
      | nil => exact absurd hrev htr_ne
      | cons y ys =>
        rw [htr, hrev]
        cases b with
        | false =>
          rw [stripLeadingFalse_append_false_of_cons hst]
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, hrev]
        | true =>
          rw [stripLeadingFalse_append_true bs.reverse [], hst]
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, hrev]

lemma stripLeadingFalse_length_le (l : List Bool) : (stripLeadingFalse l).length ≤ l.length := by
  induction l with
  | nil => simp [stripLeadingFalse]
  | cons b bs ih =>
    cases b with
    | false => simp only [stripLeadingFalse, List.length_cons]; omega
    | true => simp [stripLeadingFalse]

lemma stripTrailingFalse_length_le (l : List Bool) : (stripTrailingFalse l).length ≤ l.length := by
  rw [← stripLeadingFalse_reverse, List.length_reverse]
  simpa [List.length_reverse] using stripLeadingFalse_length_le l.reverse

/-! ## Section 2: `TM2Spec` Exact Cost Formulas, Loop Wrappers & Structural Combinators -/

/-! ### Exact `timeOf` / `spaceOf` Unfolding Lemmas for Core Combinators -/

lemma tm2Spec_weaken_timeOf {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (M : TM2Spec ea eb f) (hfg : ∀ a, f a = g a) (T' S' : α → ℕ)
    (hT : ∀ a, M.timeOf a ≤ T' a) (hS : ∀ a, M.spaceOf a ≤ S' a) (a : α) :
    (M.weaken hfg T' S' hT hS).timeOf a = T' a := rfl

lemma tm2Spec_weaken_spaceOf {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (M : TM2Spec ea eb f) (hfg : ∀ a, f a = g a) (T' S' : α → ℕ)
    (hT : ∀ a, M.timeOf a ≤ T' a) (hS : ∀ a, M.spaceOf a ≤ S' a) (a : α) :
    (M.weaken hfg T' S' hT hS).spaceOf a = S' a := rfl

lemma tm2Spec_id_timeOf {α γ : Type} [Fintype γ] [Inhabited γ] (ea : α → List γ) (a : α) :
    (TM2Spec.id ea).timeOf a = 4 * (ea a).length + 6 := rfl

lemma tm2Spec_id_spaceOf {α γ : Type} [Fintype γ] [Inhabited γ] (ea : α → List γ) (a : α) :
    (TM2Spec.id ea).spaceOf a = 3 * (ea a).length + 1 := by
  change (ea a).length + 0 + 1 + (ea a).length + (ea a).length = _; omega

lemma tm2Spec_const_timeOf {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (c : β) (a : α) :
    (TM2Spec.const ea eb c).timeOf a = 2 * (ea a).length + 5 := rfl

lemma tm2Spec_const_spaceOf {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (c : β) (a : α) :
    (TM2Spec.const ea eb c).spaceOf a = (ea a).length + (eb c).length + 1 := by
  change 0 + 0 + 1 + (ea a).length + (eb c).length = _; omega

lemma tm2Spec_fst_timeOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).timeOf p = 4 * (ea p.1).length + 2 * (eb p.2).length + 10 := rfl

lemma tm2Spec_fst_spaceOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).spaceOf p = 4 * (ea p.1).length + (eb p.2).length + 3 := by
  change (ea p.1).length + 0 + 1 + (pairBitEnc ea eb p).length + (ea p.1).length = _
  rw [pairBitEnc_length]; omega

lemma tm2Spec_snd_timeOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).timeOf p = 2 * (ea p.1).length + 4 * (eb p.2).length + 10 := rfl

lemma tm2Spec_snd_spaceOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).spaceOf p = 2 * (ea p.1).length + 3 * (eb p.2).length + 3 := by
  change (eb p.2).length + 0 + 1 + (pairBitEnc ea eb p).length + (eb p.2).length = _
  rw [pairBitEnc_length]; omega

lemma tm2Spec_comp_timeOf {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (TM2Spec.comp M₁ M₂).timeOf a =
      2 * M₁.timeOf a + 2 * M₂.timeOf (f a) +
        4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 := rfl

lemma tm2Spec_comp_spaceOf {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (TM2Spec.comp M₁ M₂).spaceOf a =
      max (M₁.spaceOf a)
        (max (M₂.spaceOf (f a)) (max (ea a).length (max (eb (f a)).length (ec (g (f a))).length))) +
        1 + (ea a).length + (ec (g (f a))).length := rfl

lemma tm2Spec_comp_spaceOf_le {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      M₁.spaceOf a + M₂.spaceOf (f a) + 2 * (ea a).length + (eb (f a)).length +
        2 * (ec (g (f a))).length + 1 := by
  rw [tm2Spec_comp_spaceOf]; omega

lemma tm2Spec_pair_timeOf {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (TM2Spec.pair M₁ M₂).timeOf a =
      2 * M₁.timeOf a + 2 * M₂.timeOf a +
        6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := rfl

lemma tm2Spec_pair_spaceOf {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (TM2Spec.pair M₁ M₂).spaceOf a =
      max (M₂.spaceOf a + (ea a).length)
        (max (M₁.spaceOf a) (max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length))) +
        1 + (ea a).length + (2 * (eb (f a)).length + 2 + (ec (g a)).length) := by
  change max (M₂.spaceOf a + (ea a).length)
    (max (M₁.spaceOf a) (max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length))) +
    0 + 1 + (ea a).length + (pairBitEnc eb ec (f a, g a)).length = _
  rw [pairBitEnc_length]

lemma tm2Spec_pair_spaceOf_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      M₁.spaceOf a + M₂.spaceOf a + 3 * (ea a).length + 3 * (eb (f a)).length +
        2 * (ec (g a)).length + 3 := by
  rw [tm2Spec_pair_spaceOf]; omega

lemma tm2Spec_cond_timeOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α) :
    (TM2Spec.cond M_test M_t M_f).timeOf a =
      2 * M_test.timeOf a + 2 * (if p a then M_t.timeOf a else M_f.timeOf a) +
        6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 := rfl

lemma tm2Spec_cond_spaceOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a =
      max (M_test.spaceOf a + (ea a).length)
        (max (if p a then M_t.spaceOf a else M_f.spaceOf a)
          (max (2 * (ea a).length) (eb (if p a then f a else g a)).length)) +
        1 + (ea a).length + (eb (if p a then f a else g a)).length := rfl

lemma tm2Spec_cond_spaceOf_le {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤
      M_test.spaceOf a + (if p a then M_t.spaceOf a else M_f.spaceOf a) +
        3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 := by
  rw [tm2Spec_cond_spaceOf]; omega

/-- Transport a `TM2Spec` across pointwise-equal encodings with zero runtime overhead. -/
def tmCastEnc {α β αΓ βΓ : Type}
    {ea ea' : α → List αΓ} {eb eb' : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f) (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) :
    TM2Spec ea' eb' f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf := M.timeOf
  spaceOf := M.spaceOf
  runs a := by
    have hr := M.runs a
    rw [ha a, hb (f a)] at hr
    exact hr

/-- Convenience wrapper around `TM2Spec.loop` accepting existential `LoopTrace` upper bounds
`Tbound`, `Sbound` and weakening `timeOf`/`spaceOf` to clean closed-form formulas. -/
noncomputable def tmLoopBounded
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step)
    (Tbound Sbound : α → ℕ)
    (htrace : ∀ a, ∃ t s, t ≤ Tbound a ∧ s ≤ Sbound a ∧
      LoopTrace step
        (fun x => 2 * M.timeOf x + 4 * (ea x).length + 4 * (match step x with
          | .inl x' => (ea x').length | .inr b => (eb b).length) + 12)
        (fun x => max (M.spaceOf x) (max (ea x).length (match step x with
          | .inl x' => (ea x').length | .inr b => (eb b).length)))
        a (final a) t s) :
    TM2Spec ea eb final :=
  let totalT : α → ℕ := fun a => Classical.choose (htrace a)
  let peakS : α → ℕ := fun a => Classical.choose (Classical.choose_spec (htrace a))
  let L := TM2Spec.loop final M totalT peakS (fun a =>
    (Classical.choose_spec (Classical.choose_spec (htrace a))).2.2)
  L.weaken (fun _ => rfl)
    (fun a => 4 * (ea a).length + Tbound a + 4 * (eb (final a)).length + 14)
    (fun a => max (Sbound a) (max (ea a).length (eb (final a)).length) + 1 +
      (ea a).length + (eb (final a)).length)
    (fun a => by
      have ht : totalT a ≤ Tbound a :=
        (Classical.choose_spec (Classical.choose_spec (htrace a))).1
      change 4 * (ea a).length + totalT a + 4 * (eb (final a)).length + 12 + 2 ≤ _
      omega)
    (fun a => by
      have hs : peakS a ≤ Sbound a :=
        (Classical.choose_spec (Classical.choose_spec (htrace a))).2.1
      change max (peakS a) (max (ea a).length (eb (final a)).length) + 0 + 1 +
        (ea a).length + (eb (final a)).length ≤ _
      omega)

lemma tmLoopBounded_timeOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step) (Tbound Sbound : α → ℕ)
    (htrace) (a : α) :
    (tmLoopBounded final M Tbound Sbound htrace).timeOf a =
      4 * (ea a).length + Tbound a + 4 * (eb (final a)).length + 14 := rfl

lemma tmLoopBounded_spaceOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step) (Tbound Sbound : α → ℕ)
    (htrace) (a : α) :
    (tmLoopBounded final M Tbound Sbound htrace).spaceOf a =
      max (Sbound a) (max (ea a).length (eb (final a)).length) + 1 +
        (ea a).length + (eb (final a)).length := rfl

/-- Well-founded measure induction for building `LoopTrace` certificates with uniform per-step
time/space bounds. -/
theorem loopTrace_of_measure {α β : Type} {step : α → α ⊕ β} {T S : α → ℕ}
    (I : α → Prop) (Φ : α → ℕ) (final : α → β) (stepT stepS : ℕ)
    (hstep : ∀ x, I x →
      T x ≤ stepT ∧ S x ≤ stepS ∧
      match step x with
      | .inr b => b = final x
      | .inl x' => I x' ∧ final x' = final x ∧ Φ x' < Φ x) :
    ∀ x, I x → ∃ t s, t ≤ (Φ x + 1) * stepT ∧ s ≤ stepS ∧ LoopTrace step T S x (final x) t s := by
  intro x hx
  generalize hn : Φ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases hstep x hx with ⟨hT, hS, hcase⟩
    cases hsx : step x with
    | inr b =>
      rw [hsx] at hcase
      subst hcase
      refine ⟨T x, S x, ?_, hS, LoopTrace.done hsx⟩
      rw [← hn]
      have h1 : 1 * stepT ≤ (Φ x + 1) * stepT := Nat.mul_le_mul_right stepT (by omega)
      have h1' : 1 * stepT = stepT := Nat.one_mul stepT
      omega
    | inl x' =>
      rw [hsx] at hcase
      rcases hcase with ⟨hx', hfin, hlt⟩
      have hlt' : Φ x' < n := hn ▸ hlt
      rcases ih (Φ x') hlt' x' hx' rfl with ⟨t', s', ht', hs', htr'⟩
      rw [hfin] at htr'
      refine ⟨T x + t', max (S x) s', ?_, max_le hS hs', LoopTrace.more hsx htr'⟩
      rw [← hn]
      have hΦ : Φ x' + 1 ≤ Φ x := hlt
      have hmul : (Φ x' + 1) * stepT ≤ Φ x * stepT := Nat.mul_le_mul_right stepT hΦ
      have hadd : (Φ x + 1) * stepT = Φ x * stepT + stepT := by ring
      omega

/-- Variant of `loopTrace_of_measure` with an explicit upper bound `K` on `Φ x + 1`. -/
theorem loopTrace_of_measure_le {α β : Type} {step : α → α ⊕ β} {T S : α → ℕ}
    (I : α → Prop) (Φ : α → ℕ) (final : α → β) (K stepT stepS : ℕ)
    (hstep : ∀ x, I x →
      T x ≤ stepT ∧ S x ≤ stepS ∧
      match step x with
      | .inr b => b = final x
      | .inl x' => I x' ∧ final x' = final x ∧ Φ x' < Φ x)
    (x : α) (hx : I x) (hK : Φ x + 1 ≤ K) :
    ∃ t s, t ≤ K * stepT ∧ s ≤ stepS ∧ LoopTrace step T S x (final x) t s := by
  rcases loopTrace_of_measure I Φ final stepT stepS hstep x hx with ⟨t, s, ht, hs, htr⟩
  exact ⟨t, s, le_trans ht (Nat.mul_le_mul_right stepT hK), hs, htr⟩

/-! ### Bit-Prepending (`tmPrependBit`, `tmInl`, `tmInr`) & Boolean Negation (`tmBoolNot`) -/

private inductive PrepK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype PrepK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def prepΓ : PrepK → Type := fun _ => Bool

private def prepSl : Slot (Option Bool) Bool where
  get x := x
  set _ y := y
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma prep_storeWorkSpace (st : Store prepΓ (Option Bool)) :
    storeWorkSpace PrepK.kIn PrepK.kOut st = (st.stk PrepK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : PrepK => k ≠ PrepK.kIn ∧ k ≠ PrepK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]

/-- Generic linear-time machine that prepends a constant bit `b` to the encoded bit-list. -/
noncomputable def tmPrependBit {α β : Type} (b : Bool)
    (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (hf : ∀ a, eb (f a) = b :: ea a) : TM2Spec ea eb f := by
  let prog : Prog Unit prepΓ (Option Bool) :=
    .seq (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl)
    (.seq (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl)
          (.act (.push PrepK.kOut (fun _ => b) .done)))
  refine TM2Spec.of_stackProg (K := PrepK) (Γ := prepΓ) (σ := Option Bool) (P := Unit)
    ea eb f .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩)
    (fun _ => ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩)
    (fun a => 4 * (ea a).length + 5) 0 (fun a => (ea a).length)
    (fun a => ?_)
  set l := ea a
  let s0 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => l | _ => []⟩
  let s1 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kTmp => l.reverse | _ => []⟩
  let s2 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => l | _ => []⟩
  let s3 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => b :: l | _ => []⟩
  have hs0 : initStore PrepK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hs3 : s3 = haltStore PrepK.kOut (none : Option Bool) ((eb (f a)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [hf a, l]
  have r1 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
      (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl) s0 (2 * l.length + 2) 0 l.length s1 := by
    have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
      PrepK.kIn PrepK.kTmp (by decide) _root_.id prepSl s0
    have hws0 : storeWorkSpace PrepK.kIn PrepK.kOut s0 = 0 := by rw [prep_storeWorkSpace]; rfl
    have hlen : (s0.stk PrepK.kIn).length = l.length := rfl
    have hcond : ¬ ((PrepK.kIn ≠ PrepK.kIn ∧ PrepK.kIn ≠ PrepK.kOut) ∨
        PrepK.kTmp = PrepK.kIn ∨ PrepK.kTmp = PrepK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  have r2 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
      (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl) s1 (2 * l.length + 2) 0 l.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
      PrepK.kTmp PrepK.kOut (by decide) _root_.id prepSl s1
    have hws1 : storeWorkSpace PrepK.kIn PrepK.kOut s1 = l.length := by rw [prep_storeWorkSpace]; simp [s1]
    have hlen : (s1.stk PrepK.kTmp).length = l.length := by simp [s1]
    simp only [or_true, ↓reduceIte, add_zero, hws1, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, Function.update]
  have r3 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
      (.act (.push PrepK.kOut (fun _ => b) .done)) s2 1 0 l.length s3 := by
    have hrun : (Action.push (Γ := prepΓ) (σ := Option Bool) PrepK.kOut (fun _ => b) .done).run s2 = s3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s2, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s2
      (by rw [prep_storeWorkSpace]; simp [s2])
      (by rw [hrun, prep_storeWorkSpace]; simp [s3])
  rw [hs0, ← hs3]
  exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

/-- Left sum injection `Sum.inl` into `sumBitEnc`. -/
noncomputable def tmInl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec ea (sumBitEnc ea eb) Sum.inl :=
  tmPrependBit false ea (sumBitEnc ea eb) Sum.inl (fun _ => rfl)

/-- Right sum injection `Sum.inr` into `sumBitEnc`. -/
noncomputable def tmInr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec eb (sumBitEnc ea eb) Sum.inr :=
  tmPrependBit true eb (sumBitEnc ea eb) Sum.inr (fun _ => rfl)

lemma tmInl_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) :
    (tmInl ea eb).timeOf a ≤ 4 * (ea a).length + 7 := le_rfl

lemma tmInl_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) :
    (tmInl ea eb).spaceOf a ≤ 3 * (ea a).length + 2 := by
  change (ea a).length + 0 + 1 + (ea a).length + (sumBitEnc ea eb (.inl a)).length ≤ _
  simp [sumBitEnc]; omega

lemma tmInr_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    (tmInr ea eb).timeOf b ≤ 4 * (eb b).length + 7 := le_rfl

lemma tmInr_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    (tmInr ea eb).spaceOf b ≤ 3 * (eb b).length + 2 := by
  change (eb b).length + 0 + 1 + (eb b).length + (sumBitEnc ea eb (.inr b)).length ≤ _
  simp [sumBitEnc]; omega

private inductive BoolK | kIn | kOut deriving DecidableEq
private instance : Fintype BoolK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def boolΓ : BoolK → Type := fun _ => Bool

/-- Constant-time boolean negation `b ↦ !b` on `boolBitEnc`. -/
noncomputable def tmBoolNot : TM2Spec boolBitEnc boolBitEnc (! ·) := by
  let act : Action boolΓ Bool :=
    .pop BoolK.kIn (fun _ o => !(o.getD false))
      (.push BoolK.kOut (fun v => v) (.load (fun _ => false) .done))
  refine TM2Spec.of_stackProg (K := BoolK) (Γ := boolΓ) (σ := Bool) (P := Unit)
    boolBitEnc boolBitEnc (! ·) .kIn .kOut false (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => .act act) ()
    (fun _ => ⟨by decide, trivial⟩)
    (fun _ => ⟨by decide, trivial⟩)
    (fun _ => 1) 0 (fun _ => 0)
    (fun b => ?_)
  have hws0 : ∀ st : Store boolΓ Bool, storeWorkSpace BoolK.kIn BoolK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hfilt : (Finset.univ.filter (fun k : BoolK => k ≠ BoolK.kIn ∧ k ≠ BoolK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hfilt, Finset.sum_empty]
  let s0 : Store boolΓ Bool := initStore BoolK.kIn false ((boolBitEnc b).map (Equiv.refl Bool))
  have hrun : act.run s0 = haltStore BoolK.kOut false ((boolBitEnc (!b)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s0, initStore, boolBitEnc, Function.update]
  rw [← hrun]
  exact RunsWithin.act_le act s0 (by rw [hws0]) (by rw [hws0])

lemma tmBoolNot_timeOf_le (b : Bool) : tmBoolNot.timeOf b ≤ 3 := le_rfl

lemma tmBoolNot_spaceOf_le (b : Bool) : tmBoolNot.spaceOf b ≤ 3 := by
  change 0 + 0 + 1 + (boolBitEnc b).length + (boolBitEnc (!b)).length ≤ 3
  simp [boolBitEnc]

/-! ### Structural Tuple & List Plumbing -/

/-- Swap pair components `(a, b) ↦ (b, a)`. -/
noncomputable def tmPairSwap {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc ea eb) (pairBitEnc eb ea) Prod.swap :=
  (TM2Spec.pair (TM2Spec.snd ea eb) (TM2Spec.fst ea eb)).weaken (fun _ => rfl)
    (fun p => (TM2Spec.pair (TM2Spec.snd ea eb) (TM2Spec.fst ea eb)).timeOf p)
    (fun p => (TM2Spec.pair (TM2Spec.snd ea eb) (TM2Spec.fst ea eb)).spaceOf p)
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPairSwap_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (tmPairSwap ea eb).timeOf p ≤ 32 * ((ea p.1).length + (eb p.2).length + 1) + 50 := by
  simp only [tmPairSwap, tm2Spec_weaken_timeOf, tm2Spec_pair_timeOf, tm2Spec_fst_timeOf,
    tm2Spec_snd_timeOf, pairBitEnc_length]
  omega

lemma tmPairSwap_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (tmPairSwap ea eb).spaceOf p ≤ 14 * ((ea p.1).length + (eb p.2).length + 1) + 12 := by
  simp only [tmPairSwap, tm2Spec_weaken_spaceOf, tm2Spec_pair_spaceOf, tm2Spec_fst_spaceOf,
    tm2Spec_snd_spaceOf, pairBitEnc_length]
  omega

/-- Reassociate pair to the left: `(a, (b, c)) ↦ ((a, b), c)`. -/
noncomputable def tmPairAssocL {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) :
    TM2Spec (pairBitEnc ea (pairBitEnc eb ec)) (pairBitEnc (pairBitEnc ea eb) ec)
      (fun p => ((p.1, p.2.1), p.2.2)) :=
  TM2Spec.pair
    (TM2Spec.pair (TM2Spec.fst ea (pairBitEnc eb ec))
      (TM2Spec.comp (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.fst eb ec)))
    (TM2Spec.comp (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.snd eb ec))

lemma tmPairAssocL_timeOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : α × (β × γ)) :
    (tmPairAssocL ea eb ec).timeOf p ≤
      320 * ((ea p.1).length + (eb p.2.1).length + (ec p.2.2).length + 1) + 480 := by
  simp only [tmPairAssocL, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf,
    tm2Spec_snd_timeOf, pairBitEnc_length]
  omega

lemma tmPairAssocL_spaceOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : α × (β × γ)) :
    (tmPairAssocL ea eb ec).spaceOf p ≤
      80 * ((ea p.1).length + (eb p.2.1).length + (ec p.2.2).length + 1) + 80 := by
  dsimp only [tmPairAssocL]
  have h1 := tm2Spec_pair_spaceOf_le
    (TM2Spec.pair (TM2Spec.fst ea (pairBitEnc eb ec))
      (TM2Spec.comp (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.fst eb ec)))
    (TM2Spec.comp (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.snd eb ec)) p
  have h2 := tm2Spec_pair_spaceOf_le (TM2Spec.fst ea (pairBitEnc eb ec))
    (TM2Spec.comp (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.fst eb ec)) p
  have h3 := tm2Spec_comp_spaceOf_le (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.fst eb ec) p
  have h4 := tm2Spec_comp_spaceOf_le (TM2Spec.snd ea (pairBitEnc eb ec)) (TM2Spec.snd eb ec) p
  simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, pairBitEnc_length] at h1 h2 h3 h4
  omega

/-- Reassociate pair to the right: `((a, b), c) ↦ (a, (b, c))`. -/
noncomputable def tmPairAssocR {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) :
    TM2Spec (pairBitEnc (pairBitEnc ea eb) ec) (pairBitEnc ea (pairBitEnc eb ec))
      (fun p => (p.1.1, (p.1.2, p.2))) :=
  TM2Spec.pair
    (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb))
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb))
      (TM2Spec.snd (pairBitEnc ea eb) ec))

lemma tmPairAssocR_timeOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : (α × β) × γ) :
    (tmPairAssocR ea eb ec).timeOf p ≤
      400 * ((ea p.1.1).length + (eb p.1.2).length + (ec p.2).length + 1) + 520 := by
  simp only [tmPairAssocR, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf,
    tm2Spec_snd_timeOf, pairBitEnc_length]
  omega

lemma tmPairAssocR_spaceOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : (α × β) × γ) :
    (tmPairAssocR ea eb ec).spaceOf p ≤
      90 * ((ea p.1.1).length + (eb p.1.2).length + (ec p.2).length + 1) + 90 := by
  dsimp only [tmPairAssocR]
  have h1 := tm2Spec_pair_spaceOf_le
    (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb))
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb))
      (TM2Spec.snd (pairBitEnc ea eb) ec)) p
  have h2 := tm2Spec_pair_spaceOf_le
    (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb))
    (TM2Spec.snd (pairBitEnc ea eb) ec) p
  have h3 := tm2Spec_comp_spaceOf_le (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb) p
  have h4 := tm2Spec_comp_spaceOf_le (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb) p
  simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, pairBitEnc_length] at h1 h2 h3 h4
  omega

/-- Map the first component of a pair: `(a, b) ↦ (f a, b)`. -/
noncomputable def tmPairFst {α α' β : Type}
    {ea : α → List Bool} {ea' : α' → List Bool} {f : α → α'}
    (M : TM2Spec ea ea' f) (eb : β → List Bool) :
    TM2Spec (pairBitEnc ea eb) (pairBitEnc ea' eb) (fun p => (f p.1, p.2)) :=
  TM2Spec.pair (TM2Spec.comp (TM2Spec.fst ea eb) M) (TM2Spec.snd ea eb)

/-- Map the second component of a pair: `(a, b) ↦ (a, g b)`. -/
noncomputable def tmPairSnd {α β β' : Type}
    {eb : β → List Bool} {eb' : β' → List Bool} {g : β → β'}
    (ea : α → List Bool) (M : TM2Spec eb eb' g) :
    TM2Spec (pairBitEnc ea eb) (pairBitEnc ea eb') (fun p => (p.1, g p.2)) :=
  TM2Spec.pair (TM2Spec.fst ea eb) (TM2Spec.comp (TM2Spec.snd ea eb) M)

/-- Constant empty-list machine `a ↦ []`. -/
noncomputable def tmListNil {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec ea (listBitEnc eb) (fun _ => ([] : List β)) :=
  TM2Spec.const ea (listBitEnc eb) []

lemma tmListNil_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) :
    (tmListNil ea eb).timeOf a ≤ 2 * (ea a).length + 5 := le_rfl

lemma tmListNil_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) :
    (tmListNil ea eb).spaceOf a ≤ (ea a).length + 1 := by
  simp only [tmListNil, tm2Spec_const_spaceOf, listBitEnc, List.length_nil]
  omega

/-- List cons `(x, xs) ↦ x :: xs`: exact identity on bit encodings! -/
noncomputable def tmListCons {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc ea (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 :: p.2) :=
  let M := TM2Spec.id (pairBitEnc ea (listBitEnc ea))
  { tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    timeOf := M.timeOf
    spaceOf := M.spaceOf
    runs := fun p => M.runs p }

lemma tmListCons_timeOf_le {α : Type} (ea : α → List Bool) (p : α × List α) :
    (tmListCons ea).timeOf p ≤ 8 * (ea p.1).length + 4 * (listBitEnc ea p.2).length + 14 := by
  change (TM2Spec.id (pairBitEnc ea (listBitEnc ea))).timeOf p ≤ _
  rw [tm2Spec_id_timeOf, pairBitEnc_length]
  omega

lemma tmListCons_spaceOf_le {α : Type} (ea : α → List Bool) (p : α × List α) :
    (tmListCons ea).spaceOf p ≤ 6 * (ea p.1).length + 3 * (listBitEnc ea p.2).length + 7 := by
  change (TM2Spec.id (pairBitEnc ea (listBitEnc ea))).spaceOf p ≤ _
  rw [tm2Spec_id_spaceOf, pairBitEnc_length]
  omega

private inductive EmptyK | kIn | kOut deriving DecidableEq
private instance : Fintype EmptyK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def emptyΓ : EmptyK → Type := fun _ => Bool

private def emptySl : Slot (Option Bool) Bool where
  get x := x
  set _ y := y
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- Test whether a `listBitEnc` list is empty (`xs.isEmpty`) in linear time and `0` working space. -/
noncomputable def tmListIsNil {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) boolBitEnc List.isEmpty := by
  let peekPushAct : Action emptyΓ (Option Bool) :=
    .peek EmptyK.kIn (fun _ o => o)
      (.push EmptyK.kOut (fun v => v.isNone) (.load (fun _ => none) .done))
  let prog : Prog Unit emptyΓ (Option Bool) :=
    .seq (.act peekPushAct) (clearStackProg EmptyK.kIn emptySl)
  refine TM2Spec.of_stackProg (K := EmptyK) (Γ := emptyΓ) (σ := Option Bool) (P := Unit)
    (listBitEnc ea) boolBitEnc List.isEmpty .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨⟨by decide, trivial⟩, clearStackProg_noPush _ _ _⟩)
    (fun _ => ⟨trivial, clearStackProg_noPop _ _ (by decide) _⟩)
    (fun xs => 2 * (listBitEnc ea xs).length + 3) 0 (fun _ => 0)
    (fun xs => ?_)
  have hws0 : ∀ st : Store emptyΓ (Option Bool), storeWorkSpace EmptyK.kIn EmptyK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hfilt : (Finset.univ.filter (fun k : EmptyK => k ≠ EmptyK.kIn ∧ k ≠ EmptyK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hfilt, Finset.sum_empty]
  have hnil_iff : (listBitEnc ea xs).head?.isNone = xs.isEmpty := by
    cases xs with
    | nil => rfl
    | cons x xs' =>
      have hne : listBitEnc ea (x :: xs') ≠ [] := by simp [listBitEnc]
      cases h : listBitEnc ea (x :: xs') with
      | nil => exact absurd h hne
      | cons b bs => rfl
  let s0 : Store emptyΓ (Option Bool) :=
    initStore EmptyK.kIn none ((listBitEnc ea xs).map (Equiv.refl Bool))
  let s1 : Store emptyΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => listBitEnc ea xs | .kOut => [xs.isEmpty]⟩
  have hact : peekPushAct.run s0 = s1 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s0, initStore, Function.update, hnil_iff]
  have r1 : RunsWithin EmptyK.kIn EmptyK.kOut (fun _ => prog) (.act peekPushAct) s0 1 0 0 s1 := by
    rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [hws0]) (by rw [hws0])
  have r2 : RunsWithin EmptyK.kIn EmptyK.kOut (fun _ => prog)
      (clearStackProg EmptyK.kIn emptySl) s1 (2 * (listBitEnc ea xs).length + 2) 0 0
      (haltStore EmptyK.kOut none ((boolBitEnc xs.isEmpty).map (Equiv.refl Bool))) := by
    have hr := clearStackProg_spec (k₀ := EmptyK.kIn) (k₁ := EmptyK.kOut) (body := fun _ => prog)
      EmptyK.kIn emptySl s1
    rw [hws0] at hr
    have hlen : (s1.stk EmptyK.kIn).length = (listBitEnc ea xs).length := rfl
    rw [hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, boolBitEnc, Function.update]
  exact (r1.seq r2).mono (by omega) (by simp) (by simp)

lemma tmListIsNil_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListIsNil ea).timeOf xs ≤ 2 * (listBitEnc ea xs).length + 5 := le_rfl

lemma tmListIsNil_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListIsNil ea).spaceOf xs ≤ (listBitEnc ea xs).length + 2 := by
  change 0 + 0 + 1 + (listBitEnc ea xs).length + (boolBitEnc xs.isEmpty).length ≤ _
  simp [boolBitEnc]; omega

/-- Pattern-matching uncons on `listBitEnc`:
`[] ↦ .inl ()`, `x :: xs ↦ .inr (x, xs)` in linear time and space! -/
noncomputable def tmListUncons {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea)
      (sumBitEnc (fun _ : Unit => []) (pairBitEnc ea (listBitEnc ea)))
      (fun xs => match xs with | [] => .inl () | x :: xs' => .inr (x, xs')) := by
  let prog : Prog Unit prepΓ (Option Bool) :=
    .seq (.act (.peek PrepK.kIn (fun _ o => o) .done))
    (.cond (fun v => v.isSome)
      (.seq (.act (.load (fun _ => none) .done))
      (.seq (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl)
      (.seq (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl)
            (.act (.push PrepK.kOut (fun _ => true) .done)))))
      (.act (.push PrepK.kOut (fun _ => false) .done)))
  refine TM2Spec.of_stackProg (K := PrepK) (Γ := prepΓ) (σ := Option Bool) (P := Unit)
    (listBitEnc ea)
    (sumBitEnc (fun _ : Unit => []) (pairBitEnc ea (listBitEnc ea)))
    (fun xs => match xs with | [] => .inl () | x :: xs' => .inr (x, xs'))
    .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩⟩,
      ⟨by decide, trivial⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩,
      trivial⟩⟩)
    (fun xs => 4 * (listBitEnc ea xs).length + 8) 0 (fun xs => (listBitEnc ea xs).length)
    (fun xs => ?_)
  set l := listBitEnc ea xs
  let s0 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => l | _ => []⟩
  have hs0 : initStore PrepK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hs0]
  cases xs with
  | nil =>
    have hl : l = [] := rfl
    let s1 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => [false] | _ => []⟩
    have rPeek : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
        (.act (.peek PrepK.kIn (fun _ o => o) .done)) s0 1 0 0 s0 := by
      have heq : (Action.peek (Γ := prepΓ) (σ := Option Bool) PrepK.kIn (fun _ o => o) .done).run s0 = s0 := by
        simp [Action.run, s0, hl]
      rw [← heq]
      exact RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; rfl) (by rw [heq, prep_storeWorkSpace]; rfl)
    have rPush : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
        (.act (.push PrepK.kOut (fun _ => false) .done)) s0 1 0 0 s1 := by
      have heq : (Action.push (Γ := prepΓ) (σ := Option Bool) PrepK.kOut (fun _ => false) .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, hl, Function.update]
      rw [← heq]
      exact RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; rfl) (by rw [heq, prep_storeWorkSpace]; rfl)
    have hs1 : s1 = haltStore PrepK.kOut (none : Option Bool)
        ((sumBitEnc (fun _ : Unit => []) (pairBitEnc ea (listBitEnc ea)) (.inl ())).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [sumBitEnc]
    rw [← hs1]
    exact (rPeek.seq (RunsWithin.cond_false rfl rPush)).mono (by simp [hl]) (by simp) (by simp [hl])
  | cons x xs' =>
    have hne : l ≠ [] := by simp [l, listBitEnc]
    cases hl : l with
    | nil => exact absurd hl hne
    | cons b bs =>
      have hlen_l : l.length = bs.length + 1 := by rw [hl]; rfl
      let sPeek : Store prepΓ (Option Bool) := ⟨some b, fun k => match k with | .kIn => l | _ => []⟩
      let s1 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kTmp => l.reverse | _ => []⟩
      let s2 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => l | _ => []⟩
      let s3 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => true :: l | _ => []⟩
      have rPeek : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.peek PrepK.kIn (fun _ o => o) .done)) s0 1 0 l.length sPeek := by
        have heq : (Action.peek (Γ := prepΓ) (σ := Option Bool) PrepK.kIn (fun _ o => o) .done).run s0 = sPeek := by
          simp [Action.run, s0, sPeek, hl]
        rw [← heq]
        exact RunsWithin.act_le _ s0
          (by rw [prep_storeWorkSpace]; simp [s0])
          (by rw [heq, prep_storeWorkSpace]; simp [sPeek])
      have rClr : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.load (fun _ => none) .done)) sPeek 1 0 l.length s0 := by
        have heq : (Action.load (Γ := prepΓ) (σ := Option Bool) (fun _ => none) .done).run sPeek = s0 := rfl
        rw [← heq]
        exact RunsWithin.act_le _ sPeek
          (by rw [prep_storeWorkSpace]; simp [sPeek])
          (by rw [heq, prep_storeWorkSpace]; simp [s0])
      have r1 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl) s0 (2 * l.length + 2) 0 l.length s1 := by
        have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
          PrepK.kIn PrepK.kTmp (by decide) _root_.id prepSl s0
        have hws0 : storeWorkSpace PrepK.kIn PrepK.kOut s0 = 0 := by rw [prep_storeWorkSpace]; rfl
        have hlen : (s0.stk PrepK.kIn).length = l.length := rfl
        have hcond : ¬ ((PrepK.kIn ≠ PrepK.kIn ∧ PrepK.kIn ≠ PrepK.kOut) ∨
            PrepK.kTmp = PrepK.kIn ∨ PrepK.kTmp = PrepK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s0, Function.update]
      have r2 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl) s1 (2 * l.length + 2) 0 l.length s2 := by
        have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
          PrepK.kTmp PrepK.kOut (by decide) _root_.id prepSl s1
        have hws1 : storeWorkSpace PrepK.kIn PrepK.kOut s1 = l.length := by rw [prep_storeWorkSpace]; simp [s1]
        have hlen : (s1.stk PrepK.kTmp).length = l.length := by simp [s1]
        simp only [or_true, ↓reduceIte, add_zero, hws1, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s1, Function.update]
      have r3 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.push PrepK.kOut (fun _ => true) .done)) s2 1 0 l.length s3 := by
        have heq : (Action.push (Γ := prepΓ) (σ := Option Bool) PrepK.kOut (fun _ => true) .done).run s2 = s3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s2, Function.update]
        rw [← heq]
        exact RunsWithin.act_le _ s2
          (by rw [prep_storeWorkSpace]; simp [s2])
          (by rw [heq, prep_storeWorkSpace]; simp [s3])
      have hs3 : s3 = haltStore PrepK.kOut (none : Option Bool)
          ((sumBitEnc (fun _ : Unit => []) (pairBitEnc ea (listBitEnc ea)) (.inr (x, xs'))).map (Equiv.refl Bool)) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [sumBitEnc, pairBitEnc, l, listBitEnc]
      rw [← hs3]
      exact (rPeek.seq (RunsWithin.cond_true rfl (rClr.seq (r1.seq (r2.seq r3))))).mono
        (by rw [hl]; simp only [List.length_cons]; omega) (by simp) (by simp [hlen_l])

lemma tmListUncons_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListUncons ea).timeOf xs ≤ 4 * (listBitEnc ea xs).length + 10 := le_rfl

lemma tmListUncons_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListUncons ea).spaceOf xs ≤ 3 * (listBitEnc ea xs).length + 2 := by
  change (listBitEnc ea xs).length + 0 + 1 + (listBitEnc ea xs).length + _ ≤ _
  cases xs with
  | nil => simp [listBitEnc, sumBitEnc]
  | cons x xs' =>
    simp [listBitEnc, sumBitEnc, pairBitEnc]
    omega

/-! ## Section 3: Core Linear-Time `StackProg`-Backed Arithmetic Primitives -/

/-! ### Generic Synchronized LSB-First Pair-Bit Transducer (`Add`, `Sub`, `Xor`) -/

private inductive BinK | kIn | kTmp | kA | kRes | kOut deriving DecidableEq
private instance : Fintype BinK where
  elems := {.kIn, .kTmp, .kA, .kRes, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def binΓ : BinK → Type := fun _ => Bool

/-- Register for binary transducers/predicates: `(optA, optB, loopFlag, state)`. -/
private abbrev Binσ (S : Type) := Option Bool × Option Bool × Bool × S

private def binSl {S : Type} : Slot (Binσ S) Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma bin_storeWorkSpace {S : Type} (st : Store binΓ (Binσ S)) :
    storeWorkSpace BinK.kIn BinK.kOut st =
      (st.stk BinK.kTmp).length + (st.stk BinK.kA).length + (st.stk BinK.kRes).length := by
  have hfilt : (Finset.univ.filter (fun k : BinK => k ≠ BinK.kIn ∧ k ≠ BinK.kOut)) =
      {.kTmp, .kA, .kRes} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-- Finalization mode for a synchronized LSB-first bit transducer. -/
private inductive FinMode | clear | pushTrue | strip deriving DecidableEq

/-- Pure functional semantics of the synchronized LSB-first bit transducer. -/
private def scanBits {S : Type} (step : S → Bool → Bool → Bool × S) :
    List Bool → List Bool → S → List Bool × S
  | [], [], st => ([], st)
  | a :: as, [], st =>
    let r := step st a false
    let rest := scanBits step as [] r.2
    (r.1 :: rest.1, rest.2)
  | [], b :: bs, st =>
    let r := step st false b
    let rest := scanBits step [] bs r.2
    (r.1 :: rest.1, rest.2)
  | a :: as, b :: bs, st =>
    let r := step st a b
    let rest := scanBits step as bs r.2
    (r.1 :: rest.1, rest.2)

private lemma scanBits_length {S : Type} (step : S → Bool → Bool → Bool × S) :
    ∀ (la lb : List Bool) (st : S), (scanBits step la lb st).1.length = max la.length lb.length
  | [], [], _ => by simp [scanBits]
  | _ :: as, [], st => by
    simp only [scanBits, List.length_cons, List.length_nil, scanBits_length step as []]
    omega
  | [], _ :: bs, st => by
    simp only [scanBits, List.length_cons, List.length_nil, scanBits_length step [] bs]
    omega
  | _ :: as, _ :: bs, st => by
    simp only [scanBits, List.length_cons, scanBits_length step as bs]
    omega
termination_by la lb _ => la.length + lb.length

/-- Pure functional semantics of `FinMode` applied to the transducer's output bit-list. -/
private def applyFinMode (m : FinMode) (out : List Bool) : List Bool :=
  match m with
  | .clear => []
  | .pushTrue => out ++ [true]
  | .strip => stripTrailingFalse out

private def binPopPair {S : Type} : Action binΓ (Binσ S) :=
  .pop .kIn (fun v o => (v.1, o, v.2.2))
    (.pop .kIn (fun v o => (o, none, !(v.2.1.getD true), v.2.2.2))
      (.branch (fun v => v.2.2.1)
        (.push .kTmp (fun v => v.1.getD false) (.load (fun v => (none, none, true, v.2.2.2)) .done))
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private lemma binPopPair_noPush {S : Type} : (binPopPair (S := S)).noPush .kIn :=
  ⟨⟨by decide, trivial⟩, trivial⟩

private lemma binPopPair_noPop {S : Type} : (binPopPair (S := S)).noPop .kOut :=
  ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩

private lemma binPopPairLoop_spec {S : Type} (body : Unit → Prog Unit binΓ (Binσ S))
    (st0 : S) (l1 l2 acc : List Bool) (B : ℕ) (hB : l1.length + acc.length ≤ B) :
    RunsWithin BinK.kIn BinK.kOut body
      (.loop (fun v => v.2.2.1) (.act binPopPair))
      ⟨(none, none, true, st0), fun k => match k with
        | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => acc | _ => []⟩
      (2 * l1.length + 3) 0 B
      ⟨(none, none, false, st0), fun k => match k with
        | .kIn => l2 | .kTmp => l1.reverse ++ acc | _ => []⟩ := by
  induction l1 generalizing acc with
  | nil =>
    let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st0), fun k => match k with
      | .kIn => [true, false] ++ l2 | .kTmp => acc | _ => []⟩
    let stOut : Store binΓ (Binσ S) := ⟨(none, none, false, st0), fun k => match k with
      | .kIn => l2 | .kTmp => acc | _ => []⟩
    have hrun : binPopPair.run stIn = stOut := by
      dsimp only [binPopPair, Action.run, stIn]
      simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin BinK.kIn BinK.kOut body (.act binPopPair) stIn 1 0 B stOut := by
      rw [← hrun]
      exact RunsWithin.act_le _ stIn
        (by rw [bin_storeWorkSpace]; simp [stIn]; omega)
        (by rw [hrun, bin_storeWorkSpace]; simp [stOut]; omega)
    have r2 : RunsWithin BinK.kIn BinK.kOut body (.loop (fun v => v.2.2.1) (.act binPopPair))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bin_storeWorkSpace]; simp [stOut]; omega)
    simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | cons b bs ih =>
    let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st0), fun k => match k with
      | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ l2) | .kTmp => acc | _ => []⟩
    let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, st0), fun k => match k with
      | .kIn => doubleBits bs ++ [true, false] ++ l2 | .kTmp => b :: acc | _ => []⟩
    have hrun : binPopPair.run stIn = stNext := by
      dsimp only [binPopPair, Action.run, stIn]
      simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin BinK.kIn BinK.kOut body (.act binPopPair) stIn 1 0 B stNext := by
      rw [← hrun]
      exact RunsWithin.act_le _ stIn
        (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
    have rRest := ih (b :: acc) (by simp at hB ⊢; omega)
    have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [doubleBits, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private def binScanStep {S : Type} (step : S → Bool → Bool → Bool × S) : Action binΓ (Binσ S) :=
  .pop .kA (fun v oa => (oa, v.2))
    (.pop .kIn (fun v ob => (v.1, ob, v.2.2))
      (.branch (fun v => v.1.isSome || v.2.1.isSome)
        (.push .kRes (fun v => (step v.2.2.2 (v.1.getD false) (v.2.1.getD false)).1)
          (.load (fun v => (none, none, true, (step v.2.2.2 (v.1.getD false) (v.2.1.getD false)).2)) .done))
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private lemma binScanStep_noPush {S : Type} (step : S → Bool → Bool → Bool × S) :
    (binScanStep step).noPush .kIn :=
  ⟨⟨by decide, trivial⟩, trivial⟩

private lemma binScanStep_noPop {S : Type} (step : S → Bool → Bool → Bool × S) :
    (binScanStep step).noPop .kOut :=
  ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩

private lemma binScanLoop_spec {S : Type} (step : S → Bool → Bool → Bool × S)
    (body : Unit → Prog Unit binΓ (Binσ S)) (B : ℕ) :
    ∀ (la lb acc : List Bool) (st : S),
      max la.length lb.length + acc.length ≤ B →
      RunsWithin BinK.kIn BinK.kOut body
        (.loop (fun v => v.2.2.1) (.act (binScanStep step)))
        ⟨(none, none, true, st), fun k => match k with | .kIn => lb | .kA => la | .kRes => acc | _ => []⟩
        (2 * max la.length lb.length + 3) 0 B
        ⟨(none, none, false, (scanBits step la lb st).2), fun k => match k with
          | .kRes => (scanBits step la lb st).1.reverse ++ acc | _ => []⟩ := by
  intro la lb
  -- Strong induction on `la.length + lb.length`
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro acc st hB
    cases la with
    | nil =>
      cases lb with
      | nil =>
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kRes => acc | _ => []⟩
        let stOut : Store binΓ (Binσ S) := ⟨(none, none, false, st), fun k => match k with | .kRes => acc | _ => []⟩
        have hrun : (binScanStep step).run stIn = stOut := by
          dsimp only [binScanStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binScanStep step)) stIn 1 0 B stOut := by
          rw [← hrun]
          exact RunsWithin.act_le _ stIn
            (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have r2 : RunsWithin BinK.kIn BinK.kOut body (.loop (fun v => v.2.2.1) (.act (binScanStep step)))
            stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bin_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have hstIn_eq : (⟨(none, none, true, st), fun k => match k with | .kIn => [] | .kA => [] | .kRes => acc | _ => []⟩ : Store binΓ (Binσ S)) = stIn := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hstIn_eq]
        simpa [scanBits, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
          (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons b bs =>
        let r := step st false b
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => b :: bs | .kA => [] | .kRes => acc | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, r.2), fun k => match k with | .kIn => bs | .kA => [] | .kRes => r.1 :: acc | _ => []⟩
        have hrun : (binScanStep step).run stIn = stNext := by
          dsimp only [binScanStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update, r]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binScanStep step)) stIn 1 0 B stNext := by
          rw [← hrun]
          exact RunsWithin.act_le _ stIn
            (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (0 + bs.length) (by simp at hn; omega) [] bs rfl (r.1 :: acc) r.2
          (by simp at hB ⊢; omega)
        have happ : (scanBits step [] bs r.2).1.reverse ++ (r.1 :: acc) = (scanBits step [] (b :: bs) st).1.reverse ++ acc := by
          simp [scanBits, r, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [scanBits, r] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons a as =>
      cases lb with
      | nil =>
        let r := step st a false
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => [] | .kA => a :: as | .kRes => acc | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, r.2), fun k => match k with | .kIn => [] | .kA => as | .kRes => r.1 :: acc | _ => []⟩
        have hrun : (binScanStep step).run stIn = stNext := by
          dsimp only [binScanStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update, r]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binScanStep step)) stIn 1 0 B stNext := by
          rw [← hrun]
          exact RunsWithin.act_le _ stIn
            (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (as.length + 0) (by simp at hn; omega) as [] rfl (r.1 :: acc) r.2
          (by simp at hB ⊢; omega)
        have happ : (scanBits step as [] r.2).1.reverse ++ (r.1 :: acc) = (scanBits step (a :: as) [] st).1.reverse ++ acc := by
          simp [scanBits, r, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [scanBits, r] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons b bs =>
        let r := step st a b
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => b :: bs | .kA => a :: as | .kRes => acc | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, r.2), fun k => match k with | .kIn => bs | .kA => as | .kRes => r.1 :: acc | _ => []⟩
        have hrun : (binScanStep step).run stIn = stNext := by
          dsimp only [binScanStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update, r]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binScanStep step)) stIn 1 0 B stNext := by
          rw [← hrun]
          exact RunsWithin.act_le _ stIn
            (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (as.length + bs.length) (by simp at hn; omega) as bs rfl (r.1 :: acc) r.2
          (by simp at hB ⊢; omega)
        have happ : (scanBits step as bs r.2).1.reverse ++ (r.1 :: acc) = (scanBits step (a :: as) (b :: bs) st).1.reverse ++ acc := by
          simp [scanBits, r, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [scanBits, r] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- Strip leading `false` bits from `BinK.kRes` (leaving `v.2.2.1 = false`). -/
private def stripResAct {S : Type} : Action binΓ (Binσ S) :=
  .peek .kRes (fun v o => (o, none, o == some false, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.pop .kRes (fun v _ => (none, none, true, v.2.2.2)) .done)
      (.load (fun v => (none, none, false, v.2.2.2)) .done))

private lemma stripResLoop_spec {S : Type} (body : Unit → Prog Unit binΓ (Binσ S))
    (st : S) (l : List Bool) (B : ℕ) (hB : l.length ≤ B) :
    RunsWithin BinK.kIn BinK.kOut body
      (.loop (fun v => v.2.2.1) (.act stripResAct))
      ⟨(none, none, true, st), fun k => match k with | .kRes => l | _ => []⟩
      (2 * l.length + 3) 0 B
      ⟨(none, none, false, st), fun k => match k with | .kRes => stripLeadingFalse l | _ => []⟩ := by
  induction l with
  | nil =>
    let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun _ => []⟩
    let stOut : Store binΓ (Binσ S) := ⟨(none, none, false, st), fun _ => []⟩
    have hrun : stripResAct.run stIn = stOut := rfl
    have r1 : RunsWithin BinK.kIn BinK.kOut body (.act stripResAct) stIn 1 0 B stOut := by
      rw [← hrun]
      exact RunsWithin.act_le _ stIn (by rw [bin_storeWorkSpace]; simp [stIn]) (by rw [hrun, bin_storeWorkSpace]; simp [stOut])
    have r2 : RunsWithin BinK.kIn BinK.kOut body (.loop (fun v => v.2.2.1) (.act stripResAct))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bin_storeWorkSpace]; simp [stOut])
    have hstIn_eq : (⟨(none, none, true, st), fun k => match k with | .kRes => [] | _ => []⟩ : Store binΓ (Binσ S)) = stIn := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    have hstOut_eq : (⟨(none, none, false, st), fun k => match k with | .kRes => stripLeadingFalse [] | _ => []⟩ : Store binΓ (Binσ S)) = stOut := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    rw [hstIn_eq, hstOut_eq]
    simpa [stripLeadingFalse] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | cons b bs ih =>
    cases b with
    | true =>
      let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kRes => true :: bs | _ => []⟩
      let stOut : Store binΓ (Binσ S) := ⟨(none, none, false, st), fun k => match k with | .kRes => true :: bs | _ => []⟩
      have hrun : stripResAct.run stIn = stOut := rfl
      have r1 : RunsWithin BinK.kIn BinK.kOut body (.act stripResAct) stIn 1 0 B stOut := by
        rw [← hrun]
        exact RunsWithin.act_le _ stIn
          (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
          (by rw [hrun, bin_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
      have r2 : RunsWithin BinK.kIn BinK.kOut body (.loop (fun v => v.2.2.1) (.act stripResAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bin_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
      simpa [stripLeadingFalse, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | false =>
      let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kRes => false :: bs | _ => []⟩
      let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kRes => bs | _ => []⟩
      have hrun : stripResAct.run stIn = stNext := by
        dsimp only [stripResAct, Action.run, stIn]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin BinK.kIn BinK.kOut body (.act stripResAct) stIn 1 0 B stNext := by
        rw [← hrun]
        exact RunsWithin.act_le _ stIn
          (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
          (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
      have rRest := ih (by simp at hB; omega)
      simpa [stripLeadingFalse, stIn] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- Generic linear-time synchronized LSB-first pair-bit transducer on `pairBitEnc natEnc natEnc`. -/
private noncomputable def tmPairBitTransducer
    {S : Type} [Fintype S] (s0 : S)
    (step : S → Bool → Bool → Bool × S) (finish : S → FinMode)
    (f : ℕ × ℕ → ℕ)
    (hspec : ∀ p : ℕ × ℕ,
      let r := scanBits step (natEnc p.1) (natEnc p.2) s0
      applyFinMode (finish r.2) r.1 = natEnc (f p)) :
    TM2Spec (pairBitEnc natEnc natEnc) natEnc f := by
  let prog : Prog Unit binΓ (Binσ S) :=
    .seq (.act (.load (fun _ => (none, none, true, s0)) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act binPopPair))
    (.seq (transferMapStackProg BinK.kTmp BinK.kA _root_.id binSl)
    (.seq (.act (.load (fun _ => (none, none, true, s0)) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (binScanStep step)))
    (.seq
      (.cond (fun v => decide (finish v.2.2.2 = .clear))
        (clearStackProg BinK.kRes binSl)
        (.cond (fun v => decide (finish v.2.2.2 = .pushTrue))
          (.seq (.act (.push BinK.kRes (fun _ => true) .done))
                (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl))
          (.seq (.act (.load (fun v => (none, none, true, v.2.2.2)) .done))
          (.seq (.loop (fun v => v.2.2.1) (.act stripResAct))
                (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl)))))
      (.act (.load (fun _ => (none, none, false, s0)) .done)))))))
  refine TM2Spec.of_stackProg (K := BinK) (Γ := binΓ) (σ := Binσ S) (P := Unit)
    (pairBitEnc natEnc natEnc) natEnc f .kIn .kOut (none, none, false, s0)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨trivial, ⟨binPopPair_noPush, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial, ⟨binScanStep_noPush step,
      ⟨⟨clearStackProg_noPush _ _ _,
        ⟨⟨⟨by decide, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩,
         ⟨trivial, ⟨⟨trivial, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩,
       trivial⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨trivial, ⟨binPopPair_noPop, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, ⟨binScanStep_noPop step,
      ⟨⟨clearStackProg_noPop _ _ (by decide) _,
        ⟨⟨trivial, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩,
         ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩,
       trivial⟩⟩⟩⟩⟩⟩)
    (fun p => 4 * (natEnc p.1).length + 6 * max (natEnc p.1).length (natEnc p.2).length + 22)
    0
    (fun p => max (natEnc p.1).length (natEnc p.2).length + 1)
    (fun p => ?_)
  set l1 := natEnc p.1
  set l2 := natEnc p.2
  set m := max l1.length l2.length
  set B := m + 1
  set r := scanBits step l1 l2 s0
  have hr_len : r.1.length = m := scanBits_length step l1 l2 s0
  let s0St : Store binΓ (Binσ S) :=
    ⟨(none, none, false, s0), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | _ => []⟩
  let s1 : Store binΓ (Binσ S) :=
    ⟨(none, none, true, s0), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | _ => []⟩
  let s2 : Store binΓ (Binσ S) :=
    ⟨(none, none, false, s0), fun k => match k with | .kIn => l2 | .kTmp => l1.reverse | _ => []⟩
  let s3 : Store binΓ (Binσ S) :=
    ⟨(none, none, false, s0), fun k => match k with | .kIn => l2 | .kA => l1 | _ => []⟩
  let s4 : Store binΓ (Binσ S) :=
    ⟨(none, none, true, s0), fun k => match k with | .kIn => l2 | .kA => l1 | _ => []⟩
  let s5 : Store binΓ (Binσ S) :=
    ⟨(none, none, false, r.2), fun k => match k with | .kRes => r.1.reverse | _ => []⟩
  let s6 : Store binΓ (Binσ S) :=
    ⟨(none, none, false, r.2), fun k => match k with | .kOut => natEnc (f p) | _ => []⟩
  let s7 : Store binΓ (Binσ S) :=
    ⟨(none, none, false, s0), fun k => match k with | .kOut => natEnc (f p) | _ => []⟩
  have hs0 : initStore BinK.kIn (none, none, false, s0) ((pairBitEnc natEnc natEnc p).map (Equiv.refl Bool)) = s0St := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs7 : s7 = haltStore BinK.kOut (none, none, false, s0) ((natEnc (f p)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r0 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, s0)) .done)) s0St 1 0 B s1 :=
    RunsWithin.act_le _ s0St
      (by rw [bin_storeWorkSpace]; simp [s0St])
      (by change storeWorkSpace BinK.kIn BinK.kOut s1 ≤ B; rw [bin_storeWorkSpace]; simp [s1])
  have r1 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act binPopPair)) s1 (2 * l1.length + 3) 0 B s2 := by
    have hr := binPopPairLoop_spec (fun _ => prog) s0 l1 l2 [] B (by simp [B, m]; omega)
    have hs1_eq : (⟨(none, none, true, s0), fun k => match k with
        | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | _ => []⟩ : Store binΓ (Binσ S)) = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    have hs2_eq : (⟨(none, none, false, s0), fun k => match k with
        | .kIn => l2 | .kTmp => l1.reverse ++ [] | _ => []⟩ : Store binΓ (Binσ S)) = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
    rw [hs1_eq, hs2_eq] at hr; exact hr
  have r2 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (transferMapStackProg BinK.kTmp BinK.kA _root_.id binSl) s2 (2 * l1.length + 2) 0 B s3 := by
    have hr := transferMapStackProg_spec (k₀ := BinK.kIn) (k₁ := BinK.kOut) (body := fun _ => prog)
      BinK.kTmp BinK.kA (by decide) _root_.id binSl s2
    have hws2 : storeWorkSpace BinK.kIn BinK.kOut s2 = l1.length := by rw [bin_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk BinK.kTmp).length = l1.length := by simp [s2]
    have hcond : (BinK.kTmp ≠ BinK.kIn ∧ BinK.kTmp ≠ BinK.kOut) ∨ BinK.kA = BinK.kIn ∨ BinK.kA = BinK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, s0)) .done)) s3 1 0 B s4 :=
    RunsWithin.act_le _ s3
      (by rw [bin_storeWorkSpace]; simp [s3, B, m]; omega)
      (by change storeWorkSpace BinK.kIn BinK.kOut s4 ≤ B; rw [bin_storeWorkSpace]; simp [s4, B, m]; omega)
  have r4 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (binScanStep step))) s4 (2 * m + 3) 0 B s5 := by
    have hr := binScanLoop_spec step (fun _ => prog) B l1 l2 [] s0 (by simp [B, m])
    have hs4_eq : (⟨(none, none, true, s0), fun k => match k with
        | .kIn => l2 | .kA => l1 | .kRes => [] | _ => []⟩ : Store binΓ (Binσ S)) = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    have hs5_eq : (⟨(none, none, false, (scanBits step l1 l2 s0).2), fun k => match k with
        | .kRes => (scanBits step l1 l2 s0).1.reverse ++ [] | _ => []⟩ : Store binΓ (Binσ S)) = s5 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [r]
    rw [hs4_eq, hs5_eq] at hr; exact hr
  -- Stage 4: Finalization according to `finish r.2`
  have hfin_eq : applyFinMode (finish r.2) r.1 = natEnc (f p) := hspec p
  have r5 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.cond (fun v => decide (finish v.2.2.2 = .clear))
        (clearStackProg BinK.kRes binSl)
        (.cond (fun v => decide (finish v.2.2.2 = .pushTrue))
          (.seq (.act (.push BinK.kRes (fun _ => true) .done))
                (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl))
          (.seq (.act (.load (fun v => (none, none, true, v.2.2.2)) .done))
          (.seq (.loop (fun v => v.2.2.1) (.act stripResAct))
                (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl)))))
      s5 (4 * m + 8) 0 B s6 := by
    cases hfm : finish r.2 with
    | clear =>
      have hout : natEnc (f p) = [] := by rw [← hfin_eq, hfm]; rfl
      have hclr := clearStackProg_spec (k₀ := BinK.kIn) (k₁ := BinK.kOut) (body := fun _ => prog)
        BinK.kRes binSl s5
      have hws5 : storeWorkSpace BinK.kIn BinK.kOut s5 = m := by rw [bin_storeWorkSpace]; simp [s5, hr_len]
      have hlen5 : (s5.stk BinK.kRes).length = m := by simp [s5, hr_len]
      rw [hws5, hlen5] at hclr
      have rClr : RunsWithin BinK.kIn BinK.kOut (fun _ => prog) (clearStackProg BinK.kRes binSl)
          s5 (2 * m + 2) 0 B s6 := by
        refine runsWithin_congr_end (hclr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5, hout, Function.update]
      exact (RunsWithin.cond_true (by simp [s5, hfm]) rClr).mono (by omega) le_rfl le_rfl
    | pushTrue =>
      have hout : natEnc (f p) = r.1 ++ [true] := by rw [← hfin_eq, hfm]; rfl
      let s5a : Store binΓ (Binσ S) := ⟨(none, none, false, r.2), fun k => match k with | .kRes => true :: r.1.reverse | _ => []⟩
      have rPush : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
          (.act (.push BinK.kRes (fun _ => true) .done)) s5 1 0 B s5a := by
        have hrun : (Action.push (Γ := binΓ) (σ := Binσ S) BinK.kRes (fun _ => true) .done).run s5 = s5a := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s5, Function.update]
        rw [← hrun]
        exact RunsWithin.act_le _ s5
          (by rw [bin_storeWorkSpace]; simp [s5, hr_len, B])
          (by rw [hrun, bin_storeWorkSpace]; simp [s5a, hr_len, B])
      have rTr : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
          (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl) s5a (2 * (m + 1) + 2) 0 B s6 := by
        have hr := transferMapStackProg_spec (k₀ := BinK.kIn) (k₁ := BinK.kOut) (body := fun _ => prog)
          BinK.kRes BinK.kOut (by decide) _root_.id binSl s5a
        have hws5a : storeWorkSpace BinK.kIn BinK.kOut s5a = m + 1 := by rw [bin_storeWorkSpace]; simp [s5a, hr_len]
        have hlen5a : (s5a.stk BinK.kRes).length = m + 1 := by simp [s5a, hr_len]
        simp only [or_true, ↓reduceIte, add_zero, hws5a, hlen5a] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5a, hout, Function.update]
      exact (RunsWithin.cond_false (by simp [s5, hfm])
        (RunsWithin.cond_true (by simp [s5, hfm]) (rPush.seq rTr))).mono (by omega) (by simp) (by simp)
    | strip =>
      have hout : natEnc (f p) = (stripLeadingFalse r.1.reverse).reverse := by
        rw [← hfin_eq, hfm, applyFinMode, stripLeadingFalse_reverse]
      let s5a : Store binΓ (Binσ S) := ⟨(none, none, true, r.2), fun k => match k with | .kRes => r.1.reverse | _ => []⟩
      let s5b : Store binΓ (Binσ S) := ⟨(none, none, false, r.2), fun k => match k with | .kRes => stripLeadingFalse r.1.reverse | _ => []⟩
      have rLoad : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
          (.act (.load (fun v => (none, none, true, v.2.2.2)) .done)) s5 1 0 B s5a :=
        RunsWithin.act_le _ s5
          (by rw [bin_storeWorkSpace]; simp [s5, hr_len, B])
          (by change storeWorkSpace BinK.kIn BinK.kOut s5a ≤ B; rw [bin_storeWorkSpace]; simp [s5a, hr_len, B])
      have rStrip : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act stripResAct)) s5a (2 * m + 3) 0 B s5b := by
        have hlen_rev : r.1.reverse.length = m := by simp [hr_len]
        simpa [s5a, s5b, hlen_rev] using stripResLoop_spec (fun _ => prog) r.2 r.1.reverse B (by omega)
      have rTr : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
          (transferMapStackProg BinK.kRes BinK.kOut _root_.id binSl) s5b (2 * m + 2) 0 B s6 := by
        have hr := transferMapStackProg_spec (k₀ := BinK.kIn) (k₁ := BinK.kOut) (body := fun _ => prog)
          BinK.kRes BinK.kOut (by decide) _root_.id binSl s5b
        have hle_st : (stripLeadingFalse r.1.reverse).length ≤ m := by
          have := stripLeadingFalse_length_le r.1.reverse; simp [hr_len] at this; exact this
        have hws5b : storeWorkSpace BinK.kIn BinK.kOut s5b ≤ B := by rw [bin_storeWorkSpace]; simp [s5b]; omega
        have hlen5b : (s5b.stk BinK.kRes).length ≤ m := hle_st
        simp only [or_true, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl hws5b) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5b, hout, Function.update]
      exact (RunsWithin.cond_false (by simp [s5, hfm])
        (RunsWithin.cond_false (by simp [s5, hfm]) (rLoad.seq (rStrip.seq rTr)))).mono
          (by omega) (by simp) (by simp)
  have r6 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, false, s0)) .done)) s6 1 0 B s7 :=
    RunsWithin.act_le _ s6
      (by rw [bin_storeWorkSpace]; simp [s6])
      (by change storeWorkSpace BinK.kIn BinK.kOut s7 ≤ B; rw [bin_storeWorkSpace]; simp [s7])
  rw [hs0, ← hs7]
  exact (r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))))).mono (by omega) (by simp) (by simp)

/-! ### `tmNatAdd`, `tmNatSub`, `tmNatXor` via `tmPairBitTransducer` -/

private def addStep (c a b : Bool) : Bool × Bool :=
  (xor a (xor b c), (a && b) || (c && (a != b)))

private lemma bitsToNat_scanBits_add :
    ∀ (la lb : List Bool) (c : Bool),
      bitsToNat (scanBits addStep la lb c).1 +
        2 ^ max la.length lb.length * (if (scanBits addStep la lb c).2 then 1 else 0) =
      bitsToNat la + bitsToNat lb + (if c then 1 else 0) := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro c
    cases la with
    | nil =>
      cases lb with
      | nil => cases c <;> simp [scanBits]
      | cons b bs =>
        have hrec := ih (0 + bs.length) (by simp at hn; omega) [] bs rfl (addStep c false b).2
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, List.length_nil, List.length_cons,
          Nat.zero_max, Nat.pow_succ] at hrec ⊢
        cases c <;> cases b <;> simp [addStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega
    | cons a as =>
      cases lb with
      | nil =>
        have hrec := ih (as.length + 0) (by simp at hn; omega) as [] rfl (addStep c a false).2
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, List.length_nil, List.length_cons,
          Nat.max_zero, Nat.pow_succ] at hrec ⊢
        cases c <;> cases a <;> simp [addStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega
      | cons b bs =>
        have hrec := ih (as.length + bs.length) (by simp at hn; omega) as bs rfl (addStep c a b).2
        simp only [scanBits, bitsToNat_cons, List.length_cons, Nat.succ_max_succ, Nat.pow_succ] at hrec ⊢
        cases c <;> cases a <;> cases b <;> simp [addStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega

/-- Linear-time binary addition `(a, b) ↦ a + b` over `pairBitEnc natEnc natEnc`. -/
noncomputable def tmNatAdd :
    TM2Spec (pairBitEnc natEnc natEnc) natEnc (fun p => p.1 + p.2) :=
  tmPairBitTransducer false addStep (fun c => if c then .pushTrue else .strip) (fun p => p.1 + p.2) (by
    intro p
    dsimp only
    have hsum := bitsToNat_scanBits_add (natEnc p.1) (natEnc p.2) false
    rw [bitsToNat_natEnc, bitsToNat_natEnc] at hsum
    have hlen := scanBits_length addStep (natEnc p.1) (natEnc p.2) false
    cases hc : (scanBits addStep (natEnc p.1) (natEnc p.2) false).2 with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsum ⊢
      simp only [applyFinMode, ← natEnc_bitsToNat, hsum]
    | true =>
      simp only [hc, ↓reduceIte, mul_one, add_zero, Bool.false_eq_true] at hsum ⊢
      have hval : bitsToNat ((scanBits addStep (natEnc p.1) (natEnc p.2) false).1 ++ [true]) = p.1 + p.2 := by
        rw [bitsToNat_append, hlen]; simp [bitsToNat]; omega
      have hne : (scanBits addStep (natEnc p.1) (natEnc p.2) false).1 ++ [true] ≠ [] := by simp
      have hst : stripTrailingFalse ((scanBits addStep (natEnc p.1) (natEnc p.2) false).1 ++ [true]) =
          (scanBits addStep (natEnc p.1) (natEnc p.2) false).1 ++ [true] := by
        rw [← stripLeadingFalse_reverse, List.reverse_append, List.reverse_singleton,
          List.singleton_append, stripLeadingFalse, List.reverse_cons, List.reverse_reverse]
      rw [applyFinMode, ← hval, natEnc_bitsToNat, hst])

lemma tmNatAdd_timeOf_le (p : ℕ × ℕ) :
    tmNatAdd.timeOf p ≤ 10 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 24 := by
  change 4 * (natEnc p.1).length + 6 * max (natEnc p.1).length (natEnc p.2).length + 22 + 2 ≤ _
  omega

lemma tmNatAdd_spaceOf_le (p : ℕ × ℕ) :
    tmNatAdd.spaceOf p ≤ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 5 := by
  change max (natEnc p.1).length (natEnc p.2).length + 1 + 0 + 1 +
    (pairBitEnc natEnc natEnc p).length + (natEnc (p.1 + p.2)).length ≤ _
  have h1 := natEnc_length_add_le p.1 p.2
  rw [pairBitEnc_length]
  omega

private def subStep (bw a b : Bool) : Bool × Bool :=
  (xor a (xor b bw), (!a && (b || bw)) || (b && bw))

private lemma bitsToNat_scanBits_sub :
    ∀ (la lb : List Bool) (bw : Bool),
      bitsToNat la + 2 ^ max la.length lb.length * (if (scanBits subStep la lb bw).2 then 1 else 0) =
      bitsToNat lb + (if bw then 1 else 0) + bitsToNat (scanBits subStep la lb bw).1 := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro bw
    cases la with
    | nil =>
      cases lb with
      | nil => cases bw <;> simp [scanBits]
      | cons b bs =>
        have hrec := ih (0 + bs.length) (by simp at hn; omega) [] bs rfl (subStep bw false b).2
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, List.length_nil, List.length_cons,
          Nat.zero_max, Nat.pow_succ] at hrec ⊢
        cases bw <;> cases b <;> simp [subStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega
    | cons a as =>
      cases lb with
      | nil =>
        have hrec := ih (as.length + 0) (by simp at hn; omega) as [] rfl (subStep bw a false).2
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, List.length_nil, List.length_cons,
          Nat.max_zero, Nat.pow_succ] at hrec ⊢
        cases bw <;> cases a <;> simp [subStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega
      | cons b bs =>
        have hrec := ih (as.length + bs.length) (by simp at hn; omega) as bs rfl (subStep bw a b).2
        simp only [scanBits, bitsToNat_cons, List.length_cons, Nat.succ_max_succ, Nat.pow_succ] at hrec ⊢
        cases bw <;> cases a <;> cases b <;> simp [subStep] at hrec ⊢ <;> split_ifs at hrec ⊢ <;> omega

/-- Linear-time truncated binary subtraction `(a, b) ↦ a - b` (properly stripped!). -/
noncomputable def tmNatSub :
    TM2Spec (pairBitEnc natEnc natEnc) natEnc (fun p => p.1 - p.2) :=
  tmPairBitTransducer false subStep (fun bw => if bw then .clear else .strip) (fun p => p.1 - p.2) (by
    intro p
    dsimp only
    have hsub := bitsToNat_scanBits_sub (natEnc p.1) (natEnc p.2) false
    rw [bitsToNat_natEnc, bitsToNat_natEnc] at hsub
    have hlen := scanBits_length subStep (natEnc p.1) (natEnc p.2) false
    have hlt : bitsToNat (scanBits subStep (natEnc p.1) (natEnc p.2) false).1 <
        2 ^ max (natEnc p.1).length (natEnc p.2).length := by
      rw [← hlen]; exact bitsToNat_lt_two_pow _
    cases hbw : (scanBits subStep (natEnc p.1) (natEnc p.2) false).2 with
    | false =>
      simp only [hbw, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsub ⊢
      have hval : bitsToNat (scanBits subStep (natEnc p.1) (natEnc p.2) false).1 = p.1 - p.2 := by omega
      simp only [applyFinMode, ← natEnc_bitsToNat, hval]
    | true =>
      simp only [hbw, ↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hsub ⊢
      have hzero : p.1 - p.2 = 0 := by omega
      rw [applyFinMode, hzero, natEnc_zero])

lemma tmNatSub_timeOf_le (p : ℕ × ℕ) :
    tmNatSub.timeOf p ≤ 10 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 24 := by
  change 4 * (natEnc p.1).length + 6 * max (natEnc p.1).length (natEnc p.2).length + 22 + 2 ≤ _
  omega

lemma tmNatSub_spaceOf_le (p : ℕ × ℕ) :
    tmNatSub.spaceOf p ≤ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change max (natEnc p.1).length (natEnc p.2).length + 1 + 0 + 1 +
    (pairBitEnc natEnc natEnc p).length + (natEnc (p.1 - p.2)).length ≤ _
  have h1 := natEnc_length_sub_le p.1 p.2
  rw [pairBitEnc_length]
  omega

private def xorStep (_ : Unit) (a b : Bool) : Bool × Unit := (xor a b, ())

private lemma bitsToNat_scanBits_xor :
    ∀ (la lb : List Bool),
      bitsToNat (scanBits xorStep la lb ()).1 = bitsToNat la ^^^ bitsToNat lb := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    cases la with
    | nil =>
      cases lb with
      | nil => simp [scanBits]
      | cons b bs =>
        have hrec := ih (0 + bs.length) (by simp at hn; omega) [] bs rfl
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, Nat.zero_xor] at hrec ⊢
        rw [hrec]
        cases b <;> simp [xorStep]
    | cons a as =>
      cases lb with
      | nil =>
        have hrec := ih (as.length + 0) (by simp at hn; omega) as [] rfl
        simp only [scanBits, bitsToNat_cons, bitsToNat_nil, Nat.xor_zero] at hrec ⊢
        rw [hrec]
        cases a <;> simp [xorStep]
      | cons b bs =>
        have hrec := ih (as.length + bs.length) (by simp at hn; omega) as bs rfl
        simp only [scanBits, bitsToNat_cons, xorStep]
        rw [hrec]
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          have ht0 : ∀ x, Nat.testBit (2 * x) 0 = false := fun x => by
            rw [Nat.testBit_zero]; have : (2 * x) % 2 = 0 := by omega
            simp [this]
          have ht1 : ∀ x, Nat.testBit (1 + 2 * x) 0 = true := fun x => by
            rw [Nat.testBit_zero]; have : (1 + 2 * x) % 2 = 1 := by omega
            simp [this]
          cases a <;> cases b <;> (simp [ht0, ht1]; try omega)
        | succ k =>
          have hts0 : ∀ x, Nat.testBit (2 * x) (k + 1) = Nat.testBit x k := fun x => by
            rw [Nat.testBit_succ]; have : (2 * x) / 2 = x := by omega
            rw [this]
          have hts1 : ∀ x, Nat.testBit (1 + 2 * x) (k + 1) = Nat.testBit x k := fun x => by
            rw [Nat.testBit_succ]; have : (1 + 2 * x) / 2 = x := by omega
            rw [this]
          cases a <;> cases b <;> simp [Nat.testBit_xor, hts0, hts1]

/-- Linear-time bitwise XOR `(a, b) ↦ a ^^^ b` over `pairBitEnc natEnc natEnc`. -/
noncomputable def tmNatXor :
    TM2Spec (pairBitEnc natEnc natEnc) natEnc (fun p => p.1 ^^^ p.2) :=
  tmPairBitTransducer () xorStep (fun _ => .strip) (fun p => p.1 ^^^ p.2) (by
    intro p
    dsimp only
    rw [applyFinMode, ← natEnc_bitsToNat, bitsToNat_scanBits_xor, bitsToNat_natEnc, bitsToNat_natEnc])

lemma tmNatXor_timeOf_le (p : ℕ × ℕ) :
    tmNatXor.timeOf p ≤ 10 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 24 := by
  change 4 * (natEnc p.1).length + 6 * max (natEnc p.1).length (natEnc p.2).length + 22 + 2 ≤ _
  omega

lemma tmNatXor_spaceOf_le (p : ℕ × ℕ) :
    tmNatXor.spaceOf p ≤ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change max (natEnc p.1).length (natEnc p.2).length + 1 + 0 + 1 +
    (pairBitEnc natEnc natEnc p).length + (natEnc (p.1 ^^^ p.2)).length ≤ _
  have hxor_len : (natEnc (p.1 ^^^ p.2)).length ≤ max (natEnc p.1).length (natEnc p.2).length := by
    have heq : natEnc (p.1 ^^^ p.2) = stripTrailingFalse (scanBits xorStep (natEnc p.1) (natEnc p.2) ()).1 := by
      rw [← natEnc_bitsToNat, bitsToNat_scanBits_xor, bitsToNat_natEnc, bitsToNat_natEnc]
    rw [heq]
    have h1 := stripTrailingFalse_length_le (scanBits xorStep (natEnc p.1) (natEnc p.2) ()).1
    rw [scanBits_length] at h1
    exact h1
  rw [pairBitEnc_length]
  omega

/-! ### Generic Synchronized LSB-First Pair-Bit Predicate (`Eq`, `Le`, `Lt`) -/

private def scanPred {S : Type} (step : S → Bool → Bool → S) :
    List Bool → List Bool → S → S
  | [], [], st => st
  | a :: as, [], st => scanPred step as [] (step st a false)
  | [], b :: bs, st => scanPred step [] bs (step st false b)
  | a :: as, b :: bs, st => scanPred step as bs (step st a b)

private def binPredStep {S : Type} (step : S → Bool → Bool → S) : Action binΓ (Binσ S) :=
  .pop .kA (fun v oa => (oa, v.2))
    (.pop .kIn (fun v ob => (v.1, ob, v.2.2))
      (.branch (fun v => v.1.isSome || v.2.1.isSome)
        (.load (fun v => (none, none, true, step v.2.2.2 (v.1.getD false) (v.2.1.getD false))) .done)
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private lemma binPredLoop_spec {S : Type} (step : S → Bool → Bool → S)
    (body : Unit → Prog Unit binΓ (Binσ S)) (B : ℕ) :
    ∀ (la lb : List Bool) (st : S),
      la.length ≤ B →
      RunsWithin BinK.kIn BinK.kOut body
        (.loop (fun v => v.2.2.1) (.act (binPredStep step)))
        ⟨(none, none, true, st), fun k => match k with | .kIn => lb | .kA => la | _ => []⟩
        (2 * max la.length lb.length + 3) 0 B
        ⟨(none, none, false, scanPred step la lb st), fun _ => []⟩ := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro st hB
    cases la with
    | nil =>
      cases lb with
      | nil =>
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun _ => []⟩
        let stOut : Store binΓ (Binσ S) := ⟨(none, none, false, st), fun _ => []⟩
        have hrun : (binPredStep step).run stIn = stOut := by
          dsimp only [binPredStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binPredStep step)) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [bin_storeWorkSpace]; simp [stIn]) (by rw [hrun, bin_storeWorkSpace]; simp [stOut])
        have r2 : RunsWithin BinK.kIn BinK.kOut body (.loop (fun v => v.2.2.1) (.act (binPredStep step))) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bin_storeWorkSpace]; simp [stOut])
        have hstIn_eq : (⟨(none, none, true, st), fun k => match k with | .kIn => [] | .kA => [] | _ => []⟩ : Store binΓ (Binσ S)) = stIn := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hstIn_eq]
        simpa [scanPred, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
          (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons b bs =>
        let st' := step st false b
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => b :: bs | .kA => [] | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, st'), fun k => match k with | .kIn => bs | .kA => [] | _ => []⟩
        have hrun : (binPredStep step).run stIn = stNext := by
          dsimp only [binPredStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binPredStep step)) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [bin_storeWorkSpace]; simp [stIn]) (by rw [hrun, bin_storeWorkSpace]; simp [stNext])
        have rRest := ih (0 + bs.length) (by simp at hn; omega) [] bs rfl st' (by simp)
        simpa [scanPred, st'] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons a as =>
      cases lb with
      | nil =>
        let st' := step st a false
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => [] | .kA => a :: as | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, st'), fun k => match k with | .kIn => [] | .kA => as | _ => []⟩
        have hrun : (binPredStep step).run stIn = stNext := by
          dsimp only [binPredStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binPredStep step)) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (as.length + 0) (by simp at hn; omega) as [] rfl st' (by simp at hB; omega)
        simpa [scanPred, st'] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons b bs =>
        let st' := step st a b
        let stIn : Store binΓ (Binσ S) := ⟨(none, none, true, st), fun k => match k with | .kIn => b :: bs | .kA => a :: as | _ => []⟩
        let stNext : Store binΓ (Binσ S) := ⟨(none, none, true, st'), fun k => match k with | .kIn => bs | .kA => as | _ => []⟩
        have hrun : (binPredStep step).run stIn = stNext := by
          dsimp only [binPredStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin BinK.kIn BinK.kOut body (.act (binPredStep step)) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn (by rw [bin_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, bin_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (as.length + bs.length) (by simp at hn; omega) as bs rfl st' (by simp at hB; omega)
        simpa [scanPred, st'] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- Generic linear-time synchronized LSB-first pair-bit predicate on `pairBitEnc natEnc natEnc`. -/
private noncomputable def tmPairBitPred
    {S : Type} [Fintype S] (s0 : S)
    (step : S → Bool → Bool → S) (out : S → Bool)
    (p : ℕ × ℕ → Bool)
    (hspec : ∀ x : ℕ × ℕ, out (scanPred step (natEnc x.1) (natEnc x.2) s0) = p x) :
    TM2Spec (pairBitEnc natEnc natEnc) boolBitEnc p := by
  let prog : Prog Unit binΓ (Binσ S) :=
    .seq (.act (.load (fun _ => (none, none, true, s0)) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act binPopPair))
    (.seq (transferMapStackProg BinK.kTmp BinK.kA _root_.id binSl)
    (.seq (.act (.load (fun _ => (none, none, true, s0)) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (binPredStep step)))
          (.act (.push BinK.kOut (fun v => out v.2.2.2) (.load (fun _ => (none, none, false, s0)) .done)))))))
  refine TM2Spec.of_stackProg (K := BinK) (Γ := binΓ) (σ := Binσ S) (P := Unit)
    (pairBitEnc natEnc natEnc) boolBitEnc p .kIn .kOut (none, none, false, s0)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨binPopPair_noPush, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨by decide, trivial⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨binPopPair_noPop, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩)
    (fun x => 4 * (natEnc x.1).length + 2 * max (natEnc x.1).length (natEnc x.2).length + 11)
    0
    (fun x => (natEnc x.1).length)
    (fun x => ?_)
  set l1 := natEnc x.1; set l2 := natEnc x.2
  let s0St : Store binΓ (Binσ S) := ⟨(none, none, false, s0), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | _ => []⟩
  let s1 : Store binΓ (Binσ S) := ⟨(none, none, true, s0), fun k => match k with | .kIn => doubleBits l1 ++ [true, false] ++ l2 | _ => []⟩
  let s2 : Store binΓ (Binσ S) := ⟨(none, none, false, s0), fun k => match k with | .kIn => l2 | .kTmp => l1.reverse | _ => []⟩
  let s3 : Store binΓ (Binσ S) := ⟨(none, none, false, s0), fun k => match k with | .kIn => l2 | .kA => l1 | _ => []⟩
  let s4 : Store binΓ (Binσ S) := ⟨(none, none, true, s0), fun k => match k with | .kIn => l2 | .kA => l1 | _ => []⟩
  let s5 : Store binΓ (Binσ S) := ⟨(none, none, false, scanPred step l1 l2 s0), fun _ => []⟩
  let s6 : Store binΓ (Binσ S) := ⟨(none, none, false, s0), fun k => match k with | .kOut => [p x] | _ => []⟩
  have hs0 : initStore BinK.kIn (none, none, false, s0) ((pairBitEnc natEnc natEnc x).map (Equiv.refl Bool)) = s0St := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs6 : s6 = haltStore BinK.kOut (none, none, false, s0) ((boolBitEnc (p x)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [boolBitEnc]
  have r0 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog) (.act (.load (fun _ => (none, none, true, s0)) .done)) s0St 1 0 l1.length s1 :=
    RunsWithin.act_le _ s0St (by rw [bin_storeWorkSpace]; simp [s0St])
      (by change storeWorkSpace BinK.kIn BinK.kOut s1 ≤ l1.length; rw [bin_storeWorkSpace]; simp [s1])
  have r1 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act binPopPair)) s1 (2 * l1.length + 3) 0 l1.length s2 := by
    have hr := binPopPairLoop_spec (fun _ => prog) s0 l1 l2 [] l1.length (by simp)
    have hs1_eq : (⟨(none, none, true, s0), fun k => match k with
        | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => [] | _ => []⟩ : Store binΓ (Binσ S)) = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    have hs2_eq : (⟨(none, none, false, s0), fun k => match k with
        | .kIn => l2 | .kTmp => l1.reverse ++ [] | _ => []⟩ : Store binΓ (Binσ S)) = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
    rw [hs1_eq, hs2_eq] at hr; exact hr
  have r2 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog) (transferMapStackProg BinK.kTmp BinK.kA _root_.id binSl) s2 (2 * l1.length + 2) 0 l1.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := BinK.kIn) (k₁ := BinK.kOut) (body := fun _ => prog)
      BinK.kTmp BinK.kA (by decide) _root_.id binSl s2
    have hws2 : storeWorkSpace BinK.kIn BinK.kOut s2 = l1.length := by rw [bin_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk BinK.kTmp).length = l1.length := by simp [s2]
    have hcond : (BinK.kTmp ≠ BinK.kIn ∧ BinK.kTmp ≠ BinK.kOut) ∨ BinK.kA = BinK.kIn ∨ BinK.kA = BinK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog) (.act (.load (fun _ => (none, none, true, s0)) .done)) s3 1 0 l1.length s4 :=
    RunsWithin.act_le _ s3 (by rw [bin_storeWorkSpace]; simp [s3])
      (by change storeWorkSpace BinK.kIn BinK.kOut s4 ≤ l1.length; rw [bin_storeWorkSpace]; simp [s4])
  have r4 := binPredLoop_spec step (fun _ => prog) l1.length l1 l2 s0 le_rfl
  have r5 : RunsWithin BinK.kIn BinK.kOut (fun _ => prog)
      (.act (.push BinK.kOut (fun v => out v.2.2.2) (.load (fun _ => (none, none, false, s0)) .done)))
      s5 1 0 l1.length s6 := by
    have hrun : (Action.push (Γ := binΓ) (σ := Binσ S) BinK.kOut (fun v => out v.2.2.2)
        (.load (fun _ => (none, none, false, s0)) .done)).run s5 = s6 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | kOut => simp only [s5, Function.update, ↓reduceDIte, List.cons.injEq, and_true]; exact hspec x
      | _ => simp [s5, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s5 (by rw [bin_storeWorkSpace]; simp [s5]) (by rw [hrun, bin_storeWorkSpace]; simp [s6])
  rw [hs0, ← hs6]
  refine (r0.seq (r1.seq (r2.seq (r3.seq (r4.seq r5))))).mono (by omega) (by simp) (by simp)

/-! ### `tmNatEq`, `tmNatLe`, `tmNatLt` via `tmPairBitPred` -/

private def eqStep (acc a b : Bool) : Bool := acc && (a == b)

private lemma scanPred_eq_iff :
    ∀ (la lb : List Bool) (acc : Bool),
      scanPred eqStep la lb acc = (acc && decide (bitsToNat la = bitsToNat lb)) := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro acc
    cases la with
    | nil =>
      cases lb with
      | nil => simp [scanPred]
      | cons b bs =>
        rw [scanPred, ih (0 + bs.length) (by simp at hn; omega) [] bs rfl]
        cases acc with
        | false => cases b <;> simp [eqStep]
        | true =>
          cases b with
          | false =>
            by_cases h : bitsToNat bs = 0
            · simp [eqStep, h]
            · simp [eqStep, h, Ne.symm h]
          | true =>
            have hne : 0 ≠ 1 + 2 * bitsToNat bs := by omega
            simp [eqStep, hne]
    | cons a as =>
      cases lb with
      | nil =>
        rw [scanPred, ih (as.length + 0) (by simp at hn; omega) as [] rfl]
        cases acc with
        | false => cases a <;> simp [eqStep]
        | true =>
          cases a with
          | false =>
            by_cases h : bitsToNat as = 0
            · simp [eqStep, h]
            · simp [eqStep, h]
          | true =>
            simp [eqStep]
      | cons b bs =>
        rw [scanPred, ih (as.length + bs.length) (by simp at hn; omega) as bs rfl]
        cases acc with
        | false => cases a <;> cases b <;> simp [eqStep]
        | true =>
          cases a <;> cases b <;> (simp [eqStep]; try omega)

/-- Linear-time equality test `(a, b) ↦ decide (a = b)` over `pairBitEnc natEnc natEnc`. -/
noncomputable def tmNatEq :
    TM2Spec (pairBitEnc natEnc natEnc) boolBitEnc (fun p => decide (p.1 = p.2)) :=
  tmPairBitPred true eqStep _root_.id (fun p => decide (p.1 = p.2)) (fun p => by
    simp [scanPred_eq_iff, bitsToNat_natEnc])

lemma tmNatEq_timeOf_le (p : ℕ × ℕ) :
    tmNatEq.timeOf p ≤ 6 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 13 := by
  change 4 * (natEnc p.1).length + 2 * max (natEnc p.1).length (natEnc p.2).length + 11 + 2 ≤ _
  omega

lemma tmNatEq_spaceOf_le (p : ℕ × ℕ) :
    tmNatEq.spaceOf p ≤ 3 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change (natEnc p.1).length + 0 + 1 + (pairBitEnc natEnc natEnc p).length +
    (boolBitEnc (decide (p.1 = p.2))).length ≤ _
  rw [pairBitEnc_length]; simp [boolBitEnc]; omega

private def cmpStep (acc a b : Bool) : Bool := if a == b then acc else b

private lemma scanPred_cmp_le :
    ∀ (la lb : List Bool) (acc : Bool),
      scanPred cmpStep la lb acc =
        if bitsToNat la = bitsToNat lb then acc else decide (bitsToNat la < bitsToNat lb) := by
  intro la lb
  generalize hn : la.length + lb.length = n
  induction n using Nat.strong_induction_on generalizing la lb with
  | h n ih =>
    intro acc
    cases la with
    | nil =>
      cases lb with
      | nil => simp [scanPred]
      | cons b bs =>
        rw [scanPred, ih (0 + bs.length) (by simp at hn; omega) [] bs rfl]
        by_cases h : bitsToNat bs = 0
        · cases b <;> simp [cmpStep, h]
        · have hpos : 0 < bitsToNat bs := Nat.pos_of_ne_zero h
          cases b with
          | false =>
            have h1 : 0 ≠ 2 * bitsToNat bs := by omega
            have h2 : 0 < 2 * bitsToNat bs := by omega
            simp [Ne.symm h, hpos, h1, h2]
          | true =>
            have h1 : 0 ≠ 1 + 2 * bitsToNat bs := by omega
            have h2 : 0 < 1 + 2 * bitsToNat bs := by omega
            simp [Ne.symm h, hpos, h1, h2]
    | cons a as =>
      cases lb with
      | nil =>
        rw [scanPred, ih (as.length + 0) (by simp at hn; omega) as [] rfl]
        by_cases h : bitsToNat as = 0
        · cases a <;> simp [cmpStep, h]
        · cases a with
          | false =>
            have h1 : 2 * bitsToNat as ≠ 0 := by omega
            have h2 : ¬ (2 * bitsToNat as < 0) := by omega
            simp [h, h1, h2]
          | true =>
            have h2 : ¬ (1 + 2 * bitsToNat as < 0) := by omega
            simp [h, h2]
      | cons b bs =>
        rw [scanPred, ih (as.length + bs.length) (by simp at hn; omega) as bs rfl]
        rcases Nat.lt_trichotomy (bitsToNat as) (bitsToNat bs) with hlt | heq | hgt
        · have hne : bitsToNat as ≠ bitsToNat bs := ne_of_lt hlt
          cases a <;> cases b <;> (simp [hne, hlt]; try (split_ifs <;> omega))
        · cases a <;> cases b <;> simp [cmpStep, heq]
        · have hne : bitsToNat as ≠ bitsToNat bs := ne_of_gt hgt
          have hnotlt : ¬ (bitsToNat as < bitsToNat bs) := not_lt.mpr (le_of_lt hgt)
          cases a <;> cases b <;> (simp [hne, hnotlt]; try (split_ifs <;> omega))

/-- Linear-time comparison `(a, b) ↦ decide (a ≤ b)` over `pairBitEnc natEnc natEnc`. -/
noncomputable def tmNatLe :
    TM2Spec (pairBitEnc natEnc natEnc) boolBitEnc (fun p => decide (p.1 ≤ p.2)) :=
  tmPairBitPred true cmpStep _root_.id (fun p => decide (p.1 ≤ p.2)) (fun p => by
    simp only [id_eq, scanPred_cmp_le, bitsToNat_natEnc]
    by_cases h : p.1 = p.2
    · rw [h]; simp
    · simp only [h, ↓reduceIte]; by_cases hlt : p.1 < p.2 <;> simp [hlt] <;> omega)

lemma tmNatLe_timeOf_le (p : ℕ × ℕ) :
    tmNatLe.timeOf p ≤ 6 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 13 := by
  change 4 * (natEnc p.1).length + 2 * max (natEnc p.1).length (natEnc p.2).length + 11 + 2 ≤ _
  omega

lemma tmNatLe_spaceOf_le (p : ℕ × ℕ) :
    tmNatLe.spaceOf p ≤ 3 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change (natEnc p.1).length + 0 + 1 + (pairBitEnc natEnc natEnc p).length +
    (boolBitEnc (decide (p.1 ≤ p.2))).length ≤ _
  rw [pairBitEnc_length]; simp [boolBitEnc]; omega

/-- Linear-time strict comparison `(a, b) ↦ decide (a < b)` over `pairBitEnc natEnc natEnc`. -/
noncomputable def tmNatLt :
    TM2Spec (pairBitEnc natEnc natEnc) boolBitEnc (fun p => decide (p.1 < p.2)) :=
  tmPairBitPred false cmpStep _root_.id (fun p => decide (p.1 < p.2)) (fun p => by
    simp only [id_eq, scanPred_cmp_le, bitsToNat_natEnc]
    by_cases h : p.1 = p.2
    · rw [h]; simp
    · simp [h])

lemma tmNatLt_timeOf_le (p : ℕ × ℕ) :
    tmNatLt.timeOf p ≤ 6 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 13 := by
  change 4 * (natEnc p.1).length + 2 * max (natEnc p.1).length (natEnc p.2).length + 11 + 2 ≤ _
  omega

lemma tmNatLt_spaceOf_le (p : ℕ × ℕ) :
    tmNatLt.spaceOf p ≤ 3 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change (natEnc p.1).length + 0 + 1 + (pairBitEnc natEnc natEnc p).length +
    (boolBitEnc (decide (p.1 < p.2))).length ≤ _
  rw [pairBitEnc_length]; simp [boolBitEnc]; omega

/-! ### Core Linear-Time Unary Primitives (`tmNatShiftL1`, `tmNatShiftR1`, `tmNatMod2`, `tmNatBitLen`) -/

/-- Linear-time left shift `n ↦ 2 * n` (preserves canonical `0 ↦ []`). -/
noncomputable def tmNatShiftL1 : TM2Spec natEnc natEnc (fun n => 2 * n) := by
  let prog : Prog Unit prepΓ (Option Bool) :=
    .seq (.act (.peek PrepK.kIn (fun _ o => o) .done))
    (.cond (fun v => v.isSome)
      (.seq (.act (.load (fun _ => none) .done))
      (.seq (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl)
      (.seq (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl)
            (.act (.push PrepK.kOut (fun _ => false) .done)))))
      (.act .done))
  refine TM2Spec.of_stackProg (K := PrepK) (Γ := prepΓ) (σ := Option Bool) (P := Unit)
    natEnc natEnc (fun n => 2 * n) .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩⟩, trivial⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩, trivial⟩⟩)
    (fun n => 4 * (natEnc n).length + 8) 0 (fun n => (natEnc n).length)
    (fun n => ?_)
  set l := natEnc n
  let s0 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => l | _ => []⟩
  have hs0 : initStore PrepK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  by_cases hn : n = 0
  · subst hn
    have hl : l = [] := rfl
    have rPeek : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
        (.act (.peek PrepK.kIn (fun _ o => o) .done)) s0 1 0 0 s0 := by
      have heq : (Action.peek (Γ := prepΓ) (σ := Option Bool) PrepK.kIn (fun _ o => o) .done).run s0 = s0 := by
        simp [Action.run, s0, hl]
      rw [← heq]; exact RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; rfl) (by rw [heq, prep_storeWorkSpace]; rfl)
    have rDone : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog) (.act .done) s0 1 0 0 s0 :=
      RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; rfl) (by rw [prep_storeWorkSpace]; rfl)
    have hsEnd : s0 = haltStore PrepK.kOut (none : Option Bool) ((natEnc (2 * 0)).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [hl, natEnc_zero]
    rw [← hsEnd]
    exact (rPeek.seq (RunsWithin.cond_false rfl rDone)).mono (by simp [hl]) (by simp) (by simp [hl])
  · have hne : l ≠ [] := fun hz => hn (natEnc_eq_nil_iff.mp hz)
    cases hl : l with
    | nil => exact absurd hl hne
    | cons b bs =>
      have hlen_l : l.length = bs.length + 1 := by rw [hl]; rfl
      let sPeek : Store prepΓ (Option Bool) := ⟨some b, fun k => match k with | .kIn => l | _ => []⟩
      let s1 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kTmp => l.reverse | _ => []⟩
      let s2 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => l | _ => []⟩
      let s3 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => false :: l | _ => []⟩
      have rPeek : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.peek PrepK.kIn (fun _ o => o) .done)) s0 1 0 l.length sPeek := by
        have heq : (Action.peek (Γ := prepΓ) (σ := Option Bool) PrepK.kIn (fun _ o => o) .done).run s0 = sPeek := by
          simp [Action.run, s0, sPeek, hl]
        rw [← heq]; exact RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; simp [s0]) (by rw [heq, prep_storeWorkSpace]; simp [sPeek])
      have rClr : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.load (fun _ => none) .done)) sPeek 1 0 l.length s0 :=
        RunsWithin.act_le _ sPeek (by rw [prep_storeWorkSpace]; simp [sPeek])
          (by change storeWorkSpace PrepK.kIn PrepK.kOut s0 ≤ l.length; rw [prep_storeWorkSpace]; simp [s0])
      have r1 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl) s0 (2 * l.length + 2) 0 l.length s1 := by
        have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
          PrepK.kIn PrepK.kTmp (by decide) _root_.id prepSl s0
        have hws0 : storeWorkSpace PrepK.kIn PrepK.kOut s0 = 0 := by rw [prep_storeWorkSpace]; rfl
        have hlen : (s0.stk PrepK.kIn).length = l.length := rfl
        have hcond : ¬ ((PrepK.kIn ≠ PrepK.kIn ∧ PrepK.kIn ≠ PrepK.kOut) ∨ PrepK.kTmp = PrepK.kIn ∨ PrepK.kTmp = PrepK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s0, Function.update]
      have r2 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl) s1 (2 * l.length + 2) 0 l.length s2 := by
        have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
          PrepK.kTmp PrepK.kOut (by decide) _root_.id prepSl s1
        have hws1 : storeWorkSpace PrepK.kIn PrepK.kOut s1 = l.length := by rw [prep_storeWorkSpace]; simp [s1]
        have hlen : (s1.stk PrepK.kTmp).length = l.length := by simp [s1]
        simp only [or_true, ↓reduceIte, add_zero, hws1, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s1, Function.update]
      have r3 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
          (.act (.push PrepK.kOut (fun _ => false) .done)) s2 1 0 l.length s3 := by
        have heq : (Action.push (Γ := prepΓ) (σ := Option Bool) PrepK.kOut (fun _ => false) .done).run s2 = s3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [s2, Function.update]
        rw [← heq]; exact RunsWithin.act_le _ s2 (by rw [prep_storeWorkSpace]; simp [s2]) (by rw [heq, prep_storeWorkSpace]; simp [s3])
      have hs3 : s3 = haltStore PrepK.kOut (none : Option Bool) ((natEnc (2 * n)).map (Equiv.refl Bool)) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [natEnc_two_mul hn, l]
      rw [← hs3]
      exact (rPeek.seq (RunsWithin.cond_true rfl (rClr.seq (r1.seq (r2.seq r3))))).mono
        (by rw [hl]; simp only [List.length_cons]; omega) (by simp) (by simp [hlen_l])

lemma tmNatShiftL1_timeOf_le (n : ℕ) :
    tmNatShiftL1.timeOf n ≤ 4 * (natEnc n).length + 10 := le_rfl

lemma tmNatShiftL1_spaceOf_le (n : ℕ) :
    tmNatShiftL1.spaceOf n ≤ 3 * (natEnc n).length + 2 := by
  change (natEnc n).length + 0 + 1 + (natEnc n).length + (natEnc (2 * n)).length ≤ _
  have := natEnc_length_two_mul_le n; omega

/-- Linear-time right shift `n ↦ n / 2` (pops LSB from `kIn`, copies rest to `kOut`). -/
noncomputable def tmNatShiftR1 : TM2Spec natEnc natEnc (fun n => n / 2) := by
  let prog : Prog Unit prepΓ (Option Bool) :=
    .seq (.act (.pop PrepK.kIn (fun _ _ => none) .done))
    (.seq (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl)
          (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl))
  refine TM2Spec.of_stackProg (K := PrepK) (Γ := prepΓ) (σ := Option Bool) (P := Unit)
    natEnc natEnc (fun n => n / 2) .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun n => 4 * (natEnc n).length + 5) 0 (fun n => (natEnc n).length)
    (fun n => ?_)
  set l := natEnc n
  set tl := l.tail
  have htl_eq : tl = natEnc (n / 2) := (natEnc_div_two n).symm
  have htl_len : tl.length ≤ l.length := by simp [tl]
  let s0 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => l | _ => []⟩
  let s1 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => tl | _ => []⟩
  let s2 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kTmp => tl.reverse | _ => []⟩
  let s3 : Store prepΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => tl | _ => []⟩
  have hs0 : initStore PrepK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  have hs3 : s3 = haltStore PrepK.kOut (none : Option Bool) ((natEnc (n / 2)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [htl_eq]
  have r0 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog) (.act (.pop PrepK.kIn (fun _ _ => none) .done))
      s0 1 0 l.length s1 := by
    have heq : (Action.pop (Γ := prepΓ) (σ := Option Bool) PrepK.kIn (fun _ _ => none) .done).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [s0, Function.update, tl]
    rw [← heq]; exact RunsWithin.act_le _ s0 (by rw [prep_storeWorkSpace]; simp [s0]) (by rw [heq, prep_storeWorkSpace]; simp [s1])
  have r1 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
      (transferMapStackProg PrepK.kIn PrepK.kTmp _root_.id prepSl) s1 (2 * tl.length + 2) 0 l.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
      PrepK.kIn PrepK.kTmp (by decide) _root_.id prepSl s1
    have hws1 : storeWorkSpace PrepK.kIn PrepK.kOut s1 = 0 := by rw [prep_storeWorkSpace]; rfl
    have hlen1 : (s1.stk PrepK.kIn).length = tl.length := rfl
    have hcond : ¬ ((PrepK.kIn ≠ PrepK.kIn ∧ PrepK.kIn ≠ PrepK.kOut) ∨ PrepK.kTmp = PrepK.kIn ∨ PrepK.kTmp = PrepK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, zero_add, hlen1] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl htl_len) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, Function.update]
  have r2 : RunsWithin PrepK.kIn PrepK.kOut (fun _ => prog)
      (transferMapStackProg PrepK.kTmp PrepK.kOut _root_.id prepSl) s2 (2 * tl.length + 2) 0 l.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := PrepK.kIn) (k₁ := PrepK.kOut) (body := fun _ => prog)
      PrepK.kTmp PrepK.kOut (by decide) _root_.id prepSl s2
    have hws2 : storeWorkSpace PrepK.kIn PrepK.kOut s2 = tl.length := by rw [prep_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk PrepK.kTmp).length = tl.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl htl_len) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  rw [hs0, ← hs3]
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

lemma tmNatShiftR1_timeOf_le (n : ℕ) :
    tmNatShiftR1.timeOf n ≤ 4 * (natEnc n).length + 7 := le_rfl

lemma tmNatShiftR1_spaceOf_le (n : ℕ) :
    tmNatShiftR1.spaceOf n ≤ 3 * (natEnc n).length + 1 := by
  change (natEnc n).length + 0 + 1 + (natEnc n).length + (natEnc (n / 2)).length ≤ _
  have := natEnc_length_div_le n 2; omega

/-- Linear-time parity test `n ↦ decide (n % 2 = 1)` in `0` working space. -/
noncomputable def tmNatMod2 : TM2Spec natEnc boolBitEnc (fun n => decide (n % 2 = 1)) := by
  let peekPushAct : Action emptyΓ (Option Bool) :=
    .peek EmptyK.kIn (fun _ o => o)
      (.push EmptyK.kOut (fun v => v.getD false) (.load (fun _ => none) .done))
  let prog : Prog Unit emptyΓ (Option Bool) :=
    .seq (.act peekPushAct) (clearStackProg EmptyK.kIn emptySl)
  refine TM2Spec.of_stackProg (K := EmptyK) (Γ := emptyΓ) (σ := Option Bool) (P := Unit)
    natEnc boolBitEnc (fun n => decide (n % 2 = 1)) .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨⟨by decide, trivial⟩, clearStackProg_noPush _ _ _⟩)
    (fun _ => ⟨trivial, clearStackProg_noPop _ _ (by decide) _⟩)
    (fun n => 2 * (natEnc n).length + 3) 0 (fun _ => 0)
    (fun n => ?_)
  have hws0 : ∀ st : Store emptyΓ (Option Bool), storeWorkSpace EmptyK.kIn EmptyK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hfilt : (Finset.univ.filter (fun k : EmptyK => k ≠ EmptyK.kIn ∧ k ≠ EmptyK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hfilt, Finset.sum_empty]
  let s0 : Store emptyΓ (Option Bool) := initStore EmptyK.kIn none ((natEnc n).map (Equiv.refl Bool))
  let s1 : Store emptyΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => natEnc n | .kOut => [decide (n % 2 = 1)]⟩
  have hact : peekPushAct.run s0 = s1 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s0, initStore, Function.update, natEnc_head?_eq]
  have r1 : RunsWithin EmptyK.kIn EmptyK.kOut (fun _ => prog) (.act peekPushAct) s0 1 0 0 s1 := by
    rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [hws0]) (by rw [hws0])
  have r2 : RunsWithin EmptyK.kIn EmptyK.kOut (fun _ => prog)
      (clearStackProg EmptyK.kIn emptySl) s1 (2 * (natEnc n).length + 2) 0 0
      (haltStore EmptyK.kOut none ((boolBitEnc (decide (n % 2 = 1))).map (Equiv.refl Bool))) := by
    have hr := clearStackProg_spec (k₀ := EmptyK.kIn) (k₁ := EmptyK.kOut) (body := fun _ => prog)
      EmptyK.kIn emptySl s1
    rw [hws0] at hr
    have hlen : (s1.stk EmptyK.kIn).length = (natEnc n).length := rfl
    rw [hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, boolBitEnc, Function.update]
  exact (r1.seq r2).mono (by omega) (by simp) (by simp)

lemma tmNatMod2_timeOf_le (n : ℕ) :
    tmNatMod2.timeOf n ≤ 2 * (natEnc n).length + 5 := le_rfl

lemma tmNatMod2_spaceOf_le (n : ℕ) :
    tmNatMod2.spaceOf n ≤ (natEnc n).length + 2 := by
  change 0 + 0 + 1 + (natEnc n).length + (boolBitEnc (decide (n % 2 = 1))).length ≤ _
  simp [boolBitEnc]; omega

/-! ### Amortized Linear-Time Binary Counter for `tmNatBitLen` -/

private inductive CntK | kIn | kCnt | kTmp | kOut deriving DecidableEq
private instance : Fintype CntK where
  elems := {.kIn, .kCnt, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def cntΓ : CntK → Type := fun _ => Bool

/-- Register for binary counter: `(optBit, outerFlag, carryFlag)`. -/
private abbrev Cntσ := Option Bool × Bool × Bool

private def cntSl : Slot Cntσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma cnt_storeWorkSpace (st : Store cntΓ Cntσ) :
    storeWorkSpace CntK.kIn CntK.kOut st = (st.stk CntK.kCnt).length + (st.stk CntK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : CntK => k ≠ CntK.kIn ∧ k ≠ CntK.kOut)) = {.kCnt, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]

private def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

private def incFlips : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: bs => incFlips bs + 1

private def countTrues : List Bool → ℕ
  | [] => 0
  | false :: bs => countTrues bs
  | true :: bs => countTrues bs + 1

private lemma incFlips_add_countTrues (l : List Bool) :
    incFlips l + countTrues (incBits l) = countTrues l + 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [incFlips, incBits, countTrues]
    | true => simp [incFlips, incBits, countTrues]; omega

private lemma incBits_natEnc (c : ℕ) : incBits (natEnc c) = natEnc (c + 1) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc : c = 0
    · subst hc; rfl
    · rw [natEnc_cons_div_mod hc]
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
      · have heq : c + 1 = 2 * (c / 2) + 1 := by omega
        rw [h0, heq, natEnc_two_mul_add_one]; rfl
      · simp only [h1, decide_true, incBits]
        rw [ih (c / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hc) (by decide))]
        have heq : c + 1 = 2 * (c / 2 + 1) := by omega
        rw [heq, natEnc_two_mul (by omega)]

private lemma incBits_length_le (l : List Bool) : (incBits l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [incBits]
  | cons b bs ih =>
    cases b with
    | false => simp [incBits]
    | true => simp only [incBits, List.length_cons]; omega

/-- Single carry-propagation step: pop `kCnt`; if `some true`, push `false` to `kTmp` and keep
`carryFlag = true`; otherwise push `true` to `kCnt` and set `carryFlag = false`. -/
private def cntCarryStep : Action cntΓ Cntσ :=
  .pop .kCnt (fun v o => (o, v.2))
    (.branch (fun v => v.1 == some true)
      (.push .kTmp (fun _ => false) (.load (fun v => (none, v.2.1, true)) .done))
      (.push .kCnt (fun _ => true) (.load (fun v => (none, v.2.1, false)) .done)))

private lemma cntCarryLoop_spec (body : Unit → Prog Unit cntΓ Cntσ) (B : ℕ) :
    ∀ (l acc : List Bool),
      l.length + 1 ≤ B →
      RunsWithin CntK.kIn CntK.kOut body
        (.loop (fun v => v.2.2) (.act cntCarryStep))
        ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => l | .kTmp => [] | .kOut => []⟩
        (2 * incFlips l + 3) 0 B
        ⟨(none, true, false), fun k => match k with
          | .kIn => acc
          | .kCnt => (incBits l).drop (incFlips l)
          | .kTmp => List.replicate (incFlips l) false
          | .kOut => []⟩ := by
  -- Generalize `tmp : List Bool`!
  suffices hgen : ∀ (l acc tmp : List Bool),
      l.length + tmp.length + 1 ≤ B →
      RunsWithin CntK.kIn CntK.kOut body
        (.loop (fun v => v.2.2) (.act cntCarryStep))
        ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => l | .kTmp => tmp | .kOut => []⟩
        (2 * incFlips l + 3) 0 B
        ⟨(none, true, false), fun k => match k with
          | .kIn => acc
          | .kCnt => (incBits l).drop (incFlips l)
          | .kTmp => List.replicate (incFlips l) false ++ tmp
          | .kOut => []⟩ by
    intro l acc hB
    simpa using hgen l acc [] (by simp; omega)
  intro l
  induction l with
  | nil =>
    intro acc tmp hB
    let stIn : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => [] | .kTmp => tmp | .kOut => []⟩
    let stOut : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with | .kIn => acc | .kCnt => [true] | .kTmp => tmp | .kOut => []⟩
    have hrun : cntCarryStep.run stIn = stOut := by
      dsimp only [cntCarryStep, Action.run, stIn]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin CntK.kIn CntK.kOut body (.act cntCarryStep) stIn 1 0 B stOut := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn
        (by rw [cnt_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, cnt_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    have r2 : RunsWithin CntK.kIn CntK.kOut body (.loop (fun v => v.2.2) (.act cntCarryStep)) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cnt_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    simpa [incFlips, incBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | cons b bs ih =>
    intro acc tmp hB
    cases b with
    | false =>
      let stIn : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => false :: bs | .kTmp => tmp | .kOut => []⟩
      let stOut : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with | .kIn => acc | .kCnt => true :: bs | .kTmp => tmp | .kOut => []⟩
      have hrun : cntCarryStep.run stIn = stOut := by
        dsimp only [cntCarryStep, Action.run, stIn]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin CntK.kIn CntK.kOut body (.act cntCarryStep) stIn 1 0 B stOut := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn
          (by rw [cnt_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
          (by rw [hrun, cnt_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
      have r2 : RunsWithin CntK.kIn CntK.kOut body (.loop (fun v => v.2.2) (.act cntCarryStep)) stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cnt_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
      simpa [incFlips, incBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | true =>
      let stIn : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => true :: bs | .kTmp => tmp | .kOut => []⟩
      let stNext : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => acc | .kCnt => bs | .kTmp => false :: tmp | .kOut => []⟩
      have hrun : cntCarryStep.run stIn = stNext := by
        dsimp only [cntCarryStep, Action.run, stIn]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin CntK.kIn CntK.kOut body (.act cntCarryStep) stIn 1 0 B stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn
          (by rw [cnt_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
          (by rw [hrun, cnt_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
      have rRest := ih acc (false :: tmp) (by simp at hB ⊢; omega)
      have hrep : List.replicate (incFlips bs) false ++ (false :: tmp) =
          List.replicate (incFlips bs + 1) false ++ tmp := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hdrop : (incBits (true :: bs)).drop (incFlips (true :: bs)) = (incBits bs).drop (incFlips bs) := rfl
      rw [hrep, ← hdrop] at rRest
      simpa [incFlips, stIn] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma replicate_false_append_drop_incBits (l : List Bool) :
    List.replicate (incFlips l) false ++ (incBits l).drop (incFlips l) = incBits l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [incFlips, incBits, List.drop_succ_cons]
      rw [List.replicate_succ, List.cons_append, ih]

/-- Amortized **linear-time** bit-length `n ↦ (natEnc n).length` (`= Nat.size n`) using a binary
counter on `(kCnt, kTmp)` in $O(|n| + 1)$ time and $O(|n| + 1)$ space! -/
noncomputable def tmNatBitLen : TM2Spec natEnc natEnc (fun n => (natEnc n).length) := by
  let popInAct : Action cntΓ Cntσ :=
    .pop .kIn (fun _ o => (none, o.isSome, o.isSome)) .done
  let outerBody : Prog Unit cntΓ Cntσ :=
    .seq (.loop (fun v => v.2.2) (.act cntCarryStep))
    (.seq (transferMapStackProg CntK.kTmp CntK.kCnt _root_.id cntSl)
          (.act popInAct))
  let prog : Prog Unit cntΓ Cntσ :=
    .seq (.act popInAct)
    (.seq (.loop (fun v => v.2.1) outerBody)
    (.seq (transferMapStackProg CntK.kCnt CntK.kTmp _root_.id cntSl)
          (transferMapStackProg CntK.kTmp CntK.kOut _root_.id cntSl)))
  refine TM2Spec.of_stackProg (K := CntK) (Γ := cntΓ) (σ := Cntσ) (P := Unit)
    natEnc natEnc (fun n => (natEnc n).length) .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨⟨⟨by decide, ⟨trivial, trivial⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun n => 16 * (natEnc n).length + 7)
    0
    (fun n => (natEnc n).length + 1)
    (fun n => ?_)
  set l := natEnc n
  set B := l.length + 1
  -- Potential-tracked loop induction: starting with `rem` on `kIn`, `outerFlag = carryFlag = true`,
  -- and `natEnc c` on `kCnt` (representing `c` bits already counted, with `1 + rem.length + c = l.length`),
  -- runs to `natEnc (c + 1 + rem.length)` on `kCnt` in `11 * (rem.length + 1) + 4 * countTrues (natEnc c) - 4 * countTrues (natEnc (c + 1 + rem.length)) + 1` steps!
  have houter : ∀ (rem : List Bool) (c : ℕ),
      c + rem.length + 1 = l.length →
      RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.loop (fun v => v.2.1) outerBody)
        ⟨(none, true, true), fun k => match k with | .kIn => rem | .kCnt => natEnc c | _ => []⟩
        (11 * (rem.length + 1) + 4 * countTrues (natEnc c) + 1) 0 B
        ⟨(none, false, false), fun k => match k with | .kCnt => natEnc l.length | _ => []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro c hc
      have hlen_c : (natEnc c).length + 1 ≤ B := by
        have := natEnc_length_le_self c; omega
      let st0 : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => [] | .kCnt => natEnc c | _ => []⟩
      let st1 : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with
        | .kIn => [] | .kCnt => (incBits (natEnc c)).drop (incFlips (natEnc c))
        | .kTmp => List.replicate (incFlips (natEnc c)) false | .kOut => []⟩
      let st2 : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with
        | .kIn => [] | .kCnt => natEnc (c + 1) | _ => []⟩
      let st3 : Store cntΓ Cntσ := ⟨(none, false, false), fun k => match k with
        | .kCnt => natEnc l.length | _ => []⟩
      have rCarry : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2) (.act cntCarryStep)) st0 (2 * incFlips (natEnc c) + 3) 0 B st1 := by
        have h := cntCarryLoop_spec (fun _ => prog) B (natEnc c) [] (by simp; omega)
        have hst0_eq : (⟨(none, true, true), fun k => match k with | .kIn => [] | .kCnt => natEnc c | .kTmp => [] | .kOut => []⟩ : Store cntΓ Cntσ) = st0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hst0_eq] at h; exact h
      have rTr : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
          (transferMapStackProg CntK.kTmp CntK.kCnt _root_.id cntSl) st1 (2 * incFlips (natEnc c) + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
          CntK.kTmp CntK.kCnt (by decide) _root_.id cntSl st1
        have hcond : (CntK.kTmp ≠ CntK.kIn ∧ CntK.kTmp ≠ CntK.kOut) ∨ CntK.kCnt = CntK.kIn ∨ CntK.kCnt = CntK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen1 : (st1.stk CntK.kTmp).length = incFlips (natEnc c) := by simp [st1]
        simp only [hcond, ↓reduceIte, add_zero, hlen1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rCarry.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | kCnt =>
          simp only [st1, Function.update, List.map_id, List.reverse_replicate, ↓reduceDIte]
          rw [replicate_false_append_drop_incBits, incBits_natEnc]
        | _ => simp [st1, Function.update]
      have rPop : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.act popInAct) st2 1 0 B st3 := by
        have hrun : popInAct.run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, Function.update, show c + 1 = l.length by simp at hc; omega]
        rw [← hrun]; exact RunsWithin.act_le _ st2 rTr.end_le_space (by
          rw [hrun, cnt_storeWorkSpace]; simp [st3]
          have := natEnc_length_le_self l.length; omega)
      have rExit : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.loop (fun v => v.2.1) outerBody) st3 1 0 B st3 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl rPop.end_le_space
      have hflips := incFlips_add_countTrues (natEnc c)
      refine (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rCarry.seq (rTr.seq rPop)) rExit).mono ?_ ?_ ?_
      · simp only [List.length_nil]; omega
      · simp
      · simp
    | cons b bs ih =>
      intro c hc
      have hlen_c : (natEnc c).length + 1 ≤ B := by
        have := natEnc_length_le_self c; omega
      let st0 : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => b :: bs | .kCnt => natEnc c | _ => []⟩
      let st1 : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with
        | .kIn => b :: bs | .kCnt => (incBits (natEnc c)).drop (incFlips (natEnc c))
        | .kTmp => List.replicate (incFlips (natEnc c)) false | .kOut => []⟩
      let st2 : Store cntΓ Cntσ := ⟨(none, true, false), fun k => match k with
        | .kIn => b :: bs | .kCnt => natEnc (c + 1) | _ => []⟩
      let st3 : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with
        | .kIn => bs | .kCnt => natEnc (c + 1) | _ => []⟩
      have rCarry : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2) (.act cntCarryStep)) st0 (2 * incFlips (natEnc c) + 3) 0 B st1 := by
        have h := cntCarryLoop_spec (fun _ => prog) B (natEnc c) (b :: bs) hlen_c
        have hst0_eq : (⟨(none, true, true), fun k => match k with | .kIn => b :: bs | .kCnt => natEnc c | .kTmp => [] | .kOut => []⟩ : Store cntΓ Cntσ) = st0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hst0_eq] at h; exact h
      have rTr : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
          (transferMapStackProg CntK.kTmp CntK.kCnt _root_.id cntSl) st1 (2 * incFlips (natEnc c) + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
          CntK.kTmp CntK.kCnt (by decide) _root_.id cntSl st1
        have hcond : (CntK.kTmp ≠ CntK.kIn ∧ CntK.kTmp ≠ CntK.kOut) ∨ CntK.kCnt = CntK.kIn ∨ CntK.kCnt = CntK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen1 : (st1.stk CntK.kTmp).length = incFlips (natEnc c) := by simp [st1]
        simp only [hcond, ↓reduceIte, add_zero, hlen1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rCarry.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | kCnt =>
          simp only [st1, Function.update, List.map_id, List.reverse_replicate, ↓reduceDIte]
          rw [replicate_false_append_drop_incBits, incBits_natEnc]
        | _ => simp [st1, Function.update]
      have rPop : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.act popInAct) st2 1 0 B st3 := by
        have hrun : popInAct.run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ st2 rTr.end_le_space (by
          rw [hrun, cnt_storeWorkSpace]; simp [st3]
          have := natEnc_length_le_self (c + 1); simp at hc; omega)
      have rRest := ih (c + 1) (by simp at hc ⊢; omega)
      have hflips := incFlips_add_countTrues (natEnc c)
      rw [incBits_natEnc] at hflips
      refine (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rCarry.seq (rTr.seq rPop)) rRest).mono ?_ ?_ ?_
      · simp only [List.length_cons]; omega
      · simp
      · simp
  -- Assemble prologue + outer loop + epilogue
  let s0 : Store cntΓ Cntσ := ⟨(none, false, false), fun k => match k with | .kIn => l | _ => []⟩
  have hs0 : initStore CntK.kIn (none, false, false) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  cases hl : l with
  | nil =>
    have hlen0 : l.length = 0 := by rw [hl]; rfl
    have rPop0 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.act popInAct) s0 1 0 B s0 := by
      have hrun : popInAct.run s0 = s0 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [s0, hl], ?_⟩
        funext k; cases k <;> simp [s0, hl, Function.update]
      exact runsWithin_congr_end
        (RunsWithin.act_le popInAct s0 (by rw [cnt_storeWorkSpace]; simp [s0])
          (by rw [hrun, cnt_storeWorkSpace]; simp [s0]))
        hrun
    have rLoop0 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.loop (fun v => v.2.1) outerBody) s0 1 0 B s0 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cnt_storeWorkSpace]; simp [s0])
    have rT1 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
        (transferMapStackProg CntK.kCnt CntK.kTmp _root_.id cntSl) s0 2 0 B s0 := by
      have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
        CntK.kCnt CntK.kTmp (by decide) _root_.id cntSl s0
      have hcond : (CntK.kCnt ≠ CntK.kIn ∧ CntK.kCnt ≠ CntK.kOut) ∨ CntK.kTmp = CntK.kIn ∨ CntK.kTmp = CntK.kOut :=
        .inl ⟨by decide, by decide⟩
      simp only [hcond, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [s0]) le_rfl (by rw [cnt_storeWorkSpace]; simp [s0])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s0, hl, Function.update]
    have rT2 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
        (transferMapStackProg CntK.kTmp CntK.kOut _root_.id cntSl) s0 2 0 B
        (haltStore CntK.kOut (none, false, false) ((natEnc ([] : List Bool).length).map (Equiv.refl Bool))) := by
      have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
        CntK.kTmp CntK.kOut (by decide) _root_.id cntSl s0
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [s0]) le_rfl (by rw [cnt_storeWorkSpace]; simp [s0])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s0, hl, natEnc_zero, Function.update]
    exact (rPop0.seq (rLoop0.seq (rT1.seq rT2))).mono (by simp) (by simp) (by simp [B, hl])
  | cons b bs =>
    have hlen_l : l.length = bs.length + 1 := by rw [hl]; rfl
    let s1 : Store cntΓ Cntσ := ⟨(none, true, true), fun k => match k with | .kIn => bs | .kCnt => natEnc 0 | _ => []⟩
    let s2 : Store cntΓ Cntσ := ⟨(none, false, false), fun k => match k with | .kCnt => natEnc l.length | _ => []⟩
    let s3 : Store cntΓ Cntσ := ⟨(none, false, false), fun k => match k with | .kTmp => (natEnc l.length).reverse | _ => []⟩
    let s4 : Store cntΓ Cntσ := ⟨(none, false, false), fun k => match k with | .kOut => natEnc l.length | _ => []⟩
    have rPop0 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog) (.act popInAct) s0 1 0 B s1 := by
      have hrun : popInAct.run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [s0, hl], ?_⟩
        funext k; cases k <;> simp [s0, hl, natEnc_zero, Function.update]
      rw [← hrun]; exact RunsWithin.act_le _ s0 (by rw [cnt_storeWorkSpace]; simp [s0]) (by rw [hrun, cnt_storeWorkSpace]; simp [s1, natEnc_zero])
    have rLoop := houter bs 0 (by omega)
    have hlen_enc : (natEnc l.length).length ≤ l.length := natEnc_length_le_self l.length
    have rT1 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
        (transferMapStackProg CntK.kCnt CntK.kTmp _root_.id cntSl) s2 (2 * l.length + 2) 0 B s3 := by
      have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
        CntK.kCnt CntK.kTmp (by decide) _root_.id cntSl s2
      have hcond : (CntK.kCnt ≠ CntK.kIn ∧ CntK.kCnt ≠ CntK.kOut) ∨ CntK.kTmp = CntK.kIn ∨ CntK.kTmp = CntK.kOut :=
        .inl ⟨by decide, by decide⟩
      simp only [hcond, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [s2]; omega) le_rfl (by rw [cnt_storeWorkSpace]; simp [s2, B]; omega))
        ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, Function.update]
    have rT2 : RunsWithin CntK.kIn CntK.kOut (fun _ => prog)
        (transferMapStackProg CntK.kTmp CntK.kOut _root_.id cntSl) s3 (2 * l.length + 2) 0 B s4 := by
      have hr := transferMapStackProg_spec (k₀ := CntK.kIn) (k₁ := CntK.kOut) (body := fun _ => prog)
        CntK.kTmp CntK.kOut (by decide) _root_.id cntSl s3
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [s3]; omega) le_rfl (by rw [cnt_storeWorkSpace]; simp [s3, B]; omega))
        ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s3, Function.update]
    have hs4 : s4 = haltStore CntK.kOut (none, false, false) ((natEnc (b :: bs).length).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [← hl]
    rw [← hs4]
    have hct0 : countTrues (natEnc 0) = 0 := rfl
    rw [hct0] at rLoop
    exact (rPop0.seq (rLoop.seq (rT1.seq rT2))).mono (by simp only [List.length_cons]; omega) (by simp) (by simp [B, hl])

lemma tmNatBitLen_timeOf_le (n : ℕ) :
    tmNatBitLen.timeOf n ≤ 16 * (natEnc n).length + 9 := le_rfl

lemma tmNatBitLen_spaceOf_le (n : ℕ) :
    tmNatBitLen.spaceOf n ≤ 3 * (natEnc n).length + 2 := by
  change (natEnc n).length + 1 + 0 + 1 + (natEnc n).length + (natEnc (natEnc n).length).length ≤ _
  have := natEnc_length_le_self (natEnc n).length; omega

/-! ## Section 4: Fast-Mul & Composite `TM2Spec` Arithmetic Primitives -/

/-! ### Tuple Encoding Shorthands & Modular Cost-Bound Lemmas -/

/-- Pair of naturals encoded via `pairBitEnc natEnc natEnc`. -/
abbrev nat2Enc : ℕ × ℕ → List Bool := pairBitEnc natEnc natEnc

/-- Right-associated triple `(a, (b, c))` encoded via `pairBitEnc`. -/
abbrev nat3Enc : ℕ × (ℕ × ℕ) → List Bool := pairBitEnc natEnc nat2Enc

/-- Balanced 4-tuple `((a, b), (c, d))` encoded via `pairBitEnc` (depth 2). -/
abbrev nat4Enc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

private lemma nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length = 2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma nat4Enc_length (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

private lemma comp_time_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma comp_space_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma pair_time_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma pair_space_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma cond_time_bound {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {tTest tBranch : ℕ} (hTest : M_test.timeOf a ≤ tTest)
    (hBranch : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ tBranch) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤
      2 * tTest + 2 * tBranch + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma cond_space_bound {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {sTest sBranch : ℕ} (hTest : M_test.spaceOf a ≤ sTest)
    (hBranch : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sBranch) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤
      sTest + sBranch + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

/-- Test `n = 0` in linear time and space. -/
private noncomputable def tmNatIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma tmNatIsZero_timeOf_le (n : ℕ) :
    tmNatIsZero.timeOf n ≤ 80 * ((natEnc n).length + 1) + 120 := by
  dsimp only [tmNatIsZero]
  have hpair := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl
  have hcomp := comp_time_bound _ tmNatEq n hpair (tmNatEq_timeOf_le (n, 0))
  simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_zero,
    boolBitEnc, List.length_singleton] at hcomp
  omega

private lemma tmNatIsZero_spaceOf_le (n : ℕ) :
    tmNatIsZero.spaceOf n ≤ 24 * ((natEnc n).length + 1) + 24 := by
  dsimp only [tmNatIsZero]
  have hpair := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl
  have hcomp := comp_space_bound _ tmNatEq n hpair (tmNatEq_spaceOf_le (n, 0))
  simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_zero,
    boolBitEnc, List.length_singleton] at hcomp
  omega

/-- Test `n ≤ 1` in linear time and space. -/
private noncomputable def tmNatLeOne : TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe

private lemma tmNatLeOne_timeOf_le (n : ℕ) :
    tmNatLeOne.timeOf n ≤ 80 * ((natEnc n).length + 1) + 140 := by
  dsimp only [tmNatLeOne]
  have hpair := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl
  have hcomp := comp_time_bound _ tmNatLe n hpair (tmNatLe_timeOf_le (n, 1))
  simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one,
    boolBitEnc, List.length_singleton] at hcomp
  omega

private lemma tmNatLeOne_spaceOf_le (n : ℕ) :
    tmNatLeOne.spaceOf n ≤ 24 * ((natEnc n).length + 1) + 30 := by
  dsimp only [tmNatLeOne]
  have hpair := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl
  have hcomp := comp_space_bound _ tmNatLe n hpair (tmNatLe_spaceOf_le (n, 1))
  simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_one,
    boolBitEnc, List.length_singleton] at hcomp
  omega

-- Projections out of `nat3Enc` and `nat4Enc` with pre-computed linear bounds.
private noncomputable def tmProj3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
private noncomputable def tmProj3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma tmProj3_1_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_1.timeOf p ≤ 8 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 16 := by
  simp only [tmProj3_1, tm2Spec_fst_timeOf, nat2Enc_length]; omega
private lemma tmProj3_1_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_1.spaceOf p ≤ 6 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 8 := by
  simp only [tmProj3_1, tm2Spec_fst_spaceOf, nat2Enc_length]; omega

private lemma tmProj3_2_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_2.timeOf p ≤ 48 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 70 := by
  dsimp only [tmProj3_2]
  have h := comp_time_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length] at h; omega
private lemma tmProj3_2_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_2.spaceOf p ≤ 24 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 24 := by
  dsimp only [tmProj3_2]
  have h := comp_space_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length] at h; omega

private lemma tmProj3_3_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_3.timeOf p ≤ 48 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 70 := by
  dsimp only [tmProj3_3]
  have h := comp_time_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length] at h; omega
private lemma tmProj3_3_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_3.spaceOf p ≤ 24 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 24 := by
  dsimp only [tmProj3_3]
  have h := comp_space_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length] at h; omega

private noncomputable def tmProj4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def tmProj4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma tmProj4_1_timeOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_1.timeOf p ≤ 64 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 100 := by
  dsimp only [tmProj4_1]
  have h := comp_time_bound (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_fst_timeOf, nat4Enc_length, nat2Enc_length] at h; omega
private lemma tmProj4_1_spaceOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_1.spaceOf p ≤ 24 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 40 := by
  dsimp only [tmProj4_1]
  have h := comp_space_bound (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_fst_spaceOf, nat4Enc_length, nat2Enc_length] at h; omega

private lemma tmProj4_2_timeOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_2.timeOf p ≤ 48 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 100 := by
  dsimp only [tmProj4_2]
  have h := comp_time_bound (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, nat4Enc_length, nat2Enc_length] at h; omega
private lemma tmProj4_2_spaceOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_2.spaceOf p ≤ 24 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 40 := by
  dsimp only [tmProj4_2]
  have h := comp_space_bound (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, nat4Enc_length, nat2Enc_length] at h; omega

private lemma tmProj4_3_timeOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_3.timeOf p ≤ 48 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 100 := by
  dsimp only [tmProj4_3]
  have h := comp_time_bound (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat4Enc_length, nat2Enc_length] at h; omega
private lemma tmProj4_3_spaceOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_3.spaceOf p ≤ 24 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 40 := by
  dsimp only [tmProj4_3]
  have h := comp_space_bound (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, nat4Enc_length, nat2Enc_length] at h; omega

private lemma tmProj4_4_timeOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_4.timeOf p ≤ 48 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 100 := by
  dsimp only [tmProj4_4]
  have h := comp_time_bound (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, nat4Enc_length, nat2Enc_length] at h; omega
private lemma tmProj4_4_spaceOf_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmProj4_4.spaceOf p ≤ 24 * ((natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 40 := by
  dsimp only [tmProj4_4]
  have h := comp_space_bound (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, nat4Enc_length, nat2Enc_length] at h; omega

/-! ### 4.1 `tmNatMul` (Fast Multiplication Wrapper) -/

/-- Monotone envelope of a black-box multiplier's time function on inputs of total bit-length `≤ k`. -/
def mulTimeBound (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup M.time

lemma le_mulTimeBound (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {n k : ℕ} (h : n ≤ k) : M.time n ≤ mulTimeBound M k :=
  Finset.le_sup (f := M.time) (Finset.mem_range.mpr (by omega))

lemma mulTimeBound_mono (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mulTimeBound M k₁ ≤ mulTimeBound M k₂ :=
  Finset.sup_mono (Finset.range_mono (by omega))

/-- Fast binary multiplication `(a, b) ↦ a * b` over `pairBitEnc natEnc natEnc`, wrapping any
black-box `TM2ComputableInTime pairEnc natEnc (fun p => p.1 * p.2)` via `TM2Spec.fastMulBit`. -/
noncomputable def tmNatMul
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc natEnc natEnc) natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  TM2Spec.fastMulBit M

lemma tmNatMul_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℕ × ℕ) :
    (tmNatMul M).timeOf p ≤
      2 * M.time ((natEnc p.1).length + (natEnc p.2).length) +
        32 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 50 := by
  have hcomp := tm2Spec_comp_timeOf TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTime M) p
  have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
    simp [pairEnc, encodingProd, natEnc]
  have hmul_len := natEnc_length_mul_le p.1 p.2
  have hp1 : TM2Spec.pairBitToProd.timeOf p = 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := rfl
  have hp2 : (TM2Spec.of_tm2ComputableInTime M).timeOf p = M.time ((natEnc p.1).length + (natEnc p.2).length) := by
    change M.time (pairEnc p).length = _; rw [hprod]
  change (TM2Spec.comp TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTime M)).timeOf p ≤ _
  rw [hcomp]
  simp only [id_eq]
  rw [hp1, hp2, hprod, pairBitEnc_length]
  dsimp only [natEnc] at hmul_len ⊢
  omega

lemma tmNatMul_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℕ × ℕ) :
    (tmNatMul M).spaceOf p ≤
      M.time ((natEnc p.1).length + (natEnc p.2).length) * maxPushCount M.tm +
        14 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12 := by
  have hcomp := tm2Spec_comp_spaceOf_le TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTime M) p
  have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
    simp [pairEnc, encodingProd, natEnc]
  have hmul_len := natEnc_length_mul_le p.1 p.2
  have hp1 : TM2Spec.pairBitToProd.spaceOf p = 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 3 := by
    change (natEnc p.1).length + (natEnc p.2).length + 0 + 1 +
      (pairBitEnc natEnc natEnc p).length + (pairEnc p).length = _
    rw [pairBitEnc_length, hprod]; omega
  have hp2 : (TM2Spec.of_tm2ComputableInTime M).spaceOf p =
      (natEnc p.1).length + (natEnc p.2).length +
        M.time ((natEnc p.1).length + (natEnc p.2).length) * maxPushCount M.tm := by
    change (pairEnc p).length + M.time (pairEnc p).length * maxPushCount M.tm = _
    rw [hprod]
  change (TM2Spec.comp TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTime M)).spaceOf p ≤ _
  simp only [id_eq] at hcomp
  rw [hp1, hp2, hprod, pairBitEnc_length] at hcomp
  dsimp only [natEnc] at hcomp hmul_len ⊢
  omega

/-! ### 4.2 `tmNatLog2` (`n ↦ Nat.log 2 n`) -/

/-- Linear-time base-2 floor logarithm `n ↦ Nat.log 2 n` (`= (natEnc n).length - 1`). -/
noncomputable def tmNatLog2 : TM2Spec natEnc natEnc (Nat.log 2) :=
  let M := TM2Spec.comp (TM2Spec.pair tmNatBitLen (TM2Spec.const natEnc natEnc 1)) tmNatSub
  M.weaken (fun n => (natLog2_eq_natEnc_length_sub_one n).symm)
    M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatLog2_timeOf_le (n : ℕ) :
    tmNatLog2.timeOf n ≤ 140 * ((natEnc n).length + 1) + 240 := by
  dsimp only [tmNatLog2]
  rw [tm2Spec_weaken_timeOf]
  have hpair := pair_time_bound tmNatBitLen (TM2Spec.const natEnc natEnc 1) n
    (tmNatBitLen_timeOf_le n) le_rfl
  have hcomp := comp_time_bound _ tmNatSub n hpair (tmNatSub_timeOf_le ((natEnc n).length, 1))
  have hlen1 := natEnc_length_le_self (natEnc n).length
  have hlen2 := natEnc_length_sub_le (natEnc n).length 1
  simp only [tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one] at hcomp
  omega

lemma tmNatLog2_spaceOf_le (n : ℕ) :
    tmNatLog2.spaceOf n ≤ 36 * ((natEnc n).length + 1) + 40 := by
  dsimp only [tmNatLog2]
  rw [tm2Spec_weaken_spaceOf]
  have hpair := pair_space_bound tmNatBitLen (TM2Spec.const natEnc natEnc 1) n
    (tmNatBitLen_spaceOf_le n) le_rfl
  have hcomp := comp_space_bound _ tmNatSub n hpair (tmNatSub_spaceOf_le ((natEnc n).length, 1))
  have hlen1 := natEnc_length_le_self (natEnc n).length
  have hlen2 := natEnc_length_sub_le (natEnc n).length 1
  simp only [tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_one] at hcomp
  omega

/-! ### 4.3 `tmNatDivMod`, `tmNatDiv`, `tmNatMod` (Binary Shift-and-Subtract Division) -/

-- Phase 1: align divisor `(a, (d, p)) ↦ (a, (d * 2^k, p * 2^k))` until `d = 0 ∨ a < d`.
private def divAlignStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ (ℕ × (ℕ × ℕ)) :=
  if decide (x.2.1 = 0) then .inr x
  else if decide (x.2.1 ≤ x.1) then .inl (x.1, (2 * x.2.1, 2 * x.2.2))
  else .inr x

private def divAlignFn (a d p : ℕ) : ℕ × (ℕ × ℕ) :=
  if h : d = 0 ∨ a < d then (a, (d, p))
  else divAlignFn a (2 * d) (2 * p)
termination_by (natEnc a).length + 1 - (natEnc d).length
decreasing_by
  have hd0 : d ≠ 0 := fun hz => h (.inl hz)
  have hle : d ≤ a := Nat.le_of_not_lt (fun hlt => h (.inr hlt))
  have hlen_le : (natEnc d).length ≤ (natEnc a).length := natEnc_length_mono hle
  rw [natEnc_two_mul hd0, List.length_cons]
  omega

private lemma divAlignFn_eq (a d p : ℕ) :
    divAlignFn a d p =
      if d = 0 then (a, (d, p))
      else if d ≤ a then divAlignFn a (2 * d) (2 * p)
      else (a, (d, p)) := by
  rw [divAlignFn]
  by_cases hd : d = 0
  · simp [hd]
  · by_cases hle : d ≤ a
    · simp [hd, hle]
    · have hlt : a < d := by omega
      simp [hd, hlt]

private lemma divAlignFn_spec :
    ∀ (a b d p : ℕ), b ≠ 0 → (∃ k, d = b * 2 ^ k ∧ p = 2 ^ k) →
      ∃ k, divAlignFn a d p = (a, (b * 2 ^ k, 2 ^ k)) ∧ a < b * 2 ^ k := by
  intro a b d p hb
  generalize hm : (natEnc a).length + 1 - (natEnc d).length = m
  induction m using Nat.strong_induction_on generalizing d p with
  | h m ih =>
    rintro ⟨k, rfl, rfl⟩
    have hd0 : b * 2 ^ k ≠ 0 := Nat.mul_ne_zero hb (by positivity)
    rw [divAlignFn_eq]
    by_cases hle : b * 2 ^ k ≤ a
    · simp only [hd0, ↓reduceIte, hle]
      have hlen_le : (natEnc (b * 2 ^ k)).length ≤ (natEnc a).length := natEnc_length_mono hle
      have h2d : 2 * (b * 2 ^ k) = b * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have h2p : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have hlt_m : (natEnc a).length + 1 - (natEnc (2 * (b * 2 ^ k))).length < m := by
        rw [natEnc_two_mul hd0, List.length_cons]; omega
      exact ih _ hlt_m (2 * (b * 2 ^ k)) (2 * 2 ^ k) rfl ⟨k + 1, h2d, h2p⟩
    · simp only [hd0, ↓reduceIte, hle]
      exact ⟨k, rfl, by omega⟩

private noncomputable def tmDivAlignStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc nat3Enc) divAlignStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp tmProj3_2 tmNatIsZero)
    (tmInr nat3Enc nat3Enc)
    (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_1) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair
            (TM2Spec.comp tmProj3_2 tmNatShiftL1)
            (TM2Spec.comp tmProj3_3 tmNatShiftL1)))
        (tmInl nat3Enc nat3Enc))
      (tmInr nat3Enc nat3Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDivAlignStep_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmDivAlignStep.timeOf x ≤
      12000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 24000 := by
  set L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hl2 := natEnc_length_two_mul_le x.2.1
  have hl3 := natEnc_length_two_mul_le x.2.2
  have h1 : (TM2Spec.comp tmProj3_2 tmNatIsZero).timeOf x ≤ 300 * L + 500 := by
    have hc := comp_time_bound tmProj3_2 tmNatIsZero x (tmProj3_2_timeOf_le x) (tmNatIsZero_timeOf_le x.2.1)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have h2 : (tmInr nat3Enc nat3Enc).timeOf x ≤ 30 * L + 40 := by
    have h := tmInr_timeOf_le nat3Enc nat3Enc x; simp only [nat3Enc_length] at h; omega
  have h3 : (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_1) tmNatLe).timeOf x ≤ 300 * L + 600 := by
    have hp := pair_time_bound tmProj3_2 tmProj3_1 x (tmProj3_2_timeOf_le x) (tmProj3_1_timeOf_le x)
    have hc := comp_time_bound _ tmNatLe x hp (tmNatLe_timeOf_le (x.2.1, x.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have h4 : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair
          (TM2Spec.comp tmProj3_2 tmNatShiftL1)
          (TM2Spec.comp tmProj3_3 tmNatShiftL1)))
      (tmInl nat3Enc nat3Enc)).timeOf x ≤ 2200 * L + 4400 := by
    have hs2 := comp_time_bound tmProj3_2 tmNatShiftL1 x (tmProj3_2_timeOf_le x) (tmNatShiftL1_timeOf_le x.2.1)
    have hs3 := comp_time_bound tmProj3_3 tmNatShiftL1 x (tmProj3_3_timeOf_le x) (tmNatShiftL1_timeOf_le x.2.2)
    have hp2 := pair_time_bound _ _ x hs2 hs3
    have hp1 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) hp2
    have hc := comp_time_bound _ (tmInl nat3Enc nat3Enc) x hp1 (tmInl_timeOf_le nat3Enc nat3Enc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hinner : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_1) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair
            (TM2Spec.comp tmProj3_2 tmNatShiftL1)
            (TM2Spec.comp tmProj3_3 tmNatShiftL1)))
        (tmInl nat3Enc nat3Enc))
      (tmInr nat3Enc nat3Enc)).timeOf x ≤ 5200 * L + 10500 := by
    refine le_trans (cond_time_bound _ _ _ x h3 (tBranch := 2200 * L + 4400) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> omega
  dsimp only [tmDivAlignStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x h1 (tBranch := 5200 * L + 10500) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> omega

private lemma tmDivAlignStep_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmDivAlignStep.spaceOf x ≤
      400 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 600 := by
  set L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hl2 := natEnc_length_two_mul_le x.2.1
  have hl3 := natEnc_length_two_mul_le x.2.2
  have h1 : (TM2Spec.comp tmProj3_2 tmNatIsZero).spaceOf x ≤ 70 * L + 90 := by
    have hc := comp_space_bound tmProj3_2 tmNatIsZero x (tmProj3_2_spaceOf_le x) (tmNatIsZero_spaceOf_le x.2.1)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have h2 : (tmInr nat3Enc nat3Enc).spaceOf x ≤ 20 * L + 30 := by
    have h := tmInr_spaceOf_le nat3Enc nat3Enc x; simp only [nat3Enc_length] at h; omega
  have h3 : (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_1) tmNatLe).spaceOf x ≤ 80 * L + 130 := by
    have hp := pair_space_bound tmProj3_2 tmProj3_1 x (tmProj3_2_spaceOf_le x) (tmProj3_1_spaceOf_le x)
    have hc := comp_space_bound _ tmNatLe x hp (tmNatLe_spaceOf_le (x.2.1, x.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have h4 : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair
          (TM2Spec.comp tmProj3_2 tmNatShiftL1)
          (TM2Spec.comp tmProj3_3 tmNatShiftL1)))
      (tmInl nat3Enc nat3Enc)).spaceOf x ≤ 180 * L + 280 := by
    have hs2 := comp_space_bound tmProj3_2 tmNatShiftL1 x (tmProj3_2_spaceOf_le x) (tmNatShiftL1_spaceOf_le x.2.1)
    have hs3 := comp_space_bound tmProj3_3 tmNatShiftL1 x (tmProj3_3_spaceOf_le x) (tmNatShiftL1_spaceOf_le x.2.2)
    have hp2 := pair_space_bound _ _ x hs2 hs3
    have hp1 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) hp2
    have hc := comp_space_bound _ (tmInl nat3Enc nat3Enc) x hp1 (tmInl_spaceOf_le nat3Enc nat3Enc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hinner : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_1) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair
            (TM2Spec.comp tmProj3_2 tmNatShiftL1)
            (TM2Spec.comp tmProj3_3 tmNatShiftL1)))
        (tmInl nat3Enc nat3Enc))
      (tmInr nat3Enc nat3Enc)).spaceOf x ≤ 290 * L + 450 := by
    refine le_trans (cond_space_bound _ _ _ x h3 (sBranch := 180 * L + 280) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> omega
  dsimp only [tmDivAlignStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x h1 (sBranch := 290 * L + 450) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> omega

private lemma divAlignFn_lengths_tight (a d p : ℕ) :
    (divAlignFn a d p).1 = a ∧
    (natEnc (divAlignFn a d p).2.1).length ≤ max (natEnc d).length ((natEnc a).length + 1) ∧
    (natEnc (divAlignFn a d p).2.2).length ≤ (natEnc p).length + ((natEnc a).length + 1 - (natEnc d).length) := by
  generalize hm : (natEnc a).length + 1 - (natEnc d).length = m
  induction m using Nat.strong_induction_on generalizing d p with
  | h m ih =>
    rw [divAlignFn_eq]
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
    · by_cases hle : d ≤ a
      · simp only [hd, ↓reduceIte, hle]
        have hlen_le : (natEnc d).length ≤ (natEnc a).length := natEnc_length_mono hle
        have h2d : (natEnc (2 * d)).length = (natEnc d).length + 1 := by
          rw [natEnc_two_mul hd, List.length_cons]
        have h2p := natEnc_length_two_mul_le p
        have hlt_m : (natEnc a).length + 1 - (natEnc (2 * d)).length < m := by omega
        have hrec := ih _ hlt_m (2 * d) (2 * p) rfl
        refine ⟨hrec.1, ?_, ?_⟩
        · omega
        · omega
      · simp only [hd, ↓reduceIte, hle]; exact ⟨trivial, by omega, by omega⟩

private noncomputable def tmDivAlign :
    TM2Spec nat3Enc nat3Enc (fun x => divAlignFn x.1 x.2.1 x.2.2) :=
  let L : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => divAlignFn x.1 x.2.1 x.2.2) tmDivAlignStep
    (fun x => ((natEnc x.1).length + 2) * (75000 * L x + 50000))
    (fun x => 1200 * L x + 700)
    (fun x0 => by
      set L0 := L x0
      let I : ℕ × (ℕ × ℕ) → Prop := fun y =>
        y.1 = x0.1 ∧
        (natEnc y.2.1).length ≤ max (natEnc x0.2.1).length ((natEnc x0.1).length + 1) ∧
        (natEnc y.2.2).length + ((natEnc x0.1).length + 1 - (natEnc y.2.1).length) ≤
          (natEnc x0.2.2).length + ((natEnc x0.1).length + 1 - (natEnc x0.2.1).length)
      let Φ : ℕ × (ℕ × ℕ) → ℕ := fun y =>
        if y.2.1 = 0 then 0 else (natEnc y.1).length + 1 - (natEnc y.2.1).length
      have hΦ0 : Φ x0 + 1 ≤ (natEnc x0.1).length + 2 := by dsimp only [Φ]; split_ifs <;> omega
      refine loopTrace_of_measure_le I Φ (fun y => divAlignFn y.1 y.2.1 y.2.2)
        ((natEnc x0.1).length + 2) (75000 * L0 + 50000) (1200 * L0 + 700) (fun y hy => by
          rcases hy with ⟨hy1, hyd, hyp⟩
          have hyL : (natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ 3 * L0 := by
            rw [hy1]; dsimp only [L0, L]; omega
          have hstT := tmDivAlignStep_timeOf_le y
          have hstS := tmDivAlignStep_spaceOf_le y
          have hl2 := natEnc_length_two_mul_le y.2.1
          have hl3 := natEnc_length_two_mul_le y.2.2
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [divAlignStepFn]
            split_ifs <;> simp only [nat3Enc_length] <;> omega
          · dsimp only [divAlignStepFn]
            split_ifs <;> simp only [nat3Enc_length] <;> omega
          · dsimp only [divAlignStepFn]
            by_cases hd : y.2.1 = 0
            · simp only [hd, decide_true, ↓reduceIte]
              rw [divAlignFn_eq]; simp only [↓reduceIte]
              rcases y with ⟨ya, yd, yp⟩; simp at hd; subst hd; rfl
            · by_cases hle : y.2.1 ≤ y.1
              · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hle, decide_true]
                have hlen_le : (natEnc y.2.1).length ≤ (natEnc y.1).length := natEnc_length_mono hle
                have h2d : (natEnc (2 * y.2.1)).length = (natEnc y.2.1).length + 1 := by
                  rw [natEnc_two_mul hd, List.length_cons]
                dsimp only [I]
                refine ⟨⟨hy1, by rw [hy1] at hlen_le; omega, by rw [hy1] at hlen_le; omega⟩, ?_, ?_⟩
                · conv_rhs => rw [divAlignFn_eq]
                  simp [hd, hle]
                · dsimp only [Φ]
                  have h2d0 : 2 * y.2.1 ≠ 0 := by omega
                  simp only [hd, h2d0, ↓reduceIte, h2d]; omega
              · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hle]
                rw [divAlignFn_eq]; simp only [hd, hle, ↓reduceIte])
        x0 ⟨rfl, le_max_left _ _, le_rfl⟩ hΦ0)

-- Phase 2: shift-and-subtract `((r, q), (d, p)) ↦ (q_final, r_final)`.
private def divSubStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ (ℕ × ℕ) :=
  if decide (x.2.2 ≤ 1) then .inr (x.1.2, x.1.1)
  else if decide (x.2.1 / 2 ≤ x.1.1) then .inl ((x.1.1 - x.2.1 / 2, x.1.2 + x.2.2 / 2), (x.2.1 / 2, x.2.2 / 2))
  else .inl ((x.1.1, x.1.2), (x.2.1 / 2, x.2.2 / 2))

private def divSubFn (r q d p : ℕ) : ℕ × ℕ :=
  if _ : p ≤ 1 then (q, r)
  else if d / 2 ≤ r then divSubFn (r - d / 2) (q + p / 2) (d / 2) (p / 2)
  else divSubFn r q (d / 2) (p / 2)
termination_by p
decreasing_by
  all_goals omega

private lemma divSubFn_eq (r q d p : ℕ) :
    divSubFn r q d p =
      if p ≤ 1 then (q, r)
      else if d / 2 ≤ r then divSubFn (r - d / 2) (q + p / 2) (d / 2) (p / 2)
      else divSubFn r q (d / 2) (p / 2) := by
  rw [divSubFn]
  by_cases hp : p ≤ 1 <;> simp [hp]

private lemma divSubFn_spec (a b : ℕ) (hb : b ≠ 0) :
    ∀ (k r q : ℕ), r < b * 2 ^ k → q * b + r = a →
      divSubFn r q (b * 2 ^ k) (2 ^ k) = (a / b, a % b) := by
  intro k
  induction k with
  | zero =>
    intro r q hr hinv
    rw [divSubFn_eq]
    simp only [Nat.pow_zero, mul_one, le_refl, ↓reduceIte] at hr ⊢
    have hpos : 0 < b := Nat.pos_of_ne_zero hb
    have hdiv : a / b = q := by
      rw [← hinv, mul_comm q b, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero]
    have hmod : a % b = r := by
      rw [← hinv, Nat.mul_add_mod_of_lt hr]
    exact Prod.ext hdiv.symm hmod.symm
  | succ k ih =>
    intro r q hr hinv
    rw [divSubFn_eq]
    have hpow_ge2 : ¬ (2 ^ (k + 1) ≤ 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]; omega
    have hd' : (b * 2 ^ (k + 1)) / 2 = b * 2 ^ k := by
      rw [Nat.pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
    have hp' : (2 ^ (k + 1)) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)
    simp only [hpow_ge2, ↓reduceIte, hd', hp']
    by_cases hle : b * 2 ^ k ≤ r
    · simp only [hle, ↓reduceIte]
      have h2bk : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [Nat.pow_succ]; ring
      have hr' : r - b * 2 ^ k < b * 2 ^ k := by omega
      have hinv' : (q + 2 ^ k) * b + (r - b * 2 ^ k) = a := by
        have hmul : (q + 2 ^ k) * b = q * b + b * 2 ^ k := by ring
        omega
      exact ih (r - b * 2 ^ k) (q + 2 ^ k) hr' hinv'
    · simp only [hle, ↓reduceIte]
      exact ih r q (by omega) hinv

private lemma divSubFn_lengths (r q d p : ℕ) :
    (natEnc (divSubFn r q d p).1).length ≤ max (natEnc q).length (natEnc p).length + 1 ∧
    (natEnc (divSubFn r q d p).2).length ≤ (natEnc r).length := by
  suffices h : (divSubFn r q d p).1 ≤ q + p ∧ (divSubFn r q d p).2 ≤ r by
    exact ⟨le_trans (natEnc_length_mono h.1) (natEnc_length_add_le q p), natEnc_length_mono h.2⟩
  induction p using Nat.strong_induction_on generalizing r q d with
  | h p ih =>
    rw [divSubFn_eq]
    by_cases hp : p ≤ 1
    · simp only [hp, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]
      have hlt : p / 2 < p := by omega
      split_ifs
      · have hr := ih (p / 2) hlt (r - d / 2) (q + p / 2) (d / 2)
        omega
      · have hr := ih (p / 2) hlt r q (d / 2)
        omega

private noncomputable def tmDivSubStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc nat2Enc) divSubStepFn :=
  let mD' := TM2Spec.comp tmProj4_3 tmNatShiftR1
  let mP' := TM2Spec.comp tmProj4_4 tmNatShiftR1
  let mTest := TM2Spec.comp (TM2Spec.pair mD' tmProj4_1) tmNatLe
  let mTrue := TM2Spec.pair
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj4_1 mD') tmNatSub)
      (TM2Spec.comp (TM2Spec.pair tmProj4_2 mP') tmNatAdd))
    (TM2Spec.pair mD' mP')
  let mFalse := TM2Spec.pair
    (TM2Spec.pair tmProj4_1 tmProj4_2)
    (TM2Spec.pair mD' mP')
  let mRaw := TM2Spec.cond
    (TM2Spec.comp tmProj4_4 tmNatLeOne)
    (TM2Spec.comp (TM2Spec.pair tmProj4_2 tmProj4_1) (tmInr nat4Enc nat2Enc))
    (TM2Spec.comp (TM2Spec.cond mTest mTrue mFalse) (tmInl nat4Enc nat2Enc))
  mRaw.weaken (fun x => by
    dsimp only [divSubStepFn]
    by_cases hp : x.2.2 ≤ 1
    · simp [hp]
    · by_cases hle : x.2.1 / 2 ≤ x.1.1 <;> simp [hp, hle])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDivSubStep_timeOf_le (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmDivSubStep.timeOf x ≤
      120000 * ((natEnc x.1.1).length + (natEnc x.1.2).length +
        (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 240000 := by
  set L := (natEnc x.1.1).length + (natEnc x.1.2).length +
    (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hdl := natEnc_length_div_le x.2.1 2
  have hpl := natEnc_length_div_le x.2.2 2
  have hsub := natEnc_length_sub_le x.1.1 (x.2.1 / 2)
  have hadd := natEnc_length_add_le x.1.2 (x.2.2 / 2)
  have hD' : (TM2Spec.comp tmProj4_3 tmNatShiftR1).timeOf x ≤ 160 * L + 300 := by
    have hc := comp_time_bound tmProj4_3 tmNatShiftR1 x (tmProj4_3_timeOf_le x) (tmNatShiftR1_timeOf_le x.2.1)
    simp only [nat4Enc_length] at hc; omega
  have hP' : (TM2Spec.comp tmProj4_4 tmNatShiftR1).timeOf x ≤ 160 * L + 300 := by
    have hc := comp_time_bound tmProj4_4 tmNatShiftR1 x (tmProj4_4_timeOf_le x) (tmNatShiftR1_timeOf_le x.2.2)
    simp only [nat4Enc_length] at hc; omega
  have hLe1 : (TM2Spec.comp tmProj4_4 tmNatLeOne).timeOf x ≤ 300 * L + 600 := by
    have hc := comp_time_bound tmProj4_4 tmNatLeOne x (tmProj4_4_timeOf_le x) (tmNatLeOne_timeOf_le x.2.2)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hInr : (TM2Spec.comp (TM2Spec.pair tmProj4_2 tmProj4_1) (tmInr nat4Enc nat2Enc)).timeOf x ≤ 800 * L + 1400 := by
    have hp := pair_time_bound tmProj4_2 tmProj4_1 x (tmProj4_2_timeOf_le x) (tmProj4_1_timeOf_le x)
    have hc := comp_time_bound _ (tmInr nat4Enc nat2Enc) x hp (tmInr_timeOf_le nat4Enc nat2Enc _)
    simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hTest : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe).timeOf x ≤ 1200 * L + 2200 := by
    have hp := pair_time_bound _ tmProj4_1 x hD' (tmProj4_1_timeOf_le x)
    have hc := comp_time_bound _ tmNatLe x hp (tmNatLe_timeOf_le (x.2.1 / 2, x.1.1))
    simp only [nat4Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hDP : (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)).timeOf x ≤ 700 * L + 1300 := by
    have hp := pair_time_bound _ _ x hD' hP'
    simp only [nat4Enc_length] at hp; omega
  have hTrue : (TM2Spec.pair
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
        (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))).timeOf x ≤ 12000 * L + 24000 := by
    have hpSub := pair_time_bound tmProj4_1 _ x (tmProj4_1_timeOf_le x) hD'
    have hcSub := comp_time_bound _ tmNatSub x hpSub (tmNatSub_timeOf_le (x.1.1, x.2.1 / 2))
    have hpAdd := pair_time_bound tmProj4_2 _ x (tmProj4_2_timeOf_le x) hP'
    have hcAdd := comp_time_bound _ tmNatAdd x hpAdd (tmNatAdd_timeOf_le (x.1.2, x.2.2 / 2))
    have hp1 := pair_time_bound _ _ x hcSub hcAdd
    have hpAll := pair_time_bound _ _ x hp1 hDP
    simp only [nat4Enc_length, nat2Enc_length] at hpAll; omega
  have hFalse : (TM2Spec.pair
      (TM2Spec.pair tmProj4_1 tmProj4_2)
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))).timeOf x ≤ 2400 * L + 4800 := by
    have hp1 := pair_time_bound tmProj4_1 tmProj4_2 x (tmProj4_1_timeOf_le x) (tmProj4_2_timeOf_le x)
    have hpAll := pair_time_bound _ _ x hp1 hDP
    simp only [nat4Enc_length, nat2Enc_length] at hpAll; omega
  have hCondIn : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe)
      (TM2Spec.pair
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
          (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
        (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))
      (TM2Spec.pair
        (TM2Spec.pair tmProj4_1 tmProj4_2)
        (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))).timeOf x ≤ 28000 * L + 55000 := by
    refine le_trans (cond_time_bound _ _ _ x hTest (tBranch := 12000 * L + 24000) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat4Enc_length] <;> omega
  have hInl : (TM2Spec.comp
      (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe)
        (TM2Spec.pair
          (TM2Spec.pair
            (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
            (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
          (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))
        (TM2Spec.pair
          (TM2Spec.pair tmProj4_1 tmProj4_2)
          (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))))
      (tmInl nat4Enc nat2Enc)).timeOf x ≤ 58000 * L + 115000 := by
    refine le_trans (comp_time_bound _ (tmInl nat4Enc nat2Enc) x hCondIn (tmInl_timeOf_le nat4Enc nat2Enc _)) ?_
    split_ifs <;> simp only [nat4Enc_length, sumBitEnc, List.length_cons] <;> omega
  dsimp only [tmDivSubStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x hLe1 (tBranch := 58000 * L + 115000) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] <;> omega

private lemma tmDivSubStep_spaceOf_le (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmDivSubStep.spaceOf x ≤
      1500 * ((natEnc x.1.1).length + (natEnc x.1.2).length +
        (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 2500 := by
  set L := (natEnc x.1.1).length + (natEnc x.1.2).length +
    (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hdl := natEnc_length_div_le x.2.1 2
  have hpl := natEnc_length_div_le x.2.2 2
  have hsub := natEnc_length_sub_le x.1.1 (x.2.1 / 2)
  have hadd := natEnc_length_add_le x.1.2 (x.2.2 / 2)
  have hD' : (TM2Spec.comp tmProj4_3 tmNatShiftR1).spaceOf x ≤ 50 * L + 80 := by
    have hc := comp_space_bound tmProj4_3 tmNatShiftR1 x (tmProj4_3_spaceOf_le x) (tmNatShiftR1_spaceOf_le x.2.1)
    simp only [nat4Enc_length] at hc; omega
  have hP' : (TM2Spec.comp tmProj4_4 tmNatShiftR1).spaceOf x ≤ 50 * L + 80 := by
    have hc := comp_space_bound tmProj4_4 tmNatShiftR1 x (tmProj4_4_spaceOf_le x) (tmNatShiftR1_spaceOf_le x.2.2)
    simp only [nat4Enc_length] at hc; omega
  have hLe1 : (TM2Spec.comp tmProj4_4 tmNatLeOne).spaceOf x ≤ 80 * L + 120 := by
    have hc := comp_space_bound tmProj4_4 tmNatLeOne x (tmProj4_4_spaceOf_le x) (tmNatLeOne_spaceOf_le x.2.2)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hInr : (TM2Spec.comp (TM2Spec.pair tmProj4_2 tmProj4_1) (tmInr nat4Enc nat2Enc)).spaceOf x ≤ 140 * L + 220 := by
    have hp := pair_space_bound tmProj4_2 tmProj4_1 x (tmProj4_2_spaceOf_le x) (tmProj4_1_spaceOf_le x)
    have hc := comp_space_bound _ (tmInr nat4Enc nat2Enc) x hp (tmInr_spaceOf_le nat4Enc nat2Enc _)
    simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hTest : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe).spaceOf x ≤ 140 * L + 240 := by
    have hp := pair_space_bound _ tmProj4_1 x hD' (tmProj4_1_spaceOf_le x)
    have hc := comp_space_bound _ tmNatLe x hp (tmNatLe_spaceOf_le (x.2.1 / 2, x.1.1))
    simp only [nat4Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hDP : (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)).spaceOf x ≤ 140 * L + 220 := by
    have hp := pair_space_bound _ _ x hD' hP'
    simp only [nat4Enc_length] at hp; omega
  have hTrue : (TM2Spec.pair
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
        (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))).spaceOf x ≤ 520 * L + 840 := by
    have hpSub := pair_space_bound tmProj4_1 _ x (tmProj4_1_spaceOf_le x) hD'
    have hcSub := comp_space_bound _ tmNatSub x hpSub (tmNatSub_spaceOf_le (x.1.1, x.2.1 / 2))
    have hpAdd := pair_space_bound tmProj4_2 _ x (tmProj4_2_spaceOf_le x) hP'
    have hcAdd := comp_space_bound _ tmNatAdd x hpAdd (tmNatAdd_spaceOf_le (x.1.2, x.2.2 / 2))
    have hp1 := pair_space_bound _ _ x hcSub hcAdd
    have hpAll := pair_space_bound _ _ x hp1 hDP
    simp only [nat4Enc_length, nat2Enc_length] at hpAll; omega
  have hFalse : (TM2Spec.pair
      (TM2Spec.pair tmProj4_1 tmProj4_2)
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))).spaceOf x ≤ 280 * L + 440 := by
    have hp1 := pair_space_bound tmProj4_1 tmProj4_2 x (tmProj4_1_spaceOf_le x) (tmProj4_2_spaceOf_le x)
    have hpAll := pair_space_bound _ _ x hp1 hDP
    simp only [nat4Enc_length, nat2Enc_length] at hpAll; omega
  have hCondIn : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe)
      (TM2Spec.pair
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
          (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
        (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))
      (TM2Spec.pair
        (TM2Spec.pair tmProj4_1 tmProj4_2)
        (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))).spaceOf x ≤ 760 * L + 1250 := by
    refine le_trans (cond_space_bound _ _ _ x hTest (sBranch := 520 * L + 840) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat4Enc_length] <;> omega
  have hInl : (TM2Spec.comp
      (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_1) tmNatLe)
        (TM2Spec.pair
          (TM2Spec.pair
            (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmProj4_3 tmNatShiftR1)) tmNatSub)
            (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.comp tmProj4_4 tmNatShiftR1)) tmNatAdd))
          (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1)))
        (TM2Spec.pair
          (TM2Spec.pair tmProj4_1 tmProj4_2)
          (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) (TM2Spec.comp tmProj4_4 tmNatShiftR1))))
      (tmInl nat4Enc nat2Enc)).spaceOf x ≤ 1000 * L + 1700 := by
    refine le_trans (comp_space_bound _ (tmInl nat4Enc nat2Enc) x hCondIn (tmInl_spaceOf_le nat4Enc nat2Enc _)) ?_
    split_ifs <;> simp only [nat4Enc_length, sumBitEnc, List.length_cons] <;> omega
  dsimp only [tmDivSubStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x hLe1 (sBranch := 1000 * L + 1700) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] <;> omega

private noncomputable def tmDivShiftSub :
    TM2Spec nat4Enc nat2Enc (fun x => divSubFn x.1.1 x.1.2 x.2.1 x.2.2) :=
  let L : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => divSubFn x.1.1 x.1.2 x.2.1 x.2.2) tmDivSubStep
    (fun x => ((natEnc x.2.2).length + 1) * (500000 * L x + 500000))
    (fun x => 3500 * L x + 2800)
    (fun x0 => by
      let I : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun y =>
        y.1.1 ≤ x0.1.1 ∧ y.1.2 + y.2.2 ≤ x0.1.2 + x0.2.2 ∧ y.2.1 ≤ x0.2.1 ∧ y.2.2 ≤ x0.2.2
      let Φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun y => (natEnc y.2.2).length
      refine loopTrace_of_measure I Φ (fun y => divSubFn y.1.1 y.1.2 y.2.1 y.2.2)
        (500000 * L x0 + 500000) (3500 * L x0 + 2800) (fun y hy => by
          rcases hy with ⟨hr, hqp, hd, hp⟩
          have hrL : (natEnc y.1.1).length ≤ (natEnc x0.1.1).length := natEnc_length_mono hr
          have hdL : (natEnc y.2.1).length ≤ (natEnc x0.2.1).length := natEnc_length_mono hd
          have hpL : (natEnc y.2.2).length ≤ (natEnc x0.2.2).length := natEnc_length_mono hp
          have hqL : (natEnc y.1.2).length ≤ max (natEnc x0.1.2).length (natEnc x0.2.2).length + 1 :=
            le_trans (natEnc_length_mono (by omega : y.1.2 ≤ x0.1.2 + x0.2.2)) (natEnc_length_add_le _ _)
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ 2 * L x0 := by
            dsimp only [L]; omega
          have hstT := tmDivSubStep_timeOf_le y
          have hstS := tmDivSubStep_spaceOf_le y
          have hdl := natEnc_length_div_le y.2.1 2
          have hpl := natEnc_length_div_le y.2.2 2
          have hsub := natEnc_length_sub_le y.1.1 (y.2.1 / 2)
          have hadd := natEnc_length_add_le y.1.2 (y.2.2 / 2)
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [divSubStepFn]
            split_ifs <;> simp only [nat4Enc_length, nat2Enc_length] <;> omega
          · dsimp only [divSubStepFn]
            split_ifs <;> simp only [nat4Enc_length, nat2Enc_length] <;> omega
          · dsimp only [divSubStepFn]
            by_cases hp1 : y.2.2 ≤ 1
            · simp only [hp1, decide_true, ↓reduceIte]
              rw [divSubFn_eq]; simp [hp1]
            · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hp0 : y.2.2 ≠ 0 := by omega
              have hltΦ : (natEnc (y.2.2 / 2)).length < (natEnc y.2.2).length := by
                rw [natEnc_cons_div_mod hp0, List.length_cons]; omega
              by_cases hle : y.2.1 / 2 ≤ y.1.1
              · simp only [hle, decide_true, ↓reduceIte]
                dsimp only [I]
                refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, hltΦ⟩
                conv_rhs => rw [divSubFn_eq]; simp [hp1, hle]
              · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                dsimp only [I]
                refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, hltΦ⟩
                conv_rhs => rw [divSubFn_eq]; simp [hp1, hle])
        x0 ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)

private lemma divMod_pipeline_eq (p : ℕ × ℕ) :
    (if decide (p.2 = 0) then (0, p.1)
     else
       let al := divAlignFn p.1 p.2 1
       divSubFn al.1 0 al.2.1 al.2.2) = (p.1 / p.2, p.1 % p.2) := by
  by_cases hb : p.2 = 0
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases divAlignFn_spec p.1 p.2 p.2 1 hb ⟨0, by simp, by simp⟩ with ⟨k, hal, hlt⟩
    rw [hal]
    exact divSubFn_spec p.1 p.2 hb k p.1 0 hlt (by simp)

private noncomputable def tmDivModPos :
    TM2Spec nat2Enc nat2Enc (fun p =>
      let al := divAlignFn p.1 p.2 1
      divSubFn al.1 0 al.2.1 al.2.2) :=
  let mInit : TM2Spec nat2Enc nat3Enc (fun p => (p.1, (p.2, 1))) :=
    TM2Spec.pair (TM2Spec.fst natEnc natEnc)
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1))
  let mPrepSub : TM2Spec nat3Enc nat4Enc (fun x => ((x.1, 0), (x.2.1, x.2.2))) :=
    TM2Spec.pair
      (TM2Spec.pair tmProj3_1 (TM2Spec.const nat3Enc natEnc 0))
      (TM2Spec.snd natEnc nat2Enc)
  TM2Spec.comp mInit (TM2Spec.comp tmDivAlign (TM2Spec.comp mPrepSub tmDivShiftSub))

private lemma tmDivModPos_timeOf_le (p : ℕ × ℕ) :
    tmDivModPos.timeOf p ≤
      65000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 65000000 := by
  let a := (natEnc p.1).length
  let b := (natEnc p.2).length
  let N := a + b + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  have hInit : (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1))).timeOf p ≤ 120 * N + 200 := by
    have hp2 := pair_time_bound (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p le_rfl le_rfl
    have hp1 := pair_time_bound (TM2Spec.fst natEnc natEnc) _ p le_rfl hp2
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one] at hp1
    dsimp only [N, a, b]; omega
  let al := divAlignFn p.1 p.2 1
  have hal := divAlignFn_lengths_tight p.1 p.2 1
  have hal1 : (natEnc al.1).length = a := by dsimp only [al, a]; rw [hal.1]
  have hal2 : (natEnc al.2.1).length ≤ N := by have := hal.2.1; dsimp only [al, N, a, b]; omega
  have hal3 : (natEnc al.2.2).length ≤ N + 1 := by
    have := hal.2.2; rw [natEnc_length_one] at this; dsimp only [al, N, a, b]; omega
  have hAlign : tmDivAlign.timeOf (p.1, (p.2, 1)) ≤ 500000 * N ^ 2 + 500000 := by
    dsimp only [tmDivAlign]
    rw [tmLoopBounded_timeOf]
    simp only [nat3Enc_length, natEnc_length_one]
    have hmul : ((natEnc p.1).length + 2) *
        (75000 * ((natEnc p.1).length + (natEnc p.2).length + 1 + 1) + 50000) ≤
        450000 * N ^ 2 + 450000 := by
      have h1 : (natEnc p.1).length + 2 ≤ N + 1 := by dsimp only [N, a, b]; omega
      have h2 : (natEnc p.1).length + (natEnc p.2).length + 1 + 1 = N + 1 := rfl
      rw [h2]; nlinarith
    have h1 : (natEnc p.1).length ≤ N := by dsimp only [N, a, b]; omega
    have h2 : (natEnc p.2).length ≤ N := by dsimp only [N, a, b]; omega
    have ha1 : (natEnc (divAlignFn p.1 p.2 1).1).length = a := hal1
    have ha2 : (natEnc (divAlignFn p.1 p.2 1).2.1).length ≤ N := hal2
    have ha3 : (natEnc (divAlignFn p.1 p.2 1).2.2).length ≤ N + 1 := hal3
    have ha_le : a ≤ N := by dsimp only [N, a, b]; omega
    omega
  have hPrep : (TM2Spec.pair
      (TM2Spec.pair tmProj3_1 (TM2Spec.const nat3Enc natEnc 0))
      (TM2Spec.snd natEnc nat2Enc)).timeOf al ≤ 500 * N + 700 := by
    have hp1 := pair_time_bound tmProj3_1 (TM2Spec.const nat3Enc natEnc 0) al (tmProj3_1_timeOf_le al) le_rfl
    have hpAll := pair_time_bound _ (TM2Spec.snd natEnc nat2Enc) al hp1 le_rfl
    simp only [tm2Spec_const_timeOf, tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length, natEnc_length_zero] at hpAll
    have : a ≤ N := by dsimp only [N, a, b]; omega
    omega
  have hSub : tmDivShiftSub.timeOf ((al.1, 0), (al.2.1, al.2.2)) ≤ 7000000 * N ^ 2 + 7000000 := by
    dsimp only [tmDivShiftSub]
    rw [tmLoopBounded_timeOf]
    have hresL := divSubFn_lengths al.1 0 al.2.1 al.2.2
    simp only [nat4Enc_length, nat2Enc_length, natEnc_length_zero] at hresL ⊢
    have h1 : a ≤ N := by dsimp only [N, a, b]; omega
    have hmul : ((natEnc al.2.2).length + 1) *
        (500000 * ((natEnc al.1).length + 0 + (natEnc al.2.1).length + (natEnc al.2.2).length + 1) + 500000) ≤
        6500000 * N ^ 2 + 6500000 := by
      have hA : (natEnc al.2.2).length + 1 ≤ N + 2 := by omega
      have hB : (natEnc al.1).length + 0 + (natEnc al.2.1).length + (natEnc al.2.2).length + 1 ≤ 3 * N + 2 := by omega
      have hProd : ((natEnc al.2.2).length + 1) *
          (500000 * ((natEnc al.1).length + 0 + (natEnc al.2.1).length + (natEnc al.2.2).length + 1) + 500000) ≤
          (N + 2) * (500000 * (3 * N + 2) + 500000) := Nat.mul_le_mul hA (by omega)
      nlinarith
    omega
  dsimp only [tmDivModPos]
  have hc3 := comp_time_bound _ tmDivShiftSub al hPrep hSub
  have hc2 := comp_time_bound tmDivAlign _ (p.1, (p.2, 1)) hAlign hc3
  have hc1 := comp_time_bound _ _ p hInit hc2
  have hresL := divSubFn_lengths al.1 0 al.2.1 al.2.2
  simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length, natEnc_length_zero, natEnc_length_one] at hc1 hresL
  have h1 : a ≤ N := by dsimp only [N, a, b]; omega
  have h2 : b ≤ N := by dsimp only [N, a, b]; omega
  have hlin : 65000000 * N ^ 2 + 65000000 ≥ 59000000 * N ^ 2 + 59000000 + 20000 * N + 40000 := by nlinarith
  dsimp only [al, N, a, b] at hc1 hal1 hal2 hal3 hresL h1 h2 hlin ⊢
  omega

private lemma tmDivModPos_spaceOf_le (p : ℕ × ℕ) :
    tmDivModPos.spaceOf p ≤
      16000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 16000 := by
  let a := (natEnc p.1).length
  let b := (natEnc p.2).length
  let N := a + b + 1
  have hInit : (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1))).spaceOf p ≤ 40 * N + 60 := by
    have hp2 := pair_space_bound (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p le_rfl le_rfl
    have hp1 := pair_space_bound (TM2Spec.fst natEnc natEnc) _ p le_rfl hp2
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_one] at hp1
    dsimp only [N, a, b]; omega
  let al := divAlignFn p.1 p.2 1
  have hal := divAlignFn_lengths_tight p.1 p.2 1
  have hal1 : (natEnc al.1).length = a := by dsimp only [al, a]; rw [hal.1]
  have hal2 : (natEnc al.2.1).length ≤ N := by have := hal.2.1; dsimp only [al, N, a, b]; omega
  have hal3 : (natEnc al.2.2).length ≤ N + 1 := by
    have := hal.2.2; rw [natEnc_length_one] at this; dsimp only [al, N, a, b]; omega
  have hAlign : tmDivAlign.spaceOf (p.1, (p.2, 1)) ≤ 1400 * N + 2400 := by
    dsimp only [tmDivAlign]
    rw [tmLoopBounded_spaceOf]
    simp only [nat3Enc_length, natEnc_length_one]
    have ha1 : (natEnc (divAlignFn p.1 p.2 1).1).length = a := hal1
    have ha2 : (natEnc (divAlignFn p.1 p.2 1).2.1).length ≤ N := hal2
    have ha3 : (natEnc (divAlignFn p.1 p.2 1).2.2).length ≤ N + 1 := hal3
    dsimp only [N, a, b] at ha1 ha2 ha3 ⊢; omega
  have hPrep : (TM2Spec.pair
      (TM2Spec.pair tmProj3_1 (TM2Spec.const nat3Enc natEnc 0))
      (TM2Spec.snd natEnc nat2Enc)).spaceOf al ≤ 160 * N + 260 := by
    have hp1 := pair_space_bound tmProj3_1 (TM2Spec.const nat3Enc natEnc 0) al (tmProj3_1_spaceOf_le al) le_rfl
    have hpAll := pair_space_bound _ (TM2Spec.snd natEnc nat2Enc) al hp1 le_rfl
    simp only [tm2Spec_const_spaceOf, tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length, natEnc_length_zero] at hpAll
    have : a ≤ N := by dsimp only [N, a, b]; omega
    omega
  have hSub : tmDivShiftSub.spaceOf ((al.1, 0), (al.2.1, al.2.2)) ≤ 12000 * N + 11000 := by
    dsimp only [tmDivShiftSub]
    rw [tmLoopBounded_spaceOf]
    have hresL := divSubFn_lengths al.1 0 al.2.1 al.2.2
    simp only [nat4Enc_length, nat2Enc_length, natEnc_length_zero] at hresL ⊢
    have : a ≤ N := by dsimp only [N, a, b]; omega
    omega
  dsimp only [tmDivModPos]
  have hc3 := comp_space_bound _ tmDivShiftSub al hPrep hSub
  have hc2 := comp_space_bound tmDivAlign _ (p.1, (p.2, 1)) hAlign hc3
  have hc1 := comp_space_bound _ _ p hInit hc2
  have hresL := divSubFn_lengths al.1 0 al.2.1 al.2.2
  simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length, natEnc_length_zero, natEnc_length_one] at hc1 hresL
  have : a ≤ N := by dsimp only [N, a, b]; omega
  have : b ≤ N := by dsimp only [N, a, b]; omega
  dsimp only [al, a, b] at hc1 hal1 hal2 hal3 hresL
  omega

/-- Quadratic-time, linear-space binary division with remainder `(a, b) ↦ (a / b, a % b)`,
matching Lean's convention `a / 0 = 0, a % 0 = a`. -/
noncomputable def tmNatDivMod :
    TM2Spec nat2Enc nat2Enc (fun p => (p.1 / p.2, p.1 % p.2)) :=
  let mFull := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero)
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc))
    tmDivModPos
  mFull.weaken divMod_pipeline_eq mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatDivMod_timeOf_le (p : ℕ × ℕ) :
    tmNatDivMod.timeOf p ≤
      140000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 140000000 := by
  let N := (natEnc p.1).length + (natEnc p.2).length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  have hTest : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).timeOf p ≤ 200 * N + 300 := by
    have hc := comp_time_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero p le_rfl (tmNatIsZero_timeOf_le p.2)
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [N]; omega
  have hZero : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 60 * N + 80 := by
    have hp := pair_time_bound (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
    simp only [tm2Spec_const_timeOf, tm2Spec_fst_timeOf, nat2Enc_length, natEnc_length_zero] at hp
    dsimp only [N]; omega
  have hPos : tmDivModPos.timeOf p ≤ 65000000 * N ^ 2 + 65000000 := tmDivModPos_timeOf_le p
  dsimp only [tmNatDivMod, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ p hTest (tBranch := 65000000 * N ^ 2 + 65000000) (by split_ifs <;> nlinarith)) ?_
  have hal := divAlignFn_lengths_tight p.1 p.2 1
  have hresL := divSubFn_lengths (divAlignFn p.1 p.2 1).1 0 (divAlignFn p.1 p.2 1).2.1 (divAlignFn p.1 p.2 1).2.2
  have hal3 : (natEnc (divAlignFn p.1 p.2 1).2.2).length ≤ N + 1 := by
    have := hal.2.2; rw [natEnc_length_one] at this; dsimp only [N]; omega
  split_ifs
  · simp only [nat2Enc_length, natEnc_length_zero]; dsimp only [N] at *; nlinarith
  · rw [hal.1] at hresL ⊢
    simp only [nat2Enc_length, natEnc_length_zero] at hresL ⊢
    dsimp only [N] at *
    have h1 : (natEnc (divSubFn p.1 0 (divAlignFn p.1 p.2 1).2.1 (divAlignFn p.1 p.2 1).2.2).1).length ≤ N + 2 := by omega
    have h2 : (natEnc (divSubFn p.1 0 (divAlignFn p.1 p.2 1).2.1 (divAlignFn p.1 p.2 1).2.2).2).length ≤ N := by omega
    dsimp only [N] at h1 h2
    nlinarith

lemma tmNatDivMod_spaceOf_le (p : ℕ × ℕ) :
    tmNatDivMod.spaceOf p ≤
      20000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20000 := by
  let N := (natEnc p.1).length + (natEnc p.2).length + 1
  have hTest : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).spaceOf p ≤ 40 * N + 60 := by
    have hc := comp_space_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero p le_rfl (tmNatIsZero_spaceOf_le p.2)
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [N]; omega
  have hZero : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc)).spaceOf p ≤ 30 * N + 40 := by
    have hp := pair_space_bound (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
    simp only [tm2Spec_const_spaceOf, tm2Spec_fst_spaceOf, nat2Enc_length, natEnc_length_zero] at hp
    dsimp only [N]; omega
  have hPos : tmDivModPos.spaceOf p ≤ 16000 * N + 16000 := tmDivModPos_spaceOf_le p
  dsimp only [tmNatDivMod, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ p hTest (sBranch := 16000 * N + 16000) (by split_ifs <;> omega)) ?_
  have hal := divAlignFn_lengths_tight p.1 p.2 1
  have hresL := divSubFn_lengths (divAlignFn p.1 p.2 1).1 0 (divAlignFn p.1 p.2 1).2.1 (divAlignFn p.1 p.2 1).2.2
  have hal3 : (natEnc (divAlignFn p.1 p.2 1).2.2).length ≤ N + 1 := by
    have := hal.2.2; rw [natEnc_length_one] at this; dsimp only [N]; omega
  split_ifs
  · simp only [nat2Enc_length, natEnc_length_zero]; dsimp only [N] at *; omega
  · rw [hal.1] at hresL ⊢
    simp only [nat2Enc_length, natEnc_length_zero] at hresL ⊢
    dsimp only [N] at *; omega

/-- Quotient `(a, b) ↦ a / b` in $O((|a|+|b|+1)^2)$ time and $O(|a|+|b|+1)$ space. -/
noncomputable def tmNatDiv : TM2Spec nat2Enc natEnc (fun p => p.1 / p.2) :=
  TM2Spec.comp tmNatDivMod (TM2Spec.fst natEnc natEnc)

/-- Remainder `(a, b) ↦ a % b` in $O((|a|+|b|+1)^2)$ time and $O(|a|+|b|+1)$ space. -/
noncomputable def tmNatMod : TM2Spec nat2Enc natEnc (fun p => p.1 % p.2) :=
  TM2Spec.comp tmNatDivMod (TM2Spec.snd natEnc natEnc)

lemma tmNatDiv_timeOf_le (p : ℕ × ℕ) :
    tmNatDiv.timeOf p ≤ 300000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 300000000 := by
  dsimp only [tmNatDiv]
  have hc := comp_time_bound tmNatDivMod (TM2Spec.fst natEnc natEnc) p (tmNatDivMod_timeOf_le p) le_rfl
  have hdivL := natEnc_length_div_le p.1 p.2
  have hmodL := natEnc_length_mod_le p.1 p.2
  simp only [tm2Spec_fst_timeOf, nat2Enc_length] at hc
  nlinarith

lemma tmNatDiv_spaceOf_le (p : ℕ × ℕ) :
    tmNatDiv.spaceOf p ≤ 22000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 22000 := by
  dsimp only [tmNatDiv]
  have hc := comp_space_bound tmNatDivMod (TM2Spec.fst natEnc natEnc) p (tmNatDivMod_spaceOf_le p) le_rfl
  have hdivL := natEnc_length_div_le p.1 p.2
  have hmodL := natEnc_length_mod_le p.1 p.2
  simp only [tm2Spec_fst_spaceOf, nat2Enc_length] at hc
  omega

lemma tmNatMod_timeOf_le (p : ℕ × ℕ) :
    tmNatMod.timeOf p ≤ 300000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 300000000 := by
  dsimp only [tmNatMod]
  have hc := comp_time_bound tmNatDivMod (TM2Spec.snd natEnc natEnc) p (tmNatDivMod_timeOf_le p) le_rfl
  have hdivL := natEnc_length_div_le p.1 p.2
  have hmodL := natEnc_length_mod_le p.1 p.2
  simp only [tm2Spec_snd_timeOf, nat2Enc_length] at hc
  nlinarith

lemma tmNatMod_spaceOf_le (p : ℕ × ℕ) :
    tmNatMod.spaceOf p ≤ 22000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 22000 := by
  dsimp only [tmNatMod]
  have hc := comp_space_bound tmNatDivMod (TM2Spec.snd natEnc natEnc) p (tmNatDivMod_spaceOf_le p) le_rfl
  have hdivL := natEnc_length_div_le p.1 p.2
  have hmodL := natEnc_length_mod_le p.1 p.2
  simp only [tm2Spec_snd_spaceOf, nat2Enc_length] at hc
  omega

/-! ### Integer Square Root (`tmNatISqrt`) -/

private noncomputable def tmNatShiftL2 : TM2Spec natEnc natEnc (fun n => 4 * n) :=
  let m := TM2Spec.comp tmNatShiftL1 tmNatShiftL1
  m.weaken (fun n => by omega) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatShiftL2_timeOf_le (n : ℕ) :
    tmNatShiftL2.timeOf n ≤ 120 * (natEnc n).length + 140 := by
  dsimp only [tmNatShiftL2, TM2Spec.weaken]
  have hc := comp_time_bound tmNatShiftL1 tmNatShiftL1 n
    (tmNatShiftL1_timeOf_le n) (tmNatShiftL1_timeOf_le (2 * n))
  have h2 := natEnc_length_two_mul_le n
  have h4 := natEnc_length_two_mul_le (2 * n)
  omega

private lemma tmNatShiftL2_spaceOf_le (n : ℕ) :
    tmNatShiftL2.spaceOf n ≤ 30 * (natEnc n).length + 30 := by
  dsimp only [tmNatShiftL2, TM2Spec.weaken]
  have hc := comp_space_bound tmNatShiftL1 tmNatShiftL1 n
    (tmNatShiftL1_spaceOf_le n) (tmNatShiftL1_spaceOf_le (2 * n))
  have h2 := natEnc_length_two_mul_le n
  have h4 := natEnc_length_two_mul_le (2 * n)
  omega

private noncomputable def tmNatShiftR2 : TM2Spec natEnc natEnc (fun n => n / 4) :=
  let m := TM2Spec.comp tmNatShiftR1 tmNatShiftR1
  m.weaken (fun n => by omega) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatShiftR2_timeOf_le (n : ℕ) :
    tmNatShiftR2.timeOf n ≤ 120 * (natEnc n).length + 140 := by
  dsimp only [tmNatShiftR2, TM2Spec.weaken]
  have hc := comp_time_bound tmNatShiftR1 tmNatShiftR1 n
    (tmNatShiftR1_timeOf_le n) (tmNatShiftR1_timeOf_le (n / 2))
  have h2 := natEnc_length_div_le n 2
  have h4 := natEnc_length_div_le (n / 2) 2
  omega

private lemma tmNatShiftR2_spaceOf_le (n : ℕ) :
    tmNatShiftR2.spaceOf n ≤ 30 * (natEnc n).length + 30 := by
  dsimp only [tmNatShiftR2, TM2Spec.weaken]
  have hc := comp_space_bound tmNatShiftR1 tmNatShiftR1 n
    (tmNatShiftR1_spaceOf_le n) (tmNatShiftR1_spaceOf_le (n / 2))
  have h2 := natEnc_length_div_le n 2
  have h4 := natEnc_length_div_le (n / 2) 2
  omega

-- Phase 1 of integer square root: find smallest `4 ^ m > n`.
private def sqrtAlignStepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if decide (x.2 = 0) then .inr x
  else if decide (x.2 ≤ x.1) then .inl (x.1, 4 * x.2)
  else .inr x

private def sqrtAlignFn (n p : ℕ) : ℕ × ℕ :=
  if _ : p = 0 then (n, p)
  else if _ : p ≤ n then sqrtAlignFn n (4 * p)
  else (n, p)
termination_by n + 1 - p

private lemma sqrtAlignFn_eq (n p : ℕ) :
    sqrtAlignFn n p =
      if p = 0 then (n, p)
      else if p ≤ n then sqrtAlignFn n (4 * p)
      else (n, p) := by
  conv_lhs => unfold sqrtAlignFn
  simp only [dite_eq_ite]

private lemma sqrtAlignFn_spec (n k : ℕ) :
    ∃ m, sqrtAlignFn n (4 ^ k) = (n, 4 ^ m) ∧ n < 4 ^ m := by
  generalize hd : n + 1 - 4 ^ k = diff
  induction diff using Nat.strong_induction_on generalizing k with
  | h diff ih =>
    rw [sqrtAlignFn_eq]
    have hpos : 4 ^ k ≠ 0 := by positivity
    simp only [hpos, ↓reduceIte]
    by_cases hle : 4 ^ k ≤ n
    · simp only [hle, ↓reduceIte]
      have hmul : 4 * 4 ^ k = 4 ^ (k + 1) := by ring
      rw [hmul]
      have hlt : n + 1 - 4 ^ (k + 1) < diff := by
        have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        omega
      exact ih _ hlt (k + 1) rfl
    · simp only [hle, ↓reduceIte]
      exact ⟨k, rfl, by omega⟩

private lemma sqrtAlignFn_lengths (n p : ℕ) :
    (sqrtAlignFn n p).1 = n ∧
    (natEnc (sqrtAlignFn n p).2).length ≤ max (natEnc p).length ((natEnc n).length + 2) := by
  generalize hm : (natEnc n).length + 1 - (natEnc p).length = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [sqrtAlignFn_eq]
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]; exact ⟨trivial, le_max_left _ _⟩
    · by_cases hle : p ≤ n
      · simp only [hp, ↓reduceIte, hle]
        have hlen_le : (natEnc p).length ≤ (natEnc n).length := natEnc_length_mono hle
        have h2p : (natEnc (2 * p)).length = (natEnc p).length + 1 := by
          rw [natEnc_two_mul hp, List.length_cons]
        have h4p : (natEnc (4 * p)).length = (natEnc p).length + 2 := by
          have : 4 * p = 2 * (2 * p) := by omega
          rw [this, natEnc_two_mul (by omega), List.length_cons, h2p]
        have hlt : (natEnc n).length + 1 - (natEnc (4 * p)).length < m := by omega
        have hrec := ih _ hlt (4 * p) rfl
        exact ⟨hrec.1, by omega⟩
      · simp only [hp, ↓reduceIte, hle]; exact ⟨trivial, le_max_left _ _⟩

private noncomputable def tmSqrtAlignStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc nat2Enc) sqrtAlignStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero)
    (tmInr nat2Enc nat2Enc)
    (TM2Spec.cond
      (TM2Spec.comp (tmPairSwap natEnc natEnc) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL2))
        (tmInl nat2Enc nat2Enc))
      (tmInr nat2Enc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSqrtAlignStep_timeOf_le (x : ℕ × ℕ) :
    tmSqrtAlignStep.timeOf x ≤
      15000 * ((natEnc x.1).length + (natEnc x.2).length + 1) + 16000 := by
  let L := (natEnc x.1).length + (natEnc x.2).length + 1
  have h4 := natEnc_length_two_mul_le (2 * x.2)
  have h2 := natEnc_length_two_mul_le x.2
  have h4' : (natEnc (4 * x.2)).length ≤ (natEnc x.2).length + 2 := by
    have : 4 * x.2 = 2 * (2 * x.2) := by omega
    rw [this]; omega
  have h1 : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).timeOf x ≤ 200 * L + 300 := by
    have hc := comp_time_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero x le_rfl (tmNatIsZero_timeOf_le x.2)
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have h2t : (tmInr nat2Enc nat2Enc).timeOf x ≤ 12 * L + 20 := by
    have := tmInr_timeOf_le nat2Enc nat2Enc x
    simp only [nat2Enc_length] at this; dsimp only [L]; omega
  have h3 : (TM2Spec.comp (tmPairSwap natEnc natEnc) tmNatLe).timeOf x ≤ 800 * L + 1000 := by
    have hc := comp_time_bound (tmPairSwap natEnc natEnc) tmNatLe x
      (tmPairSwap_timeOf_le natEnc natEnc x) (tmNatLe_timeOf_le x.swap)
    simp only [nat2Enc_length, Prod.swap, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have h4t : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL2))
      (tmInl nat2Enc nat2Enc)).timeOf x ≤ 1800 * L + 2400 := by
    have hs := comp_time_bound (TM2Spec.snd natEnc natEnc) tmNatShiftL2 x le_rfl (tmNatShiftL2_timeOf_le x.2)
    have hp := pair_time_bound (TM2Spec.fst natEnc natEnc) _ x le_rfl hs
    have hc := comp_time_bound _ (tmInl nat2Enc nat2Enc) x hp (tmInl_timeOf_le nat2Enc nat2Enc _)
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hinner : (TM2Spec.cond
      (TM2Spec.comp (tmPairSwap natEnc natEnc) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL2))
        (tmInl nat2Enc nat2Enc))
      (tmInr nat2Enc nat2Enc)).timeOf x ≤ 5500 * L + 7000 := by
    refine le_trans (cond_time_bound _ _ _ x h3 (tBranch := 1800 * L + 2400) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega
  dsimp only [tmSqrtAlignStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x h1 (tBranch := 5500 * L + 7000) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega

private lemma tmSqrtAlignStep_spaceOf_le (x : ℕ × ℕ) :
    tmSqrtAlignStep.spaceOf x ≤
      200 * ((natEnc x.1).length + (natEnc x.2).length + 1) + 250 := by
  let L := (natEnc x.1).length + (natEnc x.2).length + 1
  have h4 := natEnc_length_two_mul_le (2 * x.2)
  have h2 := natEnc_length_two_mul_le x.2
  have h4' : (natEnc (4 * x.2)).length ≤ (natEnc x.2).length + 2 := by
    have : 4 * x.2 = 2 * (2 * x.2) := by omega
    rw [this]; omega
  have h1 : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).spaceOf x ≤ 30 * L + 40 := by
    have hc := comp_space_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero x le_rfl (tmNatIsZero_spaceOf_le x.2)
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have h2s : (tmInr nat2Enc nat2Enc).spaceOf x ≤ 12 * L + 12 := by
    have := tmInr_spaceOf_le nat2Enc nat2Enc x
    simp only [nat2Enc_length] at this; dsimp only [L]; omega
  have h3 : (TM2Spec.comp (tmPairSwap natEnc natEnc) tmNatLe).spaceOf x ≤ 60 * L + 70 := by
    have hc := comp_space_bound (tmPairSwap natEnc natEnc) tmNatLe x
      (tmPairSwap_spaceOf_le natEnc natEnc x) (tmNatLe_spaceOf_le x.swap)
    simp only [nat2Enc_length, Prod.swap, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have h4s : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL2))
      (tmInl nat2Enc nat2Enc)).spaceOf x ≤ 90 * L + 100 := by
    have hs := comp_space_bound (TM2Spec.snd natEnc natEnc) tmNatShiftL2 x le_rfl (tmNatShiftL2_spaceOf_le x.2)
    have hp := pair_space_bound (TM2Spec.fst natEnc natEnc) _ x le_rfl hs
    have hc := comp_space_bound _ (tmInl nat2Enc nat2Enc) x hp (tmInl_spaceOf_le nat2Enc nat2Enc _)
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hinner : (TM2Spec.cond
      (TM2Spec.comp (tmPairSwap natEnc natEnc) tmNatLe)
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL2))
        (tmInl nat2Enc nat2Enc))
      (tmInr nat2Enc nat2Enc)).spaceOf x ≤ 160 * L + 190 := by
    refine le_trans (cond_space_bound _ _ _ x h3 (sBranch := 90 * L + 100) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega
  dsimp only [tmSqrtAlignStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x h1 (sBranch := 160 * L + 190) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega

private noncomputable def tmSqrtAlign :
    TM2Spec nat2Enc nat2Enc (fun x => sqrtAlignFn x.1 x.2) :=
  let L : ℕ × ℕ → ℕ := fun x => (natEnc x.1).length + (natEnc x.2).length + 1
  tmLoopBounded (fun x => sqrtAlignFn x.1 x.2) tmSqrtAlignStep
    (fun x => ((natEnc x.1).length + 2) * (70000 * L x + 70000))
    (fun x => 600 * L x + 700)
    (fun x0 => by
      set L0 := L x0
      let I : ℕ × ℕ → Prop := fun y =>
        y.1 = x0.1 ∧
        (natEnc y.2).length ≤ max (natEnc x0.2).length ((natEnc x0.1).length + 2)
      let Φ : ℕ × ℕ → ℕ := fun y =>
        if y.2 = 0 then 0 else (natEnc y.1).length + 1 - (natEnc y.2).length
      have hΦ0 : Φ x0 + 1 ≤ (natEnc x0.1).length + 2 := by dsimp only [Φ]; split_ifs <;> omega
      refine loopTrace_of_measure_le I Φ (fun y => sqrtAlignFn y.1 y.2)
        ((natEnc x0.1).length + 2) (70000 * L0 + 70000) (600 * L0 + 700) (fun y hy => by
          rcases hy with ⟨hy1, hyp⟩
          have hyL : (natEnc y.1).length + (natEnc y.2).length + 1 ≤ 2 * L0 + 1 := by
            rw [hy1]; dsimp only [L0, L]; omega
          have hstT := tmSqrtAlignStep_timeOf_le y
          have hstS := tmSqrtAlignStep_spaceOf_le y
          have h4' : (natEnc (4 * y.2)).length ≤ (natEnc y.2).length + 2 := by
            have : 4 * y.2 = 2 * (2 * y.2) := by omega
            have h2 := natEnc_length_two_mul_le y.2
            have h4 := natEnc_length_two_mul_le (2 * y.2)
            rw [this]; omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [sqrtAlignStepFn]
            split_ifs <;> simp only [nat2Enc_length] <;> omega
          · dsimp only [sqrtAlignStepFn]
            split_ifs <;> simp only [nat2Enc_length] <;> omega
          · dsimp only [sqrtAlignStepFn]
            by_cases hp : y.2 = 0
            · simp only [hp, decide_true, ↓reduceIte]
              rw [sqrtAlignFn_eq]; simp only [↓reduceIte]
              rcases y with ⟨yn, yp⟩; simp at hp; subst hp; rfl
            · by_cases hle : y.2 ≤ y.1
              · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, hle, decide_true]
                have hlen_le : (natEnc y.2).length ≤ (natEnc y.1).length := natEnc_length_mono hle
                have h2p : (natEnc (2 * y.2)).length = (natEnc y.2).length + 1 := by
                  rw [natEnc_two_mul hp, List.length_cons]
                have h4p : (natEnc (4 * y.2)).length = (natEnc y.2).length + 2 := by
                  have : 4 * y.2 = 2 * (2 * y.2) := by omega
                  rw [this, natEnc_two_mul (by omega), List.length_cons, h2p]
                dsimp only [I]
                refine ⟨⟨hy1, by rw [← hy1]; omega⟩, ?_, ?_⟩
                · conv_rhs => rw [sqrtAlignFn_eq]
                  simp [hp, hle]
                · dsimp only [Φ]
                  have h4p0 : 4 * y.2 ≠ 0 := by omega
                  simp only [hp, h4p0, ↓reduceIte, h4p]; omega
              · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, hle]
                rw [sqrtAlignFn_eq]; simp only [hp, hle, ↓reduceIte])
        x0 ⟨rfl, le_max_left _ _⟩ hΦ0)

-- Phase 2 of integer square root: digit-by-digit restoring loop on `(r, (q, p))`.
private def sqrtLoopStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 ≤ 1) then .inr x.2.1
  else if decide (x.2.1 + x.2.2 / 4 ≤ x.1) then
    .inl (x.1 - (x.2.1 + x.2.2 / 4), (x.2.1 / 2 + x.2.2 / 4, x.2.2 / 4))
  else .inl (x.1, (x.2.1 / 2, x.2.2 / 4))

private def sqrtLoopFn (r q p : ℕ) : ℕ :=
  if _ : p ≤ 1 then q
  else if q + p / 4 ≤ r then sqrtLoopFn (r - (q + p / 4)) (q / 2 + p / 4) (p / 4)
  else sqrtLoopFn r (q / 2) (p / 4)
termination_by p

private lemma sqrtLoopFn_eq (r q p : ℕ) :
    sqrtLoopFn r q p =
      if p ≤ 1 then q
      else if q + p / 4 ≤ r then sqrtLoopFn (r - (q + p / 4)) (q / 2 + p / 4) (p / 4)
      else sqrtLoopFn r (q / 2) (p / 4) := by
  conv_lhs => unfold sqrtLoopFn
  simp only [dite_eq_ite]

private lemma sqrtLoopFn_spec (n : ℕ) :
    ∀ k r q x, q = x * 4 ^ k → r + x ^ 2 * 4 ^ k = n → r < (2 * x + 1) * 4 ^ k →
      sqrtLoopFn r q (4 ^ k) = Nat.sqrt n := by
  intro k
  induction k with
  | zero =>
    intro r q x hq hr hlt
    rw [sqrtLoopFn_eq]
    simp only [pow_zero, le_refl, ↓reduceIte, mul_one] at hq hr hlt ⊢
    rw [hq]
    exact Nat.eq_sqrt.mpr ⟨by nlinarith, by nlinarith⟩
  | succ k ih =>
    intro r q x hq hr hlt
    rw [sqrtLoopFn_eq]
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hnotle : ¬ 4 ^ (k + 1) ≤ 1 := by omega
    have hdiv4 : 4 ^ (k + 1) / 4 = 4 ^ k := by rw [hpow]; omega
    have hq2 : q / 2 = (2 * x) * 4 ^ k := by
      have : q = 2 * ((2 * x) * 4 ^ k) := by rw [hq, hpow]; ring
      omega
    simp only [hnotle, ↓reduceIte, hdiv4, hq2]
    by_cases hbranch : q + 4 ^ k ≤ r
    · simp only [hbranch, ↓reduceIte]
      apply ih (r - (q + 4 ^ k)) (2 * x * 4 ^ k + 4 ^ k) (2 * x + 1)
      · ring
      · have hq4 : q + 4 ^ k = (4 * x + 1) * 4 ^ k := by rw [hq, hpow]; ring
        have hsq : (2 * x + 1) ^ 2 * 4 ^ k = x ^ 2 * 4 ^ (k + 1) + (q + 4 ^ k) := by
          rw [hq4, hpow]; ring
        omega
      · have hq4 : q + 4 ^ k = (4 * x + 1) * 4 ^ k := by rw [hq, hpow]; ring
        have hlim : (2 * (2 * x + 1) + 1) * 4 ^ k + (q + 4 ^ k) = (2 * x + 1) * 4 ^ (k + 1) := by
          rw [hq4, hpow]; ring
        omega
    · simp only [hbranch, ↓reduceIte]
      apply ih r (2 * x * 4 ^ k) (2 * x)
      · rfl
      · have hsq : (2 * x) ^ 2 * 4 ^ k = x ^ 2 * 4 ^ (k + 1) := by rw [hpow]; ring
        omega
      · have hq4 : q + 4 ^ k = (2 * (2 * x) + 1) * 4 ^ k := by rw [hq, hpow]; ring
        omega

private lemma sqrtLoopFn_le (r q p : ℕ) : sqrtLoopFn r q p ≤ q + p := by
  induction p using Nat.strong_induction_on generalizing r q with
  | h p ih =>
    rw [sqrtLoopFn_eq]
    by_cases hp : p ≤ 1
    · simp only [hp, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]
      have hlt : p / 4 < p := by omega
      split_ifs
      · exact le_trans (ih (p / 4) hlt _ _) (by omega)
      · exact le_trans (ih (p / 4) hlt _ _) (by omega)

private lemma isqrt_pipeline_eq (n : ℕ) :
    sqrtLoopFn (sqrtAlignFn n 1).1 0 (sqrtAlignFn n 1).2 = Nat.sqrt n := by
  have h1 : (1 : ℕ) = 4 ^ 0 := rfl
  rcases sqrtAlignFn_spec n 0 with ⟨m, hEq, hlt⟩
  rw [h1, hEq]
  exact sqrtLoopFn_spec n m n 0 0 (by simp) (by simp) (by simpa using hlt)

private noncomputable def tmSqrtLoopTest :
    TM2Spec nat3Enc boolBitEnc (fun x => decide (x.2.1 + x.2.2 / 4 ≤ x.1)) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_2 (TM2Spec.comp tmProj3_3 tmNatShiftR2))
        tmNatAdd)
      tmProj3_1)
    tmNatLe

private lemma tmSqrtLoopTest_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopTest.timeOf x ≤
      12000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 12000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hadd := natEnc_length_add_le x.2.1 (x.2.2 / 4)
  have hsh := comp_time_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_timeOf_le x) (tmNatShiftR2_timeOf_le x.2.2)
  have hp1 := pair_time_bound tmProj3_2 _ x (tmProj3_2_timeOf_le x) hsh
  have ha := comp_time_bound _ tmNatAdd x hp1 (tmNatAdd_timeOf_le (x.2.1, x.2.2 / 4))
  have hp2 := pair_time_bound _ tmProj3_1 x ha (tmProj3_1_timeOf_le x)
  dsimp only [tmSqrtLoopTest]
  have hc := comp_time_bound _ tmNatLe x hp2 (tmNatLe_timeOf_le (x.2.1 + x.2.2 / 4, x.1))
  simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
  omega

private lemma tmSqrtLoopTest_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopTest.spaceOf x ≤
      220 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 250 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hadd := natEnc_length_add_le x.2.1 (x.2.2 / 4)
  have hsh := comp_space_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_spaceOf_le x) (tmNatShiftR2_spaceOf_le x.2.2)
  have hp1 := pair_space_bound tmProj3_2 _ x (tmProj3_2_spaceOf_le x) hsh
  have ha := comp_space_bound _ tmNatAdd x hp1 (tmNatAdd_spaceOf_le (x.2.1, x.2.2 / 4))
  have hp2 := pair_space_bound _ tmProj3_1 x ha (tmProj3_1_spaceOf_le x)
  dsimp only [tmSqrtLoopTest]
  have hc := comp_space_bound _ tmNatLe x hp2 (tmNatLe_spaceOf_le (x.2.1 + x.2.2 / 4, x.1))
  simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
  omega

private noncomputable def tmSqrtLoopTake :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc)
      (fun x => .inl (x.1 - (x.2.1 + x.2.2 / 4), (x.2.1 / 2 + x.2.2 / 4, x.2.2 / 4))) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.comp (TM2Spec.pair tmProj3_2 (TM2Spec.comp tmProj3_3 tmNatShiftR2)) tmNatAdd))
        tmNatSub)
      (TM2Spec.pair
        (TM2Spec.comp
          (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftR1) (TM2Spec.comp tmProj3_3 tmNatShiftR2))
          tmNatAdd)
        (TM2Spec.comp tmProj3_3 tmNatShiftR2)))
    (tmInl nat3Enc natEnc)

private lemma tmSqrtLoopTake_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopTake.timeOf x ≤
      85000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 85000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hadd1 := natEnc_length_add_le x.2.1 (x.2.2 / 4)
  have hsub := natEnc_length_sub_le x.1 (x.2.1 + x.2.2 / 4)
  have hadd2 := natEnc_length_add_le (x.2.1 / 2) (x.2.2 / 4)
  have hp4M : (TM2Spec.comp tmProj3_3 tmNatShiftR2).timeOf x ≤ 400 * L + 500 := by
    have hc := comp_time_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_timeOf_le x) (tmNatShiftR2_timeOf_le x.2.2)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hq2M : (TM2Spec.comp tmProj3_2 tmNatShiftR1).timeOf x ≤ 200 * L + 250 := by
    have hc := comp_time_bound tmProj3_2 tmNatShiftR1 x (tmProj3_2_timeOf_le x) (tmNatShiftR1_timeOf_le x.2.1)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hrNew : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.comp (TM2Spec.pair tmProj3_2 (TM2Spec.comp tmProj3_3 tmNatShiftR2)) tmNatAdd))
      tmNatSub).timeOf x ≤ 11000 * L + 12000 := by
    have hp1 := pair_time_bound tmProj3_2 _ x (tmProj3_2_timeOf_le x) hp4M
    have ha := comp_time_bound _ tmNatAdd x hp1 (tmNatAdd_timeOf_le (x.2.1, x.2.2 / 4))
    have hp2 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) ha
    have hs := comp_time_bound _ tmNatSub x hp2 (tmNatSub_timeOf_le (x.1, x.2.1 + x.2.2 / 4))
    simp only [nat3Enc_length, nat2Enc_length] at hs; dsimp only [L]; omega
  have hqNew : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftR1) (TM2Spec.comp tmProj3_3 tmNatShiftR2))
      tmNatAdd).timeOf x ≤ 3200 * L + 4000 := by
    have hp := pair_time_bound _ _ x hq2M hp4M
    have ha := comp_time_bound _ tmNatAdd x hp (tmNatAdd_timeOf_le (x.2.1 / 2, x.2.2 / 4))
    simp only [nat3Enc_length, nat2Enc_length] at ha; dsimp only [L]; omega
  have hpair2 := pair_time_bound _ _ x hqNew hp4M
  have hpair1 := pair_time_bound _ _ x hrNew hpair2
  dsimp only [tmSqrtLoopTake]
  have hc := comp_time_bound _ (tmInl nat3Enc natEnc) x hpair1 (tmInl_timeOf_le nat3Enc natEnc _)
  simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  omega

private lemma tmSqrtLoopTake_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopTake.spaceOf x ≤
      550 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 650 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hadd1 := natEnc_length_add_le x.2.1 (x.2.2 / 4)
  have hsub := natEnc_length_sub_le x.1 (x.2.1 + x.2.2 / 4)
  have hadd2 := natEnc_length_add_le (x.2.1 / 2) (x.2.2 / 4)
  have hp4M : (TM2Spec.comp tmProj3_3 tmNatShiftR2).spaceOf x ≤ 60 * L + 70 := by
    have hc := comp_space_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_spaceOf_le x) (tmNatShiftR2_spaceOf_le x.2.2)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hq2M : (TM2Spec.comp tmProj3_2 tmNatShiftR1).spaceOf x ≤ 40 * L + 50 := by
    have hc := comp_space_bound tmProj3_2 tmNatShiftR1 x (tmProj3_2_spaceOf_le x) (tmNatShiftR1_spaceOf_le x.2.1)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hrNew : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.comp (TM2Spec.pair tmProj3_2 (TM2Spec.comp tmProj3_3 tmNatShiftR2)) tmNatAdd))
      tmNatSub).spaceOf x ≤ 240 * L + 280 := by
    have hp1 := pair_space_bound tmProj3_2 _ x (tmProj3_2_spaceOf_le x) hp4M
    have ha := comp_space_bound _ tmNatAdd x hp1 (tmNatAdd_spaceOf_le (x.2.1, x.2.2 / 4))
    have hp2 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) ha
    have hs := comp_space_bound _ tmNatSub x hp2 (tmNatSub_spaceOf_le (x.1, x.2.1 + x.2.2 / 4))
    simp only [nat3Enc_length, nat2Enc_length] at hs; dsimp only [L]; omega
  have hqNew : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftR1) (TM2Spec.comp tmProj3_3 tmNatShiftR2))
      tmNatAdd).spaceOf x ≤ 160 * L + 190 := by
    have hp := pair_space_bound _ _ x hq2M hp4M
    have ha := comp_space_bound _ tmNatAdd x hp (tmNatAdd_spaceOf_le (x.2.1 / 2, x.2.2 / 4))
    simp only [nat3Enc_length, nat2Enc_length] at ha; dsimp only [L]; omega
  have hpair2 := pair_space_bound _ _ x hqNew hp4M
  have hpair1 := pair_space_bound _ _ x hrNew hpair2
  dsimp only [tmSqrtLoopTake]
  have hc := comp_space_bound _ (tmInl nat3Enc natEnc) x hpair1 (tmInl_spaceOf_le nat3Enc natEnc _)
  simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  omega

private noncomputable def tmSqrtLoopSkip :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc)
      (fun x => .inl (x.1, (x.2.1 / 2, x.2.2 / 4))) :=
  TM2Spec.comp
    (TM2Spec.pair tmProj3_1
      (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftR1) (TM2Spec.comp tmProj3_3 tmNatShiftR2)))
    (tmInl nat3Enc natEnc)

private lemma tmSqrtLoopSkip_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopSkip.timeOf x ≤
      6000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 6000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hp4M : (TM2Spec.comp tmProj3_3 tmNatShiftR2).timeOf x ≤ 400 * L + 500 := by
    have hc := comp_time_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_timeOf_le x) (tmNatShiftR2_timeOf_le x.2.2)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hq2M : (TM2Spec.comp tmProj3_2 tmNatShiftR1).timeOf x ≤ 200 * L + 250 := by
    have hc := comp_time_bound tmProj3_2 tmNatShiftR1 x (tmProj3_2_timeOf_le x) (tmNatShiftR1_timeOf_le x.2.1)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hp2 := pair_time_bound _ _ x hq2M hp4M
  have hp1 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) hp2
  dsimp only [tmSqrtLoopSkip]
  have hc := comp_time_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_timeOf_le nat3Enc natEnc _)
  simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  omega

private lemma tmSqrtLoopSkip_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopSkip.spaceOf x ≤
      200 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 250 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hp4M : (TM2Spec.comp tmProj3_3 tmNatShiftR2).spaceOf x ≤ 60 * L + 70 := by
    have hc := comp_space_bound tmProj3_3 tmNatShiftR2 x (tmProj3_3_spaceOf_le x) (tmNatShiftR2_spaceOf_le x.2.2)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hq2M : (TM2Spec.comp tmProj3_2 tmNatShiftR1).spaceOf x ≤ 40 * L + 50 := by
    have hc := comp_space_bound tmProj3_2 tmNatShiftR1 x (tmProj3_2_spaceOf_le x) (tmNatShiftR1_spaceOf_le x.2.1)
    simp only [nat3Enc_length] at hc; dsimp only [L]; omega
  have hp2 := pair_space_bound _ _ x hq2M hp4M
  have hp1 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) hp2
  dsimp only [tmSqrtLoopSkip]
  have hc := comp_space_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_spaceOf_le nat3Enc natEnc _)
  simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  omega

private noncomputable def tmSqrtLoopStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) sqrtLoopStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp tmProj3_3 tmNatLeOne)
    (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc))
    (TM2Spec.cond tmSqrtLoopTest tmSqrtLoopTake tmSqrtLoopSkip)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSqrtLoopStep_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopStep.timeOf x ≤
      420000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 420000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hsub := natEnc_length_sub_le x.1 (x.2.1 + x.2.2 / 4)
  have hadd2 := natEnc_length_add_le (x.2.1 / 2) (x.2.2 / 4)
  have hLe1 : (TM2Spec.comp tmProj3_3 tmNatLeOne).timeOf x ≤ 1000 * L + 1200 := by
    have hc := comp_time_bound tmProj3_3 tmNatLeOne x (tmProj3_3_timeOf_le x) (tmNatLeOne_timeOf_le x.2.2)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hDone : (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)).timeOf x ≤ 400 * L + 500 := by
    have hc := comp_time_bound tmProj3_2 (tmInr nat3Enc natEnc) x
      (tmProj3_2_timeOf_le x) (tmInr_timeOf_le nat3Enc natEnc x.2.1)
    simp only [nat3Enc_length, sumBitEnc, List.length_cons] at hc; dsimp only [L]; omega
  have hT := tmSqrtLoopTest_timeOf_le x
  have hTk := tmSqrtLoopTake_timeOf_le x
  have hSk := tmSqrtLoopSkip_timeOf_le x
  have hinner : (TM2Spec.cond tmSqrtLoopTest tmSqrtLoopTake tmSqrtLoopSkip).timeOf x ≤
      200000 * L + 200000 := by
    refine le_trans (cond_time_bound _ _ _ x hT (tBranch := 85000 * L + 85000) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega
  dsimp only [tmSqrtLoopStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x hLe1 (tBranch := 200000 * L + 200000) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega

private lemma tmSqrtLoopStep_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmSqrtLoopStep.spaceOf x ≤
      1000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + 1200 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hp4 := natEnc_length_div_le x.2.2 4
  have hq2 := natEnc_length_div_le x.2.1 2
  have hsub := natEnc_length_sub_le x.1 (x.2.1 + x.2.2 / 4)
  have hadd2 := natEnc_length_add_le (x.2.1 / 2) (x.2.2 / 4)
  have hLe1 : (TM2Spec.comp tmProj3_3 tmNatLeOne).spaceOf x ≤ 100 * L + 120 := by
    have hc := comp_space_bound tmProj3_3 tmNatLeOne x (tmProj3_3_spaceOf_le x) (tmNatLeOne_spaceOf_le x.2.2)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hDone : (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)).spaceOf x ≤ 80 * L + 100 := by
    have hc := comp_space_bound tmProj3_2 (tmInr nat3Enc natEnc) x
      (tmProj3_2_spaceOf_le x) (tmInr_spaceOf_le nat3Enc natEnc x.2.1)
    simp only [nat3Enc_length, sumBitEnc, List.length_cons] at hc; dsimp only [L]; omega
  have hT := tmSqrtLoopTest_spaceOf_le x
  have hTk := tmSqrtLoopTake_spaceOf_le x
  have hSk := tmSqrtLoopSkip_spaceOf_le x
  have hinner : (TM2Spec.cond tmSqrtLoopTest tmSqrtLoopTake tmSqrtLoopSkip).spaceOf x ≤
      820 * L + 980 := by
    refine le_trans (cond_space_bound _ _ _ x hT (sBranch := 550 * L + 650) (by split_ifs <;> omega)) ?_
    split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega
  dsimp only [tmSqrtLoopStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x hLe1 (sBranch := 820 * L + 980) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat3Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega

private noncomputable def tmSqrtLoop :
    TM2Spec nat3Enc natEnc (fun x => sqrtLoopFn x.1 x.2.1 x.2.2) :=
  let L : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => sqrtLoopFn x.1 x.2.1 x.2.2) tmSqrtLoopStep
    (fun x => ((natEnc x.2.2).length + 1) * (2000000 * L x + 2000000))
    (fun x => 2500 * L x + 2500)
    (fun x0 => by
      set L0 := L x0
      let I : ℕ × (ℕ × ℕ) → Prop := fun y =>
        y.1 ≤ x0.1 ∧ y.2.1 + y.2.2 ≤ x0.2.1 + x0.2.2 ∧ y.2.2 ≤ x0.2.2
      let Φ : ℕ × (ℕ × ℕ) → ℕ := fun y => (natEnc y.2.2).length
      refine loopTrace_of_measure I Φ (fun y => sqrtLoopFn y.1 y.2.1 y.2.2)
        (2000000 * L0 + 2000000) (2500 * L0 + 2500) (fun y hy => by
          rcases hy with ⟨hyr, hyqp, hyp⟩
          have hrL : (natEnc y.1).length ≤ (natEnc x0.1).length := natEnc_length_mono hyr
          have hpL : (natEnc y.2.2).length ≤ (natEnc x0.2.2).length := natEnc_length_mono hyp
          have hqL : (natEnc y.2.1).length ≤ (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1 := by
            have h1 : (natEnc y.2.1).length ≤ (natEnc (x0.2.1 + x0.2.2)).length :=
              natEnc_length_mono (by omega)
            have h2 := natEnc_length_add_le x0.2.1 x0.2.2
            omega
          have hyL : (natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ 2 * L0 := by
            dsimp only [L0, L]; omega
          have hstT := tmSqrtLoopStep_timeOf_le y
          have hstS := tmSqrtLoopStep_spaceOf_le y
          have hp4 := natEnc_length_div_le y.2.2 4
          have hq2 := natEnc_length_div_le y.2.1 2
          have hsub := natEnc_length_sub_le y.1 (y.2.1 + y.2.2 / 4)
          have hadd2 := natEnc_length_add_le (y.2.1 / 2) (y.2.2 / 4)
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [sqrtLoopStepFn]
            split_ifs <;> simp only [nat3Enc_length] <;> omega
          · dsimp only [sqrtLoopStepFn]
            split_ifs <;> simp only [nat3Enc_length] <;> omega
          · dsimp only [sqrtLoopStepFn]
            by_cases hp1 : y.2.2 ≤ 1
            · simp only [hp1, decide_true, ↓reduceIte]
              rw [sqrtLoopFn_eq]; simp only [hp1, ↓reduceIte]
            · have hp2 : 2 ≤ y.2.2 := by omega
              have hdiv4_lt : (natEnc (y.2.2 / 4)).length < (natEnc y.2.2).length := by
                have h2ne : y.2.2 ≠ 0 := by omega
                have hlen2 : (natEnc (y.2.2 / 2)).length + 1 = (natEnc y.2.2).length := by
                  rw [natEnc_cons_div_mod h2ne, List.length_cons]
                have h4eq : y.2.2 / 4 = (y.2.2 / 2) / 2 := by omega
                have hle4 := natEnc_length_div_le (y.2.2 / 2) 2
                rw [h4eq]; omega
              by_cases hbr : y.2.1 + y.2.2 / 4 ≤ y.1
              · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte, hbr, decide_true]
                dsimp only [I, Φ]
                refine ⟨⟨by omega, by omega, by omega⟩, ?_, hdiv4_lt⟩
                conv_rhs => rw [sqrtLoopFn_eq]
                simp [hp1, hbr]
              · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte, hbr]
                dsimp only [I, Φ]
                refine ⟨⟨by omega, by omega, by omega⟩, ?_, hdiv4_lt⟩
                conv_rhs => rw [sqrtLoopFn_eq]
                simp [hp1, hbr])
        x0 ⟨le_rfl, le_rfl, le_rfl⟩)

/-- Integer square root `n ↦ Nat.sqrt n` in $O((|n|+1)^2)$ time and $O(|n|+1)$ space
(restoring binary digit-by-digit algorithm, using zero multiplications). -/
noncomputable def tmNatISqrt : TM2Spec natEnc natEnc Nat.sqrt :=
  let mInit := TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)
  let mPrep := TM2Spec.pair (TM2Spec.fst natEnc natEnc)
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.snd natEnc natEnc))
  let mFull := TM2Spec.comp mInit (TM2Spec.comp tmSqrtAlign (TM2Spec.comp mPrep tmSqrtLoop))
  mFull.weaken isqrt_pipeline_eq mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatISqrt_timeOf_le (n : ℕ) :
    tmNatISqrt.timeOf n ≤ 150000000 * ((natEnc n).length + 1) ^ 2 + 150000000 := by
  let N := (natEnc n).length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  let al := sqrtAlignFn n 1
  have hal := sqrtAlignFn_lengths n 1
  have hal1 : (natEnc al.1).length = (natEnc n).length := by dsimp only [al]; rw [hal.1]
  have hal2 : (natEnc al.2).length ≤ N + 1 := by
    have := hal.2; rw [natEnc_length_one] at this; dsimp only [al, N]; omega
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)).timeOf n ≤
      40 * N + 60 := by
    have hp := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one] at hp
    dsimp only [N]; omega
  have hAlign : tmSqrtAlign.timeOf (n, 1) ≤ 450000 * N ^ 2 + 450000 := by
    dsimp only [tmSqrtAlign]
    rw [tmLoopBounded_timeOf]
    simp only [nat2Enc_length, natEnc_length_one]
    have hmul : ((natEnc n).length + 2) * (70000 * ((natEnc n).length + 1 + 1) + 70000) ≤
        400000 * N ^ 2 + 400000 := by
      have h1 : (natEnc n).length + 2 = N + 1 := rfl
      rw [h1]; nlinarith
    have ha1 : (natEnc (sqrtAlignFn n 1).1).length = (natEnc n).length := hal1
    have ha2 : (natEnc (sqrtAlignFn n 1).2).length ≤ N + 1 := hal2
    dsimp only [N] at ha2 hmul hN_le_sq ⊢
    omega
  have hPrep : (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.snd natEnc natEnc))).timeOf al ≤
      200 * N + 300 := by
    have hp2 := pair_time_bound (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.snd natEnc natEnc) al le_rfl le_rfl
    have hp1 := pair_time_bound (TM2Spec.fst natEnc natEnc) _ al le_rfl hp2
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, tm2Spec_const_timeOf,
      nat2Enc_length, natEnc_length_zero] at hp1
    have : (natEnc n).length ≤ N := by dsimp only [N]; omega
    omega
  have hresL : (natEnc (sqrtLoopFn al.1 0 al.2)).length ≤ N + 1 := by
    have hle := sqrtLoopFn_le al.1 0 al.2
    have hm : (natEnc (sqrtLoopFn al.1 0 al.2)).length ≤ (natEnc al.2).length :=
      natEnc_length_mono (by omega)
    omega
  have hLoop : tmSqrtLoop.timeOf (al.1, (0, al.2)) ≤ 17000000 * N ^ 2 + 17000000 := by
    dsimp only [tmSqrtLoop]
    rw [tmLoopBounded_timeOf]
    simp only [nat3Enc_length, natEnc_length_zero]
    have hA : (natEnc al.2).length + 1 ≤ N + 2 := by omega
    have hB : (natEnc al.1).length + 0 + (natEnc al.2).length + 1 ≤ 2 * N + 1 := by
      dsimp only [N] at hal1 hal2 ⊢; omega
    have hProd : ((natEnc al.2).length + 1) *
        (2000000 * ((natEnc al.1).length + 0 + (natEnc al.2).length + 1) + 2000000) ≤
        (N + 2) * (2000000 * (2 * N + 1) + 2000000) := Nat.mul_le_mul hA (by omega)
    have hquad : (N + 2) * (2000000 * (2 * N + 1) + 2000000) ≤ 16000000 * N ^ 2 + 16000000 := by
      nlinarith
    have : (natEnc al.1).length ≤ N := by dsimp only [N]; omega
    omega
  dsimp only [tmNatISqrt, TM2Spec.weaken]
  have hc3 := comp_time_bound _ tmSqrtLoop al hPrep hLoop
  have hc2 := comp_time_bound tmSqrtAlign _ (n, 1) hAlign hc3
  have hc1 := comp_time_bound _ _ n hInit hc2
  simp only [nat3Enc_length, nat2Enc_length, natEnc_length_zero, natEnc_length_one] at hc1
  have h1 : (natEnc n).length ≤ N := by dsimp only [N]; omega
  have hlin : 150000000 * N ^ 2 + 150000000 ≥ 140000000 * N ^ 2 + 140000000 + 20000 * N + 40000 := by
    nlinarith
  dsimp only [al, N] at hc1 hal1 hal2 hresL h1 hlin ⊢
  omega

lemma tmNatISqrt_spaceOf_le (n : ℕ) :
    tmNatISqrt.spaceOf n ≤ 12000 * ((natEnc n).length + 1) + 12000 := by
  let N := (natEnc n).length + 1
  let al := sqrtAlignFn n 1
  have hal := sqrtAlignFn_lengths n 1
  have hal1 : (natEnc al.1).length = (natEnc n).length := by dsimp only [al]; rw [hal.1]
  have hal2 : (natEnc al.2).length ≤ N + 1 := by
    have := hal.2; rw [natEnc_length_one] at this; dsimp only [al, N]; omega
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)).spaceOf n ≤
      20 * N + 25 := by
    have hp := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_one] at hp
    dsimp only [N]; omega
  have hAlign : tmSqrtAlign.spaceOf (n, 1) ≤ 1000 * N + 1600 := by
    dsimp only [tmSqrtAlign]
    rw [tmLoopBounded_spaceOf]
    simp only [nat2Enc_length, natEnc_length_one]
    have ha1 : (natEnc (sqrtAlignFn n 1).1).length = (natEnc n).length := hal1
    have ha2 : (natEnc (sqrtAlignFn n 1).2).length ≤ N + 1 := hal2
    dsimp only [N] at ha2 ⊢; omega
  have hPrep : (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.snd natEnc natEnc))).spaceOf al ≤
      80 * N + 100 := by
    have hp2 := pair_space_bound (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.snd natEnc natEnc) al le_rfl le_rfl
    have hp1 := pair_space_bound (TM2Spec.fst natEnc natEnc) _ al le_rfl hp2
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, tm2Spec_const_spaceOf,
      nat2Enc_length, natEnc_length_zero] at hp1
    have : (natEnc n).length ≤ N := by dsimp only [N]; omega
    omega
  have hresL : (natEnc (sqrtLoopFn al.1 0 al.2)).length ≤ N + 1 := by
    have hle := sqrtLoopFn_le al.1 0 al.2
    have hm : (natEnc (sqrtLoopFn al.1 0 al.2)).length ≤ (natEnc al.2).length :=
      natEnc_length_mono (by omega)
    omega
  have hLoop : tmSqrtLoop.spaceOf (al.1, (0, al.2)) ≤ 6000 * N + 6000 := by
    dsimp only [tmSqrtLoop]
    rw [tmLoopBounded_spaceOf]
    simp only [nat3Enc_length, natEnc_length_zero]
    have : (natEnc n).length ≤ N := by dsimp only [N]; omega
    omega
  dsimp only [tmNatISqrt, TM2Spec.weaken]
  have hc3 := comp_space_bound _ tmSqrtLoop al hPrep hLoop
  have hc2 := comp_space_bound tmSqrtAlign _ (n, 1) hAlign hc3
  have hc1 := comp_space_bound _ _ n hInit hc2
  simp only [nat3Enc_length, nat2Enc_length, natEnc_length_zero, natEnc_length_one] at hc1
  have : (natEnc n).length ≤ N := by dsimp only [N]; omega
  dsimp only [al, N] at hc1 hal1 hal2 hresL ⊢
  omega

/-! ### Euclidean GCD (`tmNatGcd`) -/

private def gcdStepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (x.2 = 0) then .inr x.1 else .inl (x.2, x.1 % x.2)

private noncomputable def tmGcdStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) gcdStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero)
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) tmNatMod)
      (tmInl nat2Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGcdStep_timeOf_le (x : ℕ × ℕ) :
    tmGcdStep.timeOf x ≤
      2800000000 * ((natEnc x.1).length + (natEnc x.2).length + 1) ^ 2 + 2800000000 := by
  let L := (natEnc x.1).length + (natEnc x.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hmodL := natEnc_length_mod_le x.1 x.2
  have hTest : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).timeOf x ≤ 200 * L + 300 := by
    have hc := comp_time_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero x le_rfl (tmNatIsZero_timeOf_le x.2)
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hDone : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)).timeOf x ≤ 40 * L + 60 := by
    have hc := comp_time_bound (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) x
      le_rfl (tmInr_timeOf_le nat2Enc natEnc x.1)
    simp only [tm2Spec_fst_timeOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hStep : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) tmNatMod)
      (tmInl nat2Enc natEnc)).timeOf x ≤ 1300000000 * L ^ 2 + 1300000000 := by
    have hp := pair_time_bound (TM2Spec.snd natEnc natEnc) tmNatMod x le_rfl (tmNatMod_timeOf_le x)
    have hc := comp_time_bound _ (tmInl nat2Enc natEnc) x hp (tmInl_timeOf_le nat2Enc natEnc (x.2, x.1 % x.2))
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L] at hL_le_sq ⊢
    nlinarith
  dsimp only [tmGcdStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x hTest (tBranch := 1300000000 * L ^ 2 + 1300000000)
    (by split_ifs <;> nlinarith)) ?_
  split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] at * <;> nlinarith

private lemma tmGcdStep_spaceOf_le (x : ℕ × ℕ) :
    tmGcdStep.spaceOf x ≤
      26000 * ((natEnc x.1).length + (natEnc x.2).length + 1) + 26000 := by
  let L := (natEnc x.1).length + (natEnc x.2).length + 1
  have hmodL := natEnc_length_mod_le x.1 x.2
  have hTest : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZero).spaceOf x ≤ 40 * L + 60 := by
    have hc := comp_space_bound (TM2Spec.snd natEnc natEnc) tmNatIsZero x le_rfl (tmNatIsZero_spaceOf_le x.2)
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hDone : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)).spaceOf x ≤ 30 * L + 40 := by
    have hc := comp_space_bound (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) x
      le_rfl (tmInr_spaceOf_le nat2Enc natEnc x.1)
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hStep : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.snd natEnc natEnc) tmNatMod)
      (tmInl nat2Enc natEnc)).spaceOf x ≤ 24000 * L + 24000 := by
    have hp := pair_space_bound (TM2Spec.snd natEnc natEnc) tmNatMod x le_rfl (tmNatMod_spaceOf_le x)
    have hc := comp_space_bound _ (tmInl nat2Enc natEnc) x hp (tmInl_spaceOf_le nat2Enc natEnc (x.2, x.1 % x.2))
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  dsimp only [tmGcdStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x hTest (sBranch := 24000 * L + 24000) (by split_ifs <;> omega)) ?_
  split_ifs <;> simp only [nat2Enc_length, sumBitEnc, List.length_cons] <;> dsimp only [L] <;> omega

private lemma two_mul_mod_lt_of_le {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) :
    2 * (a % b) < a := by
  have hlt : a % b < b := Nat.mod_lt a hb
  have heq : b * (a / b) + a % b = a := Nat.div_add_mod a b
  by_cases h2 : 2 * b ≤ a
  · omega
  · have hq1 : 1 ≤ a / b := Nat.div_pos hle hb
    have hq2 : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hq : a / b = 1 := by omega
    rw [hq, mul_one] at heq
    omega

private lemma gcd_loopTrace {T S : ℕ × ℕ → ℕ} (Mlen stepT stepS : ℕ)
    (hstep : ∀ x : ℕ × ℕ, (natEnc x.1).length ≤ Mlen → (natEnc x.2).length ≤ Mlen →
      T x ≤ stepT ∧ S x ≤ stepS) :
    ∀ k a b, (natEnc a).length ≤ Mlen → (natEnc b).length ≤ Mlen → (natEnc b).length ≤ k →
      ∃ t s, t ≤ (2 * k + 2) * stepT ∧ s ≤ stepS ∧
        LoopTrace gcdStepFn T S (a, b) (Nat.gcd a b) t s := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b ha hb hk
    have hTS1 := hstep (a, b) ha hb
    by_cases hb0 : b = 0
    · subst hb0
      have hfn : gcdStepFn (a, 0) = .inr a := by simp [gcdStepFn]
      refine ⟨T (a, 0), S (a, 0), ?_, hTS1.2, ?_⟩
      · have : 1 * stepT ≤ (2 * k + 2) * stepT := Nat.mul_le_mul_right stepT (by omega)
        have h1 : 1 * stepT = stepT := Nat.one_mul stepT
        omega
      · simpa [Nat.gcd_zero_right] using LoopTrace.done (T := T) (S := S) hfn
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      set r := a % b
      have hrb : r < b := Nat.mod_lt a hbpos
      have hrM : (natEnc r).length ≤ Mlen := le_trans (natEnc_length_mono (le_of_lt hrb)) hb
      have hfn1 : gcdStepFn (a, b) = .inl (b, r) := by simp [gcdStepFn, hb0, r]
      have hgcd1 : Nat.gcd a b = Nat.gcd b r := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      have hTS2 := hstep (b, r) hb hrM
      by_cases hr0 : r = 0
      · have hfn2 : gcdStepFn (b, r) = .inr b := by simp [gcdStepFn, hr0]
        have hgb : Nat.gcd a b = b := by rw [hgcd1, hr0, Nat.gcd_zero_right]
        have htr2 : LoopTrace gcdStepFn T S (b, r) (Nat.gcd a b) (T (b, r)) (S (b, r)) := by
          rw [hgb]
          exact LoopTrace.done hfn2
        refine ⟨T (a, b) + T (b, r), max (S (a, b)) (S (b, r)), ?_, max_le hTS1.2 hTS2.2,
          LoopTrace.more hfn1 htr2⟩
        have : 2 * stepT ≤ (2 * k + 2) * stepT := Nat.mul_le_mul_right stepT (by omega)
        omega
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        set r' := b % r
        have hr'r : r' < r := Nat.mod_lt b hrpos
        have hr'M : (natEnc r').length ≤ Mlen := le_trans (natEnc_length_mono (le_of_lt hr'r)) hrM
        have hfn2 : gcdStepFn (b, r) = .inl (r, r') := by simp [gcdStepFn, hr0, r']
        have hgcd2 : Nat.gcd b r = Nat.gcd r r' := by
          rw [Nat.gcd_comm b r, Nat.gcd_rec, Nat.gcd_comm]
        have h2r' : 2 * r' < b := two_mul_mod_lt_of_le hrpos (le_of_lt hrb)
        have hlen_lt : (natEnc r').length < (natEnc b).length :=
          natEnc_length_lt_of_two_mul_lt h2r'
        have hk_lt : (natEnc r').length < k := lt_of_lt_of_le hlen_lt hk
        rcases ih (natEnc r').length hk_lt r r' hrM hr'M le_rfl with ⟨t', s', ht', hs', htr'⟩
        rw [← hgcd2, ← hgcd1] at htr'
        refine ⟨T (a, b) + (T (b, r) + t'), max (S (a, b)) (max (S (b, r)) s'), ?_,
          max_le hTS1.2 (max_le hTS2.2 hs'), LoopTrace.more hfn1 (LoopTrace.more hfn2 htr')⟩
        have hmul : (2 * (natEnc r').length + 2) * stepT ≤ (2 * k) * stepT :=
          Nat.mul_le_mul_right stepT (by omega)
        have hadd : (2 * k + 2) * stepT = 2 * k * stepT + 2 * stepT := by ring
        omega

/-- Euclidean greatest common divisor `(a, b) ↦ Nat.gcd a b` in $O((|a|+|b|+1)^3)$ time
and $O(|a|+|b|+1)$ space. -/
noncomputable def tmNatGcd : TM2Spec nat2Enc natEnc (fun p => Nat.gcd p.1 p.2) :=
  let N : ℕ × ℕ → ℕ := fun p => (natEnc p.1).length + (natEnc p.2).length + 1
  tmLoopBounded (fun p => Nat.gcd p.1 p.2) tmGcdStep
    (fun p => (2 * (natEnc p.2).length + 2) * (24000000000 * N p ^ 2 + 24000000000))
    (fun p => 55000 * N p + 55000)
    (fun p => by
      set Mlen := (natEnc p.1).length + (natEnc p.2).length
      have hN : N p = Mlen + 1 := rfl
      refine gcd_loopTrace Mlen (24000000000 * N p ^ 2 + 24000000000) (55000 * N p + 55000)
        (fun x hx1 hx2 => by
          have hL : (natEnc x.1).length + (natEnc x.2).length + 1 ≤ 2 * N p := by omega
          have hLsq : ((natEnc x.1).length + (natEnc x.2).length + 1) ^ 2 ≤ 4 * N p ^ 2 := by nlinarith
          have hN1 : 1 ≤ N p := by omega
          have hNsq : N p ≤ N p ^ 2 := by nlinarith
          have hT := tmGcdStep_timeOf_le x
          have hS := tmGcdStep_spaceOf_le x
          have hmodL := natEnc_length_mod_le x.1 x.2
          constructor
          · dsimp only [gcdStepFn]
            split_ifs <;> simp only [nat2Enc_length] <;> nlinarith
          · dsimp only [gcdStepFn]
            split_ifs <;> simp only [nat2Enc_length] <;> omega)
        (natEnc p.2).length p.1 p.2 (by omega) (by omega) le_rfl)

lemma tmNatGcd_timeOf_le (p : ℕ × ℕ) :
    tmNatGcd.timeOf p ≤
      100000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 + 100000000000 := by
  let N := (natEnc p.1).length + (natEnc p.2).length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNsq : N ≤ N ^ 2 := by nlinarith
  have hNcube : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN_le_cube : N ≤ N ^ 3 := le_trans hNsq hNcube
  have hgcdL : (natEnc (Nat.gcd p.1 p.2)).length ≤ N := by
    by_cases ha : p.1 = 0
    · rw [ha, Nat.gcd_zero_left]; dsimp only [N]; omega
    · have hle : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 (Nat.pos_of_ne_zero ha)
      have := natEnc_length_mono hle
      dsimp only [N]; omega
  dsimp only [tmNatGcd]
  rw [tmLoopBounded_timeOf]
  simp only [nat2Enc_length]
  have h2b : 2 * (natEnc p.2).length + 2 ≤ 2 * N := by dsimp only [N]; omega
  have hmul : (2 * (natEnc p.2).length + 2) * (24000000000 * N ^ 2 + 24000000000) ≤
      (2 * N) * (24000000000 * N ^ 2 + 24000000000) := Nat.mul_le_mul_right _ h2b
  have hcube : (2 * N) * (24000000000 * N ^ 2 + 24000000000) =
      48000000000 * N ^ 3 + 48000000000 * N := by ring
  dsimp only [N] at hN1 hNsq hNcube hN_le_cube hgcdL hmul hcube ⊢
  nlinarith

lemma tmNatGcd_spaceOf_le (p : ℕ × ℕ) :
    tmNatGcd.spaceOf p ≤
      60000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60000 := by
  have hgcdL : (natEnc (Nat.gcd p.1 p.2)).length ≤ (natEnc p.1).length + (natEnc p.2).length := by
    by_cases ha : p.1 = 0
    · rw [ha, Nat.gcd_zero_left]; omega
    · have hle : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 (Nat.pos_of_ne_zero ha)
      have := natEnc_length_mono hle; omega
  dsimp only [tmNatGcd]
  rw [tmLoopBounded_spaceOf]
  simp only [nat2Enc_length]
  omega

/-! ### Modular Multiplication (`tmNatMulMod`) & Modular Exponentiation (`tmNatPowMod`) -/

/-- Modular multiplication `(u, (v, m)) ↦ (u * v) % m`, built from `tmNatMul M` and `tmNatMod`. -/
noncomputable def tmNatMulMod
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc natEnc (fun x => (x.1 * x.2.1) % x.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M))
      tmProj3_3)
    tmNatMod

lemma tmNatMulMod_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : ℕ × (ℕ × ℕ)) :
    (tmNatMulMod M).timeOf x ≤
      16 * M.time ((natEnc x.1).length + (natEnc x.2.1).length) +
        700000000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        700000000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmulL := natEnc_length_mul_le x.1 x.2.1
  have hmodL := natEnc_length_mod_le (x.1 * x.2.1) x.2.2
  have hp12 : (TM2Spec.pair tmProj3_1 tmProj3_2).timeOf x ≤ 300 * L + 500 := by
    have hp := pair_time_bound tmProj3_1 tmProj3_2 x (tmProj3_1_timeOf_le x) (tmProj3_2_timeOf_le x)
    simp only [nat3Enc_length] at hp; dsimp only [L]; omega
  have hmul : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M)).timeOf x ≤
      4 * M.time ((natEnc x.1).length + (natEnc x.2.1).length) + 700 * L + 1200 := by
    have hc := comp_time_bound (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M) x
      hp12 (tmNatMul_timeOf_le M (x.1, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length] at hc; dsimp only [L]; omega
  have hpair : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M))
      tmProj3_3).timeOf x ≤
      8 * M.time ((natEnc x.1).length + (natEnc x.2.1).length) + 1600 * L + 2800 := by
    have hp := pair_time_bound _ tmProj3_3 x hmul (tmProj3_3_timeOf_le x)
    simp only [nat3Enc_length] at hp; dsimp only [L]; omega
  have hmod : tmNatMod.timeOf (x.1 * x.2.1, x.2.2) ≤ 300000000 * L ^ 2 + 300000000 := by
    have hm := tmNatMod_timeOf_le (x.1 * x.2.1, x.2.2)
    have hsq : ((natEnc (x.1 * x.2.1)).length + (natEnc x.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
      have : (natEnc (x.1 * x.2.1)).length + (natEnc x.2.2).length + 1 ≤ L := by dsimp only [L]; omega
      nlinarith
    nlinarith
  dsimp only [tmNatMulMod]
  have hc := comp_time_bound _ tmNatMod x hpair hmod
  simp only [nat3Enc_length, nat2Enc_length] at hc
  dsimp only [L] at hLsq hc ⊢
  omega

lemma tmNatMulMod_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : ℕ × (ℕ × ℕ)) :
    (tmNatMulMod M).spaceOf x ≤
      M.time ((natEnc x.1).length + (natEnc x.2.1).length) * maxPushCount M.tm +
        23000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        23000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmulL := natEnc_length_mul_le x.1 x.2.1
  have hmodL := natEnc_length_mod_le (x.1 * x.2.1) x.2.2
  have hp12 : (TM2Spec.pair tmProj3_1 tmProj3_2).spaceOf x ≤ 80 * L + 100 := by
    have hp := pair_space_bound tmProj3_1 tmProj3_2 x (tmProj3_1_spaceOf_le x) (tmProj3_2_spaceOf_le x)
    simp only [nat3Enc_length] at hp; dsimp only [L]; omega
  have hmul : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M)).spaceOf x ≤
      M.time ((natEnc x.1).length + (natEnc x.2.1).length) * maxPushCount M.tm + 120 * L + 140 := by
    have hc := comp_space_bound (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M) x
      hp12 (tmNatMul_spaceOf_le M (x.1, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length] at hc; dsimp only [L]; omega
  have hpair : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M))
      tmProj3_3).spaceOf x ≤
      M.time ((natEnc x.1).length + (natEnc x.2.1).length) * maxPushCount M.tm + 200 * L + 220 := by
    have hp := pair_space_bound _ tmProj3_3 x hmul (tmProj3_3_spaceOf_le x)
    simp only [nat3Enc_length] at hp; dsimp only [L]; omega
  have hmod : tmNatMod.spaceOf (x.1 * x.2.1, x.2.2) ≤ 22000 * L + 22000 := by
    have hm := tmNatMod_spaceOf_le (x.1 * x.2.1, x.2.2)
    dsimp only at hm
    dsimp only [L]; omega
  dsimp only [tmNatMulMod]
  have hc := comp_space_bound _ tmNatMod x hpair hmod
  simp only [nat3Enc_length, nat2Enc_length] at hc
  dsimp only [L] at hc ⊢
  omega

/-- Modular exponentiation with safe `m = 0` convention (`0` when `m = 0`, else `a ^ e % m`),
ensuring polynomial output length and polynomial runtime on all inputs. -/
def natPowMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else a ^ e % m

lemma natPowMod_eq_pow_mod {a e m : ℕ} (hm : m ≠ 0) :
    natPowMod a e m = a ^ e % m := by
  simp [natPowMod, hm]

private def powModStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr 0
  else if decide (x.2.1 = 0) then .inr x.1.1
  else .inl
    ((if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1,
      (x.1.2 * x.1.2) % x.2.2),
     (x.2.1 / 2, x.2.2))

private def powModLoopFn (acc base exp m : ℕ) : ℕ :=
  if _ : m = 0 then 0
  else if _ : exp = 0 then acc
  else powModLoopFn
    (if exp % 2 = 1 then (acc * base) % m else acc)
    ((base * base) % m)
    (exp / 2)
    m
termination_by exp

private lemma powModLoopFn_eq (acc base exp m : ℕ) :
    powModLoopFn acc base exp m =
      if m = 0 then 0
      else if exp = 0 then acc
      else powModLoopFn
        (if exp % 2 = 1 then (acc * base) % m else acc)
        ((base * base) % m)
        (exp / 2)
        m := by
  conv_lhs => unfold powModLoopFn
  simp only [dite_eq_ite]

private lemma powModLoopFn_spec (m : ℕ) (hm : m ≠ 0) :
    ∀ exp acc base, acc < m →
      powModLoopFn acc base exp m = (acc * base ^ exp) % m := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | h exp ih =>
    intro acc base hacc
    rw [powModLoopFn_eq]
    simp only [hm, ↓reduceIte]
    by_cases he : exp = 0
    · simp only [he, ↓reduceIte, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · simp only [he, ↓reduceIte]
      have hdiv_lt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by omega)
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ hmpos
        rw [ih (exp / 2) hdiv_lt ((acc * base) % m) ((base * base) % m) hacc']
        rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod]
        have hexp : 2 * (exp / 2) + 1 = exp := by omega
        have hpow : acc * base * base ^ (2 * (exp / 2)) = acc * base ^ (2 * (exp / 2) + 1) := by
          rw [pow_succ]; ring
        rw [hpow, hexp]
      · simp only [hodd, ↓reduceIte]
        rw [ih (exp / 2) hdiv_lt acc ((base * base) % m) hacc]
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
        have hexp : 2 * (exp / 2) = exp := by omega
        rw [hexp]

private lemma powModLoopFn_length_le (acc base exp m : ℕ) :
    (natEnc (powModLoopFn acc base exp m)).length ≤
      max (natEnc acc).length (natEnc m).length := by
  induction exp using Nat.strong_induction_on generalizing acc base with
  | h exp ih =>
    rw [powModLoopFn_eq]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, natEnc_length_zero]; omega
    · simp only [hm, ↓reduceIte]
      by_cases he : exp = 0
      · simp only [he, ↓reduceIte]; exact le_max_left _ _
      · simp only [he, ↓reduceIte]
        have hdiv_lt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by omega)
        have hrec := ih (exp / 2) hdiv_lt
          (if exp % 2 = 1 then (acc * base) % m else acc) ((base * base) % m)
        refine le_trans hrec ?_
        split_ifs
        · have hmod := natEnc_length_mod_le_right (a := acc * base) hm
          omega
        · exact le_rfl

private lemma powMod_pipeline_eq (p : ℕ × (ℕ × ℕ)) :
    (if decide (p.2.2 = 0) then 0
     else powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2) =
    natPowMod p.1 p.2.1 p.2.2 := by
  dsimp only [natPowMod]
  by_cases hm : p.2.2 = 0
  · simp [hm]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmpos : 0 < p.2.2 := Nat.pos_of_ne_zero hm
    rw [powModLoopFn_spec p.2.2 hm p.2.1 (1 % p.2.2) (p.1 % p.2.2) (Nat.mod_lt 1 hmpos)]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private noncomputable def tmPowModNewAcc
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc natEnc
      (fun x => if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1) :=
  TM2Spec.cond
    (TM2Spec.comp tmProj4_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmNatMulMod M))
    tmProj4_1

private lemma tmPowModNewAcc_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNewAcc M).timeOf x ≤
      64 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        3000000000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        3000000000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmulL := natEnc_length_mul_le x.1.1 x.1.2
  have hmodL := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hTest : (TM2Spec.comp tmProj4_3 tmNatMod2).timeOf x ≤ 200 * L + 300 := by
    have hc := comp_time_bound tmProj4_3 tmNatMod2 x (tmProj4_3_timeOf_le x) (tmNatMod2_timeOf_le x.2.1)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hT : (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmNatMulMod M)).timeOf x ≤
      32 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) + 1450000000 * L ^ 2 + 1450000000 := by
    have hp2 := pair_time_bound tmProj4_2 tmProj4_4 x (tmProj4_2_timeOf_le x) (tmProj4_4_timeOf_le x)
    have hp1 := pair_time_bound tmProj4_1 _ x (tmProj4_1_timeOf_le x) hp2
    have hm := tmNatMulMod_timeOf_le M (x.1.1, (x.1.2, x.2.2))
    have hLsub : ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
      have : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ L := by dsimp only [L]; omega
      nlinarith
    have hc := comp_time_bound _ (tmNatMulMod M) x hp1 hm
    simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L] at hLsq hLsub ⊢
    nlinarith
  have hF := tmProj4_1_timeOf_le x
  dsimp only [tmPowModNewAcc]
  refine le_trans (cond_time_bound _ _ _ x hTest
    (tBranch := 32 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) + 1450000000 * L ^ 2 + 1450000000)
    (by split_ifs <;> dsimp only [L] at * <;> nlinarith)) ?_
  split_ifs <;> simp only [nat4Enc_length] <;> dsimp only [L] at * <;> nlinarith

private lemma tmPowModNewAcc_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNewAcc M).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        24000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        24000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmulL := natEnc_length_mul_le x.1.1 x.1.2
  have hmodL := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hTest : (TM2Spec.comp tmProj4_3 tmNatMod2).spaceOf x ≤ 60 * L + 80 := by
    have hc := comp_space_bound tmProj4_3 tmNatMod2 x (tmProj4_3_spaceOf_le x) (tmNatMod2_spaceOf_le x.2.1)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hT : (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmNatMulMod M)).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm + 23500 * L + 23500 := by
    have hp2 := pair_space_bound tmProj4_2 tmProj4_4 x (tmProj4_2_spaceOf_le x) (tmProj4_4_spaceOf_le x)
    have hp1 := pair_space_bound tmProj4_1 _ x (tmProj4_1_spaceOf_le x) hp2
    have hm := tmNatMulMod_spaceOf_le M (x.1.1, (x.1.2, x.2.2))
    have hc := comp_space_bound _ (tmNatMulMod M) x hp1 hm
    simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L] at *
    omega
  have hF := tmProj4_1_spaceOf_le x
  dsimp only [tmPowModNewAcc]
  refine le_trans (cond_space_bound _ _ _ x hTest
    (sBranch := M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm + 23500 * L + 23500)
    (by split_ifs <;> dsimp only [L] at * <;> omega)) ?_
  split_ifs <;> simp only [nat4Enc_length] <;> dsimp only [L] at * <;> omega

private noncomputable def tmPowModNewBase
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc natEnc (fun x => (x.1.2 * x.1.2) % x.2.2) :=
  TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmNatMulMod M)

private lemma tmPowModNewBase_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNewBase M).timeOf x ≤
      32 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        6000000000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        6000000000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmulL := natEnc_length_mul_le x.1.2 x.1.2
  have hmodL := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hp2 := pair_time_bound tmProj4_2 tmProj4_4 x (tmProj4_2_timeOf_le x) (tmProj4_4_timeOf_le x)
  have hp1 := pair_time_bound tmProj4_2 _ x (tmProj4_2_timeOf_le x) hp2
  have hm := tmNatMulMod_timeOf_le M (x.1.2, (x.1.2, x.2.2))
  have hLsub : ((natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have : (natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ 2 * L := by dsimp only [L]; omega
    nlinarith
  dsimp only [tmPowModNewBase]
  have hc := comp_time_bound _ (tmNatMulMod M) x hp1 hm
  simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length] at hc
  dsimp only [L] at hLsq hLsub ⊢
  nlinarith

private lemma tmPowModNewBase_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNewBase M).spaceOf x ≤
      M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        47000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        47000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmulL := natEnc_length_mul_le x.1.2 x.1.2
  have hmodL := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hp2 := pair_space_bound tmProj4_2 tmProj4_4 x (tmProj4_2_spaceOf_le x) (tmProj4_4_spaceOf_le x)
  have hp1 := pair_space_bound tmProj4_2 _ x (tmProj4_2_spaceOf_le x) hp2
  have hm := tmNatMulMod_spaceOf_le M (x.1.2, (x.1.2, x.2.2))
  dsimp only [tmPowModNewBase]
  have hc := comp_space_bound _ (tmNatMulMod M) x hp1 hm
  simp only [nat4Enc_length, nat3Enc_length, nat2Enc_length] at hc
  dsimp only [L] at *
  omega

private noncomputable def tmPowModNext
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc)
      (fun x => .inl
        ((if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1,
          (x.1.2 * x.1.2) % x.2.2),
         (x.2.1 / 2, x.2.2))) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.pair (tmPowModNewAcc M) (tmPowModNewBase M))
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4))
    (tmInl nat4Enc natEnc)

private lemma tmPowModNext_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNext M).timeOf x ≤
      512 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        256 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        75000000000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        75000000000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmul1 := natEnc_length_mul_le x.1.1 x.1.2
  have hmod1 := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hmul2 := natEnc_length_mul_le x.1.2 x.1.2
  have hmod2 := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hdiv := natEnc_length_div_le x.2.1 2
  have haccL : (natEnc (if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] <;> omega
  have hpLeft := pair_time_bound (tmPowModNewAcc M) (tmPowModNewBase M) x
    (tmPowModNewAcc_timeOf_le M x) (tmPowModNewBase_timeOf_le M x)
  have hsh : (TM2Spec.comp tmProj4_3 tmNatShiftR1).timeOf x ≤ 200 * L + 300 := by
    have hc := comp_time_bound tmProj4_3 tmNatShiftR1 x (tmProj4_3_timeOf_le x) (tmNatShiftR1_timeOf_le x.2.1)
    simp only [nat4Enc_length] at hc; dsimp only [L]; omega
  have hpRight : (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4).timeOf x ≤ 600 * L + 900 := by
    have hp := pair_time_bound _ tmProj4_4 x hsh (tmProj4_4_timeOf_le x)
    simp only [nat4Enc_length] at hp; dsimp only [L]; omega
  have hpAll := pair_time_bound _ _ x hpLeft hpRight
  dsimp only [tmPowModNext]
  have hc := comp_time_bound _ (tmInl nat4Enc natEnc) x hpAll (tmInl_timeOf_le nat4Enc natEnc _)
  simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  dsimp only [L] at hLsq haccL hc ⊢
  omega

private lemma tmPowModNext_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModNext M).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        75000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        75000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmul1 := natEnc_length_mul_le x.1.1 x.1.2
  have hmod1 := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hmul2 := natEnc_length_mul_le x.1.2 x.1.2
  have hmod2 := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hdiv := natEnc_length_div_le x.2.1 2
  have haccL : (natEnc (if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] <;> omega
  have hpLeft := pair_space_bound (tmPowModNewAcc M) (tmPowModNewBase M) x
    (tmPowModNewAcc_spaceOf_le M x) (tmPowModNewBase_spaceOf_le M x)
  have hsh : (TM2Spec.comp tmProj4_3 tmNatShiftR1).spaceOf x ≤ 60 * L + 80 := by
    have hc := comp_space_bound tmProj4_3 tmNatShiftR1 x (tmProj4_3_spaceOf_le x) (tmNatShiftR1_spaceOf_le x.2.1)
    simp only [nat4Enc_length] at hc; dsimp only [L]; omega
  have hpRight : (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4).spaceOf x ≤ 150 * L + 200 := by
    have hp := pair_space_bound _ tmProj4_4 x hsh (tmProj4_4_spaceOf_le x)
    simp only [nat4Enc_length] at hp; dsimp only [L]; omega
  have hpAll := pair_space_bound _ _ x hpLeft hpRight
  dsimp only [tmPowModNext]
  have hc := comp_space_bound _ (tmInl nat4Enc natEnc) x hpAll (tmInl_spaceOf_le nat4Enc natEnc _)
  simp only [nat4Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc
  dsimp only [L] at haccL hc ⊢
  omega

private noncomputable def tmPowModStep
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) powModStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp tmProj4_4 tmNatIsZero)
    (TM2Spec.comp (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc))
    (TM2Spec.cond
      (TM2Spec.comp tmProj4_3 tmNatIsZero)
      (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))
      (tmPowModNext M))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPowModStep_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModStep M).timeOf x ≤
      2048 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        1024 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        320000000000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        320000000000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmul1 := natEnc_length_mul_le x.1.1 x.1.2
  have hmod1 := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hmul2 := natEnc_length_mul_le x.1.2 x.1.2
  have hmod2 := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hdiv := natEnc_length_div_le x.2.1 2
  have haccL : (natEnc (if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] <;> omega
  have hTestM : (TM2Spec.comp tmProj4_4 tmNatIsZero).timeOf x ≤ 500 * L + 600 := by
    have hc := comp_time_bound tmProj4_4 tmNatIsZero x (tmProj4_4_timeOf_le x) (tmNatIsZero_timeOf_le x.2.2)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hZero : (TM2Spec.comp (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc)).timeOf x ≤ 40 * L + 80 := by
    have hc := comp_time_bound (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc) x
      le_rfl (tmInr_timeOf_le nat4Enc natEnc 0)
    simp only [tm2Spec_const_timeOf, nat4Enc_length, natEnc_length_zero, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hTestE : (TM2Spec.comp tmProj4_3 tmNatIsZero).timeOf x ≤ 500 * L + 600 := by
    have hc := comp_time_bound tmProj4_3 tmNatIsZero x (tmProj4_3_timeOf_le x) (tmNatIsZero_timeOf_le x.2.1)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hDone : (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).timeOf x ≤ 300 * L + 400 := by
    have hc := comp_time_bound tmProj4_1 (tmInr nat4Enc natEnc) x
      (tmProj4_1_timeOf_le x) (tmInr_timeOf_le nat4Enc natEnc x.1.1)
    simp only [nat4Enc_length, sumBitEnc, List.length_cons] at hc; dsimp only [L]; omega
  have hNext : (tmPowModNext M).timeOf x ≤
      512 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        256 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        75000000000 * L ^ 2 + 75000000000 := tmPowModNext_timeOf_le M x
  have hinner : (TM2Spec.cond
      (TM2Spec.comp tmProj4_3 tmNatIsZero)
      (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))
      (tmPowModNext M)).timeOf x ≤
      1024 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        512 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        155000000000 * L ^ 2 + 155000000000 := by
    refine le_trans (cond_time_bound _ _ _ x hTestE
      (tBranch := 512 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
        256 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
        75000000000 * L ^ 2 + 75000000000)
      (by split_ifs <;> omega)) ?_
    have hOut : (sumBitEnc nat4Enc natEnc
        (if decide (x.2.1 = 0) = true then Sum.inr x.1.1
         else Sum.inl ((if decide (x.2.1 % 2 = 1) = true then x.1.1 * x.1.2 % x.2.2 else x.1.1,
           x.1.2 * x.1.2 % x.2.2), (x.2.1 / 2, x.2.2)))).length ≤ 12 * L + 10 := by
      by_cases he : x.2.1 = 0
      · simp only [he, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
        dsimp only [L]; omega
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons, nat4Enc_length]
        dsimp only [L] at haccL ⊢; omega
    have hIn : (nat4Enc x).length ≤ 4 * L + 8 := by simp only [nat4Enc_length]; dsimp only [L]; omega
    omega
  dsimp only [tmPowModStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ x hTestM
    (tBranch := 1024 * M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) +
      512 * M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) +
      155000000000 * L ^ 2 + 155000000000)
    (by split_ifs <;> omega)) ?_
  have hOut : (sumBitEnc nat4Enc natEnc
      (if decide (x.2.2 = 0) = true then Sum.inr 0
       else if decide (x.2.1 = 0) = true then Sum.inr x.1.1
       else Sum.inl ((if decide (x.2.1 % 2 = 1) = true then x.1.1 * x.1.2 % x.2.2 else x.1.1,
         x.1.2 * x.1.2 % x.2.2), (x.2.1 / 2, x.2.2)))).length ≤ 12 * L + 10 := by
    by_cases hm : x.2.2 = 0
    · simp only [hm, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, natEnc_length_zero]
      dsimp only [L]; omega
    · by_cases he : x.2.1 = 0
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, he, decide_true, sumBitEnc, List.length_cons]
        dsimp only [L]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, he, sumBitEnc, List.length_cons, nat4Enc_length]
        dsimp only [L] at haccL ⊢; omega
  have hIn : (nat4Enc x).length ≤ 4 * L + 8 := by simp only [nat4Enc_length]; dsimp only [L]; omega
  dsimp only [L] at hLsq hTestM hinner hIn hOut ⊢
  omega

private lemma tmPowModStep_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tmPowModStep M).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        76000 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        76000 := by
  let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmul1 := natEnc_length_mul_le x.1.1 x.1.2
  have hmod1 := natEnc_length_mod_le (x.1.1 * x.1.2) x.2.2
  have hmul2 := natEnc_length_mul_le x.1.2 x.1.2
  have hmod2 := natEnc_length_mod_le (x.1.2 * x.1.2) x.2.2
  have hdiv := natEnc_length_div_le x.2.1 2
  have haccL : (natEnc (if decide (x.2.1 % 2 = 1) then (x.1.1 * x.1.2) % x.2.2 else x.1.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] <;> omega
  have hTestM : (TM2Spec.comp tmProj4_4 tmNatIsZero).spaceOf x ≤ 80 * L + 100 := by
    have hc := comp_space_bound tmProj4_4 tmNatIsZero x (tmProj4_4_spaceOf_le x) (tmNatIsZero_spaceOf_le x.2.2)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hZero : (TM2Spec.comp (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc)).spaceOf x ≤ 30 * L + 40 := by
    have hc := comp_space_bound (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc) x
      le_rfl (tmInr_spaceOf_le nat4Enc natEnc 0)
    simp only [tm2Spec_const_spaceOf, nat4Enc_length, natEnc_length_zero, sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hTestE : (TM2Spec.comp tmProj4_3 tmNatIsZero).spaceOf x ≤ 80 * L + 100 := by
    have hc := comp_space_bound tmProj4_3 tmNatIsZero x (tmProj4_3_spaceOf_le x) (tmNatIsZero_spaceOf_le x.2.1)
    simp only [nat4Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L]; omega
  have hDone : (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).spaceOf x ≤ 80 * L + 100 := by
    have hc := comp_space_bound tmProj4_1 (tmInr nat4Enc natEnc) x
      (tmProj4_1_spaceOf_le x) (tmInr_spaceOf_le nat4Enc natEnc x.1.1)
    simp only [nat4Enc_length, sumBitEnc, List.length_cons] at hc; dsimp only [L]; omega
  have hNext : (tmPowModNext M).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        75000 * L + 75000 := tmPowModNext_spaceOf_le M x
  have hinner : (TM2Spec.cond
      (TM2Spec.comp tmProj4_3 tmNatIsZero)
      (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))
      (tmPowModNext M)).spaceOf x ≤
      M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        75500 * L + 75500 := by
    refine le_trans (cond_space_bound _ _ _ x hTestE
      (sBranch := M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
        75000 * L + 75000)
      (by split_ifs <;> omega)) ?_
    have hOut : (sumBitEnc nat4Enc natEnc
        (if decide (x.2.1 = 0) = true then Sum.inr x.1.1
         else Sum.inl ((if decide (x.2.1 % 2 = 1) = true then x.1.1 * x.1.2 % x.2.2 else x.1.1,
           x.1.2 * x.1.2 % x.2.2), (x.2.1 / 2, x.2.2)))).length ≤ 12 * L + 10 := by
      by_cases he : x.2.1 = 0
      · simp only [he, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
        dsimp only [L]; omega
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons, nat4Enc_length]
        dsimp only [L] at haccL ⊢; omega
    have hIn : (nat4Enc x).length ≤ 4 * L + 8 := by simp only [nat4Enc_length]; dsimp only [L]; omega
    omega
  dsimp only [tmPowModStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ x hTestM
    (sBranch := M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) * maxPushCount M.tm +
      M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) * maxPushCount M.tm +
      75500 * L + 75500)
    (by split_ifs <;> omega)) ?_
  have hOut : (sumBitEnc nat4Enc natEnc
      (if decide (x.2.2 = 0) = true then Sum.inr 0
       else if decide (x.2.1 = 0) = true then Sum.inr x.1.1
       else Sum.inl ((if decide (x.2.1 % 2 = 1) = true then x.1.1 * x.1.2 % x.2.2 else x.1.1,
         x.1.2 * x.1.2 % x.2.2), (x.2.1 / 2, x.2.2)))).length ≤ 12 * L + 10 := by
    by_cases hm : x.2.2 = 0
    · simp only [hm, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, natEnc_length_zero]
      dsimp only [L]; omega
    · by_cases he : x.2.1 = 0
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, he, decide_true, sumBitEnc, List.length_cons]
        dsimp only [L]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, he, sumBitEnc, List.length_cons, nat4Enc_length]
        dsimp only [L] at haccL ⊢; omega
  have hIn : (nat4Enc x).length ≤ 4 * L + 8 := by simp only [nat4Enc_length]; dsimp only [L]; omega
  dsimp only [L] at hTestM hinner hIn hOut ⊢
  omega

private noncomputable def tmPowModLoop
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc natEnc (fun x => powModLoopFn x.1.1 x.1.2 x.2.1 x.2.2) :=
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    3 * B x + (natEnc x.2.1).length + 1
  tmLoopBounded (fun x => powModLoopFn x.1.1 x.1.2 x.2.1 x.2.2) (tmPowModStep M)
    (fun x => ((natEnc x.2.1).length + 1) *
      (14000 * mulTimeBound M (2 * B x) + 1400000000000 * W x ^ 2 + 1400000000000))
    (fun x => 2 * mulTimeBound M (2 * B x) * maxPushCount M.tm + 80000 * W x + 80000)
    (fun x0 => by
      set B0 := B x0
      set W0 := W x0
      let I : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun y =>
        y.2.2 = x0.2.2 ∧
        (natEnc y.1.1).length ≤ B0 ∧
        (natEnc y.1.2).length ≤ B0 ∧
        (natEnc y.2.1).length ≤ (natEnc x0.2.1).length
      let Φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun y => (natEnc y.2.1).length
      refine loopTrace_of_measure I Φ (fun y => powModLoopFn y.1.1 y.1.2 y.2.1 y.2.2)
        (14000 * mulTimeBound M (2 * B0) + 1400000000000 * W0 ^ 2 + 1400000000000)
        (2 * mulTimeBound M (2 * B0) * maxPushCount M.tm + 80000 * W0 + 80000)
        (fun y hy => by
          rcases hy with ⟨hym, hy1, hy2, hye⟩
          have hymL : (natEnc y.2.2).length ≤ B0 := by rw [hym]; exact le_max_right _ _
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ W0 := by
            dsimp only [W0, W, B0]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hWsq : W0 ≤ W0 ^ 2 := by nlinarith
          have hyLsq : ((natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1) ^ 2 ≤ W0 ^ 2 := by
            nlinarith
          have hM1 : M.time ((natEnc y.1.1).length + (natEnc y.1.2).length) ≤ mulTimeBound M (2 * B0) :=
            le_mulTimeBound M (by omega)
          have hM2 : M.time ((natEnc y.1.2).length + (natEnc y.1.2).length) ≤ mulTimeBound M (2 * B0) :=
            le_mulTimeBound M (by omega)
          have hM1s : M.time ((natEnc y.1.1).length + (natEnc y.1.2).length) * maxPushCount M.tm ≤
              mulTimeBound M (2 * B0) * maxPushCount M.tm := Nat.mul_le_mul_right _ hM1
          have hM2s : M.time ((natEnc y.1.2).length + (natEnc y.1.2).length) * maxPushCount M.tm ≤
              mulTimeBound M (2 * B0) * maxPushCount M.tm := Nat.mul_le_mul_right _ hM2
          have hstT_le : (tmPowModStep M).timeOf y ≤
              6000 * mulTimeBound M (2 * B0) + 600000000000 * W0 ^ 2 + 600000000000 := by
            have hstT := tmPowModStep_timeOf_le M y
            have hsqM := Nat.mul_le_mul_left 600000000000 hyLsq
            have hm1M := Nat.mul_le_mul_left 3000 hM1
            have hm2M := Nat.mul_le_mul_left 3000 hM2
            linarith only [hstT, hsqM, hm1M, hm2M]
          have hstS_le : (tmPowModStep M).spaceOf y ≤
              2 * mulTimeBound M (2 * B0) * maxPushCount M.tm + 76000 * W0 + 76000 := by
            have hstS := tmPowModStep_spaceOf_le M y
            have h2ms : 2 * mulTimeBound M (2 * B0) * maxPushCount M.tm =
                2 * (mulTimeBound M (2 * B0) * maxPushCount M.tm) := Nat.mul_assoc _ _ _
            have hwM := Nat.mul_le_mul_left 76000 hyL
            linarith only [hstS, hM1s, hM2s, h2ms, hwM]
          have hmul1 := natEnc_length_mul_le y.1.1 y.1.2
          have hmod1 := natEnc_length_mod_le (y.1.1 * y.1.2) y.2.2
          have hmul2 := natEnc_length_mul_le y.1.2 y.1.2
          have hmod2 := natEnc_length_mod_le (y.1.2 * y.1.2) y.2.2
          have hdiv := natEnc_length_div_le y.2.1 2
          have hInL : (nat4Enc y).length ≤ 4 * W0 + 8 := by simp only [nat4Enc_length]; omega
          have hOutL : (sumBitEnc nat4Enc natEnc (powModStepFn y)).length ≤ 12 * W0 + 10 := by
            dsimp only [powModStepFn]
            by_cases hm0 : y.2.2 = 0
            · simp only [hm0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, natEnc_length_zero]; omega
            · by_cases he0 : y.2.1 = 0
              · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, he0, decide_true,
                  sumBitEnc, List.length_cons]; omega
              · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, he0,
                  sumBitEnc, List.length_cons, nat4Enc_length]
                by_cases hodd : y.2.1 % 2 = 1
                · simp only [hodd, decide_true, ↓reduceIte]; omega
                · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨?_, ?_, ?_⟩
          · cases hp : powModStepFn y <;> rw [hp] at hOutL <;> simp only [sumBitEnc, List.length_cons] at hOutL ⊢ <;> omega
          · cases hp : powModStepFn y <;> rw [hp] at hOutL <;> simp only [sumBitEnc, List.length_cons] at hOutL ⊢ <;> omega
          · dsimp only [powModStepFn]
            by_cases hm0 : y.2.2 = 0
            · simp only [hm0, decide_true, ↓reduceIte]
              rw [powModLoopFn_eq]; simp only [↓reduceIte]
            · by_cases he0 : y.2.1 = 0
              · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, he0, decide_true]
                rw [powModLoopFn_eq]; simp only [hm0, ↓reduceIte]
              · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, he0]
                have hmod1r := natEnc_length_mod_le_right (a := y.1.1 * y.1.2) hm0
                have hmod2r := natEnc_length_mod_le_right (a := y.1.2 * y.1.2) hm0
                have hdiv_lt : (natEnc (y.2.1 / 2)).length < (natEnc y.2.1).length := by
                  have hlen := natEnc_cons_div_mod he0
                  have := congrArg List.length hlen
                  simp only [List.length_cons] at this
                  omega
                dsimp only [I, Φ]
                refine ⟨⟨hym, ?_, by omega, by omega⟩, ?_, hdiv_lt⟩
                · by_cases hodd : y.2.1 % 2 = 1
                  · simp only [hodd, decide_true, ↓reduceIte]; omega
                  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
                · conv_rhs => rw [powModLoopFn_eq]
                  simp only [hm0, he0, ↓reduceIte]
                  by_cases hodd : y.2.1 % 2 = 1
                  · simp only [hodd, decide_true, ↓reduceIte]
                  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte])
        x0 ⟨rfl, le_trans (le_max_left _ _) (le_max_left _ _),
          le_trans (le_max_right _ _) (le_max_left _ _), le_rfl⟩)

private noncomputable def tmPowModPos
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc natEnc (fun p => powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmNatMod)
        (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod))
      (TM2Spec.pair tmProj3_2 tmProj3_3))
    (tmPowModLoop M)

private lemma tmPowModPos_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (ℕ × ℕ)) (hm : p.2.2 ≠ 0) :
    (tmPowModPos M).timeOf p ≤
      40000 * (((natEnc p.2.1).length + 1) * mulTimeBound M (2 * (natEnc p.2.2).length)) +
        40000000000000 * (((natEnc p.2.1).length + 1) *
          ((natEnc p.2.2).length + (natEnc p.2.1).length + 1) ^ 2) +
        40000000000000 * ((natEnc p.2.1).length + 1) +
        30000000000 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 +
        30000000000 := by
  let a := (natEnc p.1).length
  let e := (natEnc p.2.1).length
  let m := (natEnc p.2.2).length
  let L := a + e + m + 1
  let K := m + e + 1
  have h1m : (natEnc (1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := 1) hm
  have ham : (natEnc (p.1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := p.1) hm
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hInit1 : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmNatMod).timeOf p ≤
      2500000000 * L ^ 2 + 2500000000 := by
    have hp := pair_time_bound (TM2Spec.const nat3Enc natEnc 1) tmProj3_3 p le_rfl (tmProj3_3_timeOf_le p)
    have hm' := tmNatMod_timeOf_le (1, p.2.2)
    dsimp only at hm'; rw [natEnc_length_one] at hm'
    have hsq : (1 + (natEnc p.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
      have : 1 + (natEnc p.2.2).length + 1 ≤ 2 * L := by dsimp only [L, m]; omega
      nlinarith
    have hc := comp_time_bound _ tmNatMod p hp hm'
    simp only [tm2Spec_const_timeOf, nat3Enc_length, nat2Enc_length, natEnc_length_one] at hc
    dsimp only [L, a, e, m] at hLsq hsq h1m hc ⊢
    omega
  have hInit2 : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod).timeOf p ≤
      650000000 * L ^ 2 + 650000000 := by
    have hp := pair_time_bound tmProj3_1 tmProj3_3 p (tmProj3_1_timeOf_le p) (tmProj3_3_timeOf_le p)
    have hm' := tmNatMod_timeOf_le (p.1, p.2.2)
    dsimp only at hm'
    have hsq : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
      have : (natEnc p.1).length + (natEnc p.2.2).length + 1 ≤ L := by dsimp only [L, a, m]; omega
      nlinarith
    have hc := comp_time_bound _ tmNatMod p hp hm'
    simp only [nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L, a, e, m] at hLsq hsq ham hc ⊢
    omega
  have hInit : (TM2Spec.pair
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmNatMod)
        (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod))
      (TM2Spec.pair tmProj3_2 tmProj3_3)).timeOf p ≤
      14000000000 * L ^ 2 + 14000000000 := by
    have hpL := pair_time_bound _ _ p hInit1 hInit2
    have hpR := pair_time_bound tmProj3_2 tmProj3_3 p (tmProj3_2_timeOf_le p) (tmProj3_3_timeOf_le p)
    have hpAll := pair_time_bound _ _ p hpL hpR
    simp only [nat3Enc_length, nat2Enc_length] at hpAll
    dsimp only [L, a, e, m] at hLsq h1m ham hpAll ⊢
    omega
  have hB : max (max (natEnc (1 % p.2.2)).length (natEnc (p.1 % p.2.2)).length) (natEnc p.2.2).length = m := by
    dsimp only [m] at h1m ham ⊢; omega
  have hresL : (natEnc (powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2)).length ≤ m := by
    have := powModLoopFn_length_le (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2
    dsimp only [m] at h1m ⊢; omega
  have hLoop : (tmPowModLoop M).timeOf ((1 % p.2.2, p.1 % p.2.2), (p.2.1, p.2.2)) ≤
      16000 * ((e + 1) * mulTimeBound M (2 * m)) +
        14000000000000 * ((e + 1) * K ^ 2) + 14000000000000 * (e + 1) := by
    dsimp only [tmPowModLoop]
    rw [tmLoopBounded_timeOf]
    rw [hB]
    simp only [nat4Enc_length]
    have hW : (3 * m + e + 1) ^ 2 ≤ 9 * K ^ 2 := by
      have : 3 * m + e + 1 ≤ 3 * K := by dsimp only [K, m, e]; omega
      nlinarith
    have hmul : (e + 1) * (14000 * mulTimeBound M (2 * m) + 1400000000000 * (3 * m + e + 1) ^ 2 + 1400000000000) ≤
        14000 * ((e + 1) * mulTimeBound M (2 * m)) + 12600000000000 * ((e + 1) * K ^ 2) + 1400000000000 * (e + 1) := by
      have hsub : 14000 * mulTimeBound M (2 * m) + 1400000000000 * (3 * m + e + 1) ^ 2 + 1400000000000 ≤
          14000 * mulTimeBound M (2 * m) + 12600000000000 * K ^ 2 + 1400000000000 := by omega
      have h1 := Nat.mul_le_mul_left (e + 1) hsub
      have h2 : (e + 1) * (14000 * mulTimeBound M (2 * m) + 12600000000000 * K ^ 2 + 1400000000000) =
          14000 * ((e + 1) * mulTimeBound M (2 * m)) + 12600000000000 * ((e + 1) * K ^ 2) + 1400000000000 * (e + 1) := by ring
      omega
    have hlin : 4 * (4 * (natEnc (1 % p.2.2)).length + 2 * (natEnc (p.1 % p.2.2)).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8) +
        4 * (natEnc (powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2)).length + 14 ≤
        100 * ((e + 1) * K ^ 2) + 100 * (e + 1) := by
      have hK_le : K ≤ (e + 1) * K ^ 2 := by nlinarith
      dsimp only [K, m, e] at h1m ham hresL hKsq hK_le ⊢
      omega
    dsimp only [K, e, m] at hmul hlin ⊢
    omega
  dsimp only [tmPowModPos]
  have hc := comp_time_bound _ (tmPowModLoop M) p hInit hLoop
  simp only [nat4Enc_length, nat3Enc_length] at hc
  dsimp only [L, K, a, e, m] at hLsq hKsq h1m ham hresL hc ⊢
  omega

private lemma tmPowModPos_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (ℕ × ℕ)) (hm : p.2.2 ≠ 0) :
    (tmPowModPos M).spaceOf p ≤
      2 * (mulTimeBound M (2 * (natEnc p.2.2).length) * maxPushCount M.tm) +
        300000 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) +
        450000 := by
  let a := (natEnc p.1).length
  let e := (natEnc p.2.1).length
  let m := (natEnc p.2.2).length
  let L := a + e + m + 1
  have h1m : (natEnc (1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := 1) hm
  have ham : (natEnc (p.1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := p.1) hm
  have hInit1 : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmNatMod).spaceOf p ≤
      23000 * L + 70000 := by
    have hp := pair_space_bound (TM2Spec.const nat3Enc natEnc 1) tmProj3_3 p le_rfl (tmProj3_3_spaceOf_le p)
    have hm' := tmNatMod_spaceOf_le (1, p.2.2)
    dsimp only at hm'; rw [natEnc_length_one] at hm'
    have hc := comp_space_bound _ tmNatMod p hp hm'
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, nat2Enc_length, natEnc_length_one] at hc
    dsimp only [L, a, e, m] at h1m hc ⊢; omega
  have hInit2 : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod).spaceOf p ≤
      23000 * L + 30000 := by
    have hp := pair_space_bound tmProj3_1 tmProj3_3 p (tmProj3_1_spaceOf_le p) (tmProj3_3_spaceOf_le p)
    have hm' := tmNatMod_spaceOf_le (p.1, p.2.2)
    dsimp only at hm'
    have hc := comp_space_bound _ tmNatMod p hp hm'
    simp only [nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L, a, e, m] at ham hc ⊢; omega
  have hInit : (TM2Spec.pair
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmNatMod)
        (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod))
      (TM2Spec.pair tmProj3_2 tmProj3_3)).spaceOf p ≤
      47000 * L + 110000 := by
    have hpL := pair_space_bound _ _ p hInit1 hInit2
    have hpR := pair_space_bound tmProj3_2 tmProj3_3 p (tmProj3_2_spaceOf_le p) (tmProj3_3_spaceOf_le p)
    have hpAll := pair_space_bound _ _ p hpL hpR
    simp only [nat3Enc_length, nat2Enc_length] at hpAll
    dsimp only [L, a, e, m] at h1m ham hpAll ⊢; omega
  have hB : max (max (natEnc (1 % p.2.2)).length (natEnc (p.1 % p.2.2)).length) (natEnc p.2.2).length = m := by
    dsimp only [m] at h1m ham ⊢; omega
  have hresL : (natEnc (powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2)).length ≤ m := by
    have := powModLoopFn_length_le (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2
    dsimp only [m] at h1m ⊢; omega
  have hLoop : (tmPowModLoop M).spaceOf ((1 % p.2.2, p.1 % p.2.2), (p.2.1, p.2.2)) ≤
      2 * (mulTimeBound M (2 * m) * maxPushCount M.tm) + 245000 * L + 245000 := by
    dsimp only [tmPowModLoop]
    rw [tmLoopBounded_spaceOf, hB]
    have h2m : 2 * mulTimeBound M (2 * m) * maxPushCount M.tm =
        2 * (mulTimeBound M (2 * m) * maxPushCount M.tm) := Nat.mul_assoc _ _ _
    simp only [nat4Enc_length]
    dsimp only [L, a, e, m] at h1m ham hresL h2m ⊢; omega
  dsimp only [tmPowModPos]
  have hc := comp_space_bound _ (tmPowModLoop M) p hInit hLoop
  simp only [nat4Enc_length, nat3Enc_length] at hc
  dsimp only [L, a, e, m] at h1m ham hresL hc ⊢
  omega

/-- Modular exponentiation `(a, (e, m)) ↦ natPowMod a e m` (`= a ^ e % m` when `m ≠ 0`, `0` when
`m = 0`), via repeated squaring using `tmNatMul M` and `tmNatMod`. -/
noncomputable def tmNatPowMod
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc natEnc (fun p => natPowMod p.1 p.2.1 p.2.2) :=
  let mFull := TM2Spec.cond
    (TM2Spec.comp tmProj3_3 tmNatIsZero)
    (TM2Spec.const nat3Enc natEnc 0)
    (tmPowModPos M)
  mFull.weaken powMod_pipeline_eq mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNatPowMod_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (ℕ × ℕ)) :
    (tmNatPowMod M).timeOf p ≤
      100000 * (((natEnc p.2.1).length + 1) * mulTimeBound M (2 * (natEnc p.2.2).length)) +
        100000000000000 * (((natEnc p.2.1).length + 1) *
          ((natEnc p.2.2).length + (natEnc p.2.1).length + 1) ^ 2) +
        100000000000000 * ((natEnc p.2.1).length + 1) +
        70000000000 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 +
        70000000000 := by
  let a := (natEnc p.1).length
  let e := (natEnc p.2.1).length
  let m := (natEnc p.2.2).length
  let L := a + e + m + 1
  let K := m + e + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hTest : (TM2Spec.comp tmProj3_3 tmNatIsZero).timeOf p ≤ 300 * L + 400 := by
    have hc := comp_time_bound tmProj3_3 tmNatIsZero p (tmProj3_3_timeOf_le p) (tmNatIsZero_timeOf_le p.2.2)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L, a, e, m]; omega
  have hZero : (TM2Spec.const nat3Enc natEnc 0).timeOf p ≤ 20 * L + 20 := by
    rw [tm2Spec_const_timeOf]; simp only [nat3Enc_length]; dsimp only [L, a, e, m]; omega
  dsimp only [tmNatPowMod, TM2Spec.weaken]
  let TB := 40000 * ((e + 1) * mulTimeBound M (2 * m)) +
    40000000000000 * ((e + 1) * K ^ 2) + 40000000000000 * (e + 1) +
    30000000000 * L ^ 2 + 30000000000
  refine le_trans (cond_time_bound _ _ _ p hTest (tBranch := TB) (by
    by_cases hm : p.2.2 = 0
    · have hdec : decide (p.2.2 = 0) = true := decide_eq_true hm
      simp only [hdec, ↓reduceIte]
      dsimp only [TB]; omega
    · have hdec : decide (p.2.2 = 0) = false := decide_eq_false hm
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      exact tmPowModPos_timeOf_le M p hm)) ?_
  have hIn : (nat3Enc p).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L, a, e, m]; omega
  have hOut : (natEnc (if decide (p.2.2 = 0) = true then 0
      else powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2)).length ≤ m := by
    by_cases hm : p.2.2 = 0
    · have hdec : decide (p.2.2 = 0) = true := decide_eq_true hm
      simp only [hdec, ↓reduceIte, natEnc_length_zero]; omega
    · have hdec : decide (p.2.2 = 0) = false := decide_eq_false hm
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have h1m : (natEnc (1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := 1) hm
      have := powModLoopFn_length_le (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2
      dsimp only [m] at h1m ⊢; omega
  have hmL : m ≤ L := by dsimp only [L]; omega
  dsimp only [TB, L, K, a, e, m] at hLsq hIn hOut hmL ⊢
  omega

lemma tmNatPowMod_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (ℕ × ℕ)) :
    (tmNatPowMod M).spaceOf p ≤
      2 * (mulTimeBound M (2 * (natEnc p.2.2).length) * maxPushCount M.tm) +
        310000 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) +
        470000 := by
  let a := (natEnc p.1).length
  let e := (natEnc p.2.1).length
  let m := (natEnc p.2.2).length
  let L := a + e + m + 1
  have hTest : (TM2Spec.comp tmProj3_3 tmNatIsZero).spaceOf p ≤ 80 * L + 100 := by
    have hc := comp_space_bound tmProj3_3 tmNatIsZero p (tmProj3_3_spaceOf_le p) (tmNatIsZero_spaceOf_le p.2.2)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; dsimp only [L, a, e, m]; omega
  have hZero : (TM2Spec.const nat3Enc natEnc 0).spaceOf p ≤ 10 * L + 10 := by
    rw [tm2Spec_const_spaceOf]; simp only [nat3Enc_length, natEnc_length_zero]; dsimp only [L, a, e, m]; omega
  dsimp only [tmNatPowMod, TM2Spec.weaken]
  let SB := 2 * (mulTimeBound M (2 * m) * maxPushCount M.tm) + 300000 * L + 450000
  refine le_trans (cond_space_bound _ _ _ p hTest (sBranch := SB) (by
    by_cases hm : p.2.2 = 0
    · have hdec : decide (p.2.2 = 0) = true := decide_eq_true hm
      simp only [hdec, ↓reduceIte]
      dsimp only [SB]; omega
    · have hdec : decide (p.2.2 = 0) = false := decide_eq_false hm
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      exact tmPowModPos_spaceOf_le M p hm)) ?_
  have hIn : (nat3Enc p).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L, a, e, m]; omega
  have hOut : (natEnc (if decide (p.2.2 = 0) = true then 0
      else powModLoopFn (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2)).length ≤ m := by
    by_cases hm : p.2.2 = 0
    · have hdec : decide (p.2.2 = 0) = true := decide_eq_true hm
      simp only [hdec, ↓reduceIte, natEnc_length_zero]; omega
    · have hdec : decide (p.2.2 = 0) = false := decide_eq_false hm
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have h1m : (natEnc (1 % p.2.2)).length ≤ m := natEnc_length_mod_le_right (a := 1) hm
      have := powModLoopFn_length_le (1 % p.2.2) (p.1 % p.2.2) p.2.1 p.2.2
      dsimp only [m] at h1m ⊢; omega
  have hmL : m ≤ L := by dsimp only [L]; omega
  dsimp only [SB, L, a, e, m] at hIn hOut hmL ⊢
  omega

end PrimeDirichletTM2.TM2.TapeSubroutines
