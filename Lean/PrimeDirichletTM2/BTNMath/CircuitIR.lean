import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import PrimeDirichletTM2.Model.BTNModel
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# Universal Flat Circuit IR (`CircuitDesc`) and Compilation to `Model.ConcreteBTN`

This module defines the universal flat Boolean tensor circuit intermediate representation
`CircuitDesc` (comprising `GateKind`, `GateSpec`, and `CircuitDesc`) together with:

1. **Binary word encodings** (`bitsToNatList`, `bitsToNat`, `natToBits`) and round-trip lemmas.
2. **Universal gate library** (`GateKind` and `evalGate`):
   - `constBit`, `constZero`, `eq2`, `eq3`, `fullAdder`, `orderStep`,
   - `linearModEq` (all FFT evaluation/interpolation linear congruences mod `p`),
   - `mulModEq` (all pointwise products mod `p` in Proposition 1),
   - `matrixChainStep`, `matrixBlockStep`, and `chainBoundary` (all Lemma 6 `2 × 2` matrix-chain steps).
3. **Compilation to `Model.ConcreteBTN`** (`CircuitDesc.toConcreteBTN`) where left vertices are
   wires (`allEqual` tensors), right vertices are gates (`evalGate`), and edges are gate ports.
4. **Master Contraction Theorem** (`CircuitDesc.contraction_eq_wire_sum`) plus exact edge-count
   (`edgeCount_toConcreteBTN`) and max-degree (`maxDegree_toConcreteBTN`) theorems.
5. **Fanout normalization** (`CircuitDesc.normalizeFanout`) reducing every wire's fanout to `≤ 3`
   via `eq2` chains while preserving contraction and keeping `edgeCount ≤ 3 * D.edgeCount`.
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

/-! ## Section 1: LSB-First Binary Word Encodings -/

/-- LSB-first unsigned integer value of a Boolean list. -/
def bitsToNatList : List Bool → ℕ
  | [] => 0
  | b :: rest => b.toNat + 2 * bitsToNatList rest

lemma bitsToNatList_append (xs ys : List Bool) :
    bitsToNatList (xs ++ ys) = bitsToNatList xs + 2 ^ xs.length * bitsToNatList ys := by
  induction xs with
  | nil => simp [bitsToNatList]
  | cons b rest ih =>
    simp only [List.cons_append, bitsToNatList, ih, List.length_cons, pow_succ]
    ring

lemma bitsToNatList_lt (bs : List Bool) : bitsToNatList bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNatList]
  | cons b rest ih =>
    simp only [bitsToNatList, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma bitsToNatList_eq_sum (bs : List Bool) :
    bitsToNatList bs = ∑ i : Fin bs.length, (bs.get i).toNat * 2 ^ i.val := by
  induction bs with
  | nil => simp [bitsToNatList]
  | cons b rest ih =>
    rw [bitsToNatList, ih]
    change b.toNat + 2 * ∑ i : Fin rest.length, (rest.get i).toNat * 2 ^ i.val =
      ∑ i : Fin (rest.length + 1), ((b :: rest).get i).toNat * 2 ^ i.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

/-- LSB-first unsigned integer value of a fixed-width bit vector `Fin W → Bool`. -/
def bitsToNat (W : ℕ) (x : Fin W → Bool) : ℕ :=
  ∑ i : Fin W, (x i).toNat * 2 ^ i.val

/-- LSB-first `W`-bit binary representation of `n : ℕ`. -/
def natToBits (W n : ℕ) : Fin W → Bool :=
  fun i => n.testBit i.val

lemma bitsToNat_eq_bitsToNatList (W : ℕ) (x : Fin W → Bool) :
    bitsToNat W x = bitsToNatList (List.ofFn x) := by
  rw [bitsToNatList_eq_sum]
  unfold bitsToNat
  refine Finset.sum_bij (fun i _ => i.cast (List.length_ofFn (f := x)).symm) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    refine ⟨j.cast (List.length_ofFn (f := x)), Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [List.get_eq_getElem]

lemma bitsToNat_lt (W : ℕ) (x : Fin W → Bool) : bitsToNat W x < 2 ^ W := by
  rw [bitsToNat_eq_bitsToNatList]
  simpa using bitsToNatList_lt (List.ofFn x)

lemma bitsToNat_natToBits (W n : ℕ) (hn : n < 2 ^ W) :
    bitsToNat W (natToBits W n) = n := by
  induction W generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [bitsToNat, show n = 0 by omega]
  | succ W ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hdiv_lt : n / 2 < 2 ^ W := by
      rw [pow_succ'] at hn
      omega
    have hrec : ∑ i : Fin W, (n.testBit (i.val + 1)).toNat * 2 ^ (i.val + 1) =
        2 * bitsToNat W (natToBits W (n / 2)) := by
      unfold bitsToNat natToBits
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_succ, pow_succ']
      ring
    rw [hrec, ih (n / 2) hdiv_lt]
    have h0 : (n.testBit 0).toNat = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]
    omega

lemma natToBits_bitsToNat (W : ℕ) (x : Fin W → Bool) :
    natToBits W (bitsToNat W x) = x := by
  induction W with
  | zero => funext i; exact Fin.elim0 i
  | succ W ih =>
    funext i
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : ∑ j : Fin W, (x j.succ).toNat * 2 ^ (j.val + 1) =
        2 * bitsToNat W (fun j => x j.succ) := by
      unfold bitsToNat
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
      ring
    rw [htail]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((x 0).toNat + 2 * bitsToNat W (fun k => x k.succ)) / 2 =
          bitsToNat W (fun k => x k.succ) := by
        cases x 0 <;> simp
        omega
      rw [hdiv]
      exact congrFun (ih (fun k => x k.succ)) j

lemma bitsToNatList_of_testBit (W n : ℕ) (hn : n < 2 ^ W) :
    bitsToNatList ((List.range W).map (fun j => n.testBit j)) = n := by
  have h : (List.range W).map (fun j => n.testBit j) = List.ofFn (natToBits W n) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [natToBits]
  rw [h, ← bitsToNat_eq_bitsToNatList]
  exact bitsToNat_natToBits W n hn

lemma bitsToNat_injective (W : ℕ) : Function.Injective (bitsToNat W) := by
  intro x y h
  rw [← natToBits_bitsToNat W x, ← natToBits_bitsToNat W y, h]

lemma bitsToNat_upper_zero {W : ℕ} (x : Fin (2 * W) → Bool)
    (hhi : ∀ k : Fin W, x ⟨k.val + W, by omega⟩ = false) :
    bitsToNat (2 * W) x = bitsToNat W (fun k => x ⟨k.val, by omega⟩) := by
  unfold bitsToNat
  have h0 : (∑ i : Fin (2 * W), (x i).toNat * 2 ^ i.val) =
      ∑ i : Fin (2 * W), if h : i.val < 2 * W then (x ⟨i.val, h⟩).toNat * 2 ^ i.val else 0 := by
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  rw [h0, Fin.sum_univ_eq_sum_range (fun i => if h : i < 2 * W then (x ⟨i, h⟩).toNat * 2 ^ i else 0) (2 * W)]
  have h1 : ∀ i ∈ Finset.range (2 * W),
      (if h : i < 2 * W then (x ⟨i, h⟩).toNat * 2 ^ i else 0) =
      (if h : i < W then (x ⟨i, by omega⟩).toNat * 2 ^ i else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dite_eq_left hi]
    by_cases hW : i < W
    · rw [dite_eq_left hW]
    · rw [dite_eq_right hW]
      have hk : i - W < W := by omega
      have hidx : (⟨i, hi⟩ : Fin (2 * W)) = ⟨(⟨i - W, hk⟩ : Fin W).val + W, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hhi ⟨i - W, hk⟩]
      simp
  rw [Finset.sum_congr rfl h1]
  have hsub :
      (∑ i ∈ Finset.range (2 * W), if h : i < W then (x ⟨i, by omega⟩).toNat * 2 ^ i else 0) =
      ∑ i ∈ Finset.range W, if h : i < W then (x ⟨i, by omega⟩).toNat * 2 ^ i else 0 := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hni
    rw [Finset.mem_range] at hni
    simp [hni]
  rw [hsub, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [k.isLt]

/-! ## Section 2: Universal Flat Circuit IR (`GateKind`, `GateSpec`, `CircuitDesc`) -/

/-- One step of a `2 × 2` matrix chain attached to wire `wire`: when `bit = false` selects
`U = [[u00, u01], [u10, u11]]`, and when `bit = true` selects `V = [[v00, v01], [v10, v11]]`. -/
structure MatrixChainStepSpec where
  wire : ℕ
  u00 : ℕ
  u01 : ℕ
  u10 : ℕ
  u11 : ℕ
  v00 : ℕ
  v01 : ℕ
  v10 : ℕ
  v11 : ℕ
  deriving DecidableEq, Repr

/-- `2 × 2` matrix multiplication modulo `q` on 4-tuples `(a00, a01, a10, a11)`. -/
def mat2MulMod (q : ℕ) (A B : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  ((a00 * b00 + a01 * b10) % q,
   (a00 * b01 + a01 * b11) % q,
   (a10 * b00 + a11 * b10) % q,
   (a10 * b01 + a11 * b11) % q)

/-- Reverse-ordered product `∏^←_{t} A_t(x_t) mod q` of a block of `2 × 2` matrices:
for `steps = [s_0, s_1, …, s_{k-1}]` and `bits = [b_0, b_1, …, b_{k-1}]`, computes
`(A_{k-1}(b_{k-1}) * ⋯ * A_1(b_1) * A_0(b_0)) mod q` with entries in `[0, q - 1]` (for `q > 0`). -/
def matrixBlockProdMod (q : ℕ) : List MatrixChainStepSpec → List Bool → ℕ × ℕ × ℕ × ℕ
  | [], _ => (1 % q, 0, 0, 1 % q)
  | _, [] => (1 % q, 0, 0, 1 % q)
  | st :: rest, b :: bs =>
    let A := if !b then (st.u00 % q, st.u01 % q, st.u10 % q, st.u11 % q)
             else (st.v00 % q, st.v01 % q, st.v10 % q, st.v11 % q)
    mat2MulMod q (matrixBlockProdMod q rest bs) A

/-- Entry `(sOut, sIn)` (row `ξ_j = sOut`, column `ξ_{j-1} = sIn`) of `matrixBlockProdMod q steps bits`,
matching Lemma 6's `((∏^← A_t(x_t))_{ξ_j, ξ_{j-1}} mod q) ∈ [0, q - 1]`. -/
def matrixBlockEntryMod (q : ℕ) (steps : List MatrixChainStepSpec) (bits : List Bool)
    (sIn sOut : Bool) : ℕ :=
  let (m00, m01, m10, m11) := matrixBlockProdMod q steps bits
  match sOut, sIn with
  | false, false => m00
  | false, true => m01
  | true, false => m10
  | true, true => m11

lemma matrixBlockEntryMod_lt {q : ℕ} (hq : 0 < q) (steps : List MatrixChainStepSpec)
    (bits : List Bool) (sIn sOut : Bool) :
    matrixBlockEntryMod q steps bits sIn sOut < q := by
  cases steps with
  | nil =>
    cases sOut <;> cases sIn <;> simp [matrixBlockEntryMod, matrixBlockProdMod, hq, Nat.mod_lt]
  | cons st rest =>
    cases bits with
    | nil =>
      cases sOut <;> cases sIn <;> simp [matrixBlockEntryMod, matrixBlockProdMod, hq, Nat.mod_lt]
    | cons b bs =>
      cases sOut <;> cases sIn <;>
        simp [matrixBlockEntryMod, matrixBlockProdMod, mat2MulMod, Nat.mod_lt _ hq]

/-- Universal gate library covering all indicator constraints (Lemmas 1–4, Proposition 1) and
`2 × 2` matrix-chain weights (Lemma 6) in `PrimeDirichletTM2`. -/
inductive GateKind where
  /-- Arity 1: `1` if `y[0] = val` else `0`. -/
  | constBit (val : Bool)
  /-- Arity 1: always `0` (unsatisfiable gate). -/
  | constZero
  /-- Arity 2: `1` if `y[0] = y[1]` else `0`. -/
  | eq2
  /-- Arity 3: `1` if `y[0] = y[1] ∧ y[1] = y[2]` else `0`. -/
  | eq3
  /-- Arity 5: `(x, y, cin, z, cout)` enforcing `x + y + cin = z + 2 * cout`. -/
  | fullAdder
  /-- Arity 6: `(x, y, ein, lin, eout, lout)` enforcing Lemma 1's MSB-to-LSB order automaton:
  `eout = (ein && (x == y))` and
  `lout = if ein then (if strict then (!x && y) else (!x || y)) else lin`. -/
  | orderStep (strict : Bool)
  /-- Arity `coeffs.length`: `1` if `(∑ i, coeffs[i] * y[i]) % p = rhs % p` else `0`. -/
  | linearModEq (p : ℕ) (coeffs : List ℕ) (rhs : ℕ)
  /-- Arity `3 * b`: `(a_bits, b_bits, c_bits)` of `b` bits each, `1` if
  `val(a) < p ∧ val(b) < p ∧ val(c) < p ∧ (val(a) * val(b)) % p = val(c)` else `0`. -/
  | mulModEq (p : ℕ) (b : ℕ)
  /-- Arity `R * wIn + R * wOut`: multi-output `R`-point scaled DFT modulo `p` (Proposition 1):
  given `R` input words `x_0, …, x_{R-1}` (`wIn` bits each) and `R` output words `y_0, …, y_{R-1}`
  (`wOut` bits each), returns `1` iff for every `k < R`, `y_k < p` and
  `y_k = (scale * ∑_{j < R} x_j * ω^(j * k)) % p`, else `0`. -/
  | dftModEq (p R wIn wOut ω scale : ℕ)
  /-- Arity 3: `(s_in, bit, s_out)` returning `(if bit then V else U)_{s_in, s_out} : ZMod (2^P)`. -/
  | matrixChainStep (u00 u01 u10 u11 v00 v01 v10 v11 : ℕ)
  /-- Arity `steps.length + 2`: `(x_{t_1}, …, x_{t_k}, ξ_{j-1}, ξ_j)` returning
  `((∏^← A_t(x_t))_{ξ_j, ξ_{j-1}} mod q) ∈ [0, q - 1]` in `ZMod (2^P)` (Lemma 6 CRT block). -/
  | matrixBlockStep (q : ℕ) (steps : List MatrixChainStepSpec)
  /-- Arity 1: `s` returning `if s then val1 else val0 : ZMod (2^P)`. -/
  | chainBoundary (val0 val1 : ℕ)
  deriving DecidableEq, Repr

/-- Number of input ports of a `GateKind`. -/
def GateKind.arity : GateKind → ℕ
  | .constBit _ => 1
  | .constZero => 1
  | .eq2 => 2
  | .eq3 => 3
  | .fullAdder => 5
  | .orderStep _ => 6
  | .linearModEq _ coeffs _ => coeffs.length
  | .mulModEq _ b => 3 * b
  | .dftModEq _ R wIn wOut _ _ => R * wIn + R * wOut
  | .matrixChainStep _ _ _ _ _ _ _ _ => 3
  | .matrixBlockStep _ steps => steps.length + 2
  | .chainBoundary _ _ => 1

/-- Whether a `GateKind` is a `{0, 1}`-valued indicator gate. -/
def GateKind.isIndicator : GateKind → Bool
  | .matrixChainStep _ _ _ _ _ _ _ _ => false
  | .matrixBlockStep _ _ => false
  | .chainBoundary _ _ => false
  | _ => true

/-- Inner dot product `∑ i, coeffs[i] * y[i].toNat` over `ℕ`. -/
def linearDot : List ℕ → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, b :: bs => c * b.toNat + linearDot cs bs

lemma linearDot_eq_sum (coeffs : List ℕ) (y : List Bool) (h : y.length = coeffs.length) :
    linearDot coeffs y =
      ∑ i : Fin coeffs.length, coeffs.get i * (y.get (i.cast h.symm)).toNat := by
  induction coeffs generalizing y with
  | nil =>
    cases y with
    | nil => simp [linearDot]
    | cons _ _ => simp at h
  | cons c cs ih =>
    cases y with
    | nil => simp at h
    | cons b bs =>
      have h' : bs.length = cs.length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        exact h
      rw [linearDot, ih bs h']
      change c * b.toNat + ∑ i : Fin cs.length, cs.get i * (bs.get (i.cast h'.symm)).toNat =
        ∑ i : Fin (cs.length + 1), (c :: cs).get i * ((b :: bs).get (i.cast h.symm)).toNat
      rw [Fin.sum_univ_succ]
      simp [List.get_eq_getElem]

/-- Extract `R` unsigned `w`-bit words from a Boolean list. -/
def extractWords (R w : ℕ) (bs : List Bool) : List ℕ :=
  (List.range R).map (fun j => bitsToNatList ((bs.drop (j * w)).take w))

/-- Multi-output `R`-point scaled DFT predicate modulo `p`. -/
def dftModHolds (p R wIn wOut ω scale : ℕ) (y : List Bool) : Prop :=
  y.length = R * wIn + R * wOut ∧
  let xs := extractWords R wIn (y.take (R * wIn))
  let ys := extractWords R wOut (y.drop (R * wIn))
  ∀ k : Fin R,
    let yk := ys.getD k.val 0
    yk < p ∧
    yk = (scale * ∑ j : Fin R, (xs.getD j.val 0) * ω ^ (j.val * k.val)) % p

instance (p R wIn wOut ω scale : ℕ) (y : List Bool) :
    Decidable (dftModHolds p R wIn wOut ω scale y) := by
  unfold dftModHolds
  infer_instance

/-- Local tensor evaluation `evalGate P kind y ∈ ZMod (2 ^ P)` on a port-bit list `y`. -/
def evalGate (P : ℕ) (kind : GateKind) (y : List Bool) : ZMod (2 ^ P) :=
  match kind with
  | .constBit val =>
    match y with
    | [b] => if b = val then 1 else 0
    | _ => 0
  | .constZero => 0
  | .eq2 =>
    match y with
    | [b0, b1] => if b0 = b1 then 1 else 0
    | _ => 0
  | .eq3 =>
    match y with
    | [b0, b1, b2] => if b0 = b1 ∧ b1 = b2 then 1 else 0
    | _ => 0
  | .fullAdder =>
    match y with
    | [x, y', cin, z, cout] =>
      if x.toNat + y'.toNat + cin.toNat = z.toNat + 2 * cout.toNat then 1 else 0
    | _ => 0
  | .orderStep strict =>
    match y with
    | [x, y', ein, lin, eout, lout] =>
      let eNext := ein && (x == y')
      let lNext := if ein then (if strict then (!x && y') else (!x || y')) else lin
      if eout = eNext ∧ lout = lNext then 1 else 0
    | _ => 0
  | .linearModEq p coeffs rhs =>
    if y.length = coeffs.length ∧ linearDot coeffs y % p = rhs % p then 1 else 0
  | .mulModEq p b =>
    if y.length = 3 * b then
      let aVal := bitsToNatList (y.take b)
      let bVal := bitsToNatList ((y.drop b).take b)
      let cVal := bitsToNatList (y.drop (2 * b))
      if aVal < p ∧ bVal < p ∧ cVal < p ∧ (aVal * bVal) % p = cVal then 1 else 0
    else 0
  | .dftModEq p R wIn wOut ω scale =>
    if dftModHolds p R wIn wOut ω scale y then 1 else 0
  | .matrixChainStep u00 u01 u10 u11 v00 v01 v10 v11 =>
    match y with
    | [sIn, bit, sOut] =>
      let entry : ℕ :=
        if !bit then
          match sIn, sOut with
          | false, false => u00
          | false, true => u01
          | true, false => u10
          | true, true => u11
        else
          match sIn, sOut with
          | false, false => v00
          | false, true => v01
          | true, false => v10
          | true, true => v11
      (entry : ZMod (2 ^ P))
    | _ => 0
  | .matrixBlockStep q steps =>
    if y.length = steps.length + 2 then
      match y.drop steps.length with
      | [sIn, sOut] =>
        (matrixBlockEntryMod q steps (y.take steps.length) sIn sOut : ZMod (2 ^ P))
      | _ => 0
    else 0
  | .chainBoundary val0 val1 =>
    match y with
    | [s] => ((if s then val1 else val0 : ℕ) : ZMod (2 ^ P))
    | _ => 0

/-- Boolean acceptance predicate for indicator gates. -/
def gatePred (kind : GateKind) (y : List Bool) : Prop :=
  match kind with
  | .constBit val =>
    match y with
    | [b] => b = val
    | _ => False
  | .constZero => False
  | .eq2 =>
    match y with
    | [b0, b1] => b0 = b1
    | _ => False
  | .eq3 =>
    match y with
    | [b0, b1, b2] => b0 = b1 ∧ b1 = b2
    | _ => False
  | .fullAdder =>
    match y with
    | [x, y', cin, z, cout] => x.toNat + y'.toNat + cin.toNat = z.toNat + 2 * cout.toNat
    | _ => False
  | .orderStep strict =>
    match y with
    | [x, y', ein, lin, eout, lout] =>
      eout = (ein && (x == y')) ∧
      lout = (if ein then (if strict then (!x && y') else (!x || y')) else lin)
    | _ => False
  | .linearModEq p coeffs rhs =>
    y.length = coeffs.length ∧ linearDot coeffs y % p = rhs % p
  | .mulModEq p b =>
    y.length = 3 * b ∧
    let aVal := bitsToNatList (y.take b)
    let bVal := bitsToNatList ((y.drop b).take b)
    let cVal := bitsToNatList (y.drop (2 * b))
    aVal < p ∧ bVal < p ∧ cVal < p ∧ (aVal * bVal) % p = cVal
  | .dftModEq p R wIn wOut ω scale => dftModHolds p R wIn wOut ω scale y
  | .matrixChainStep _ _ _ _ _ _ _ _ => True
  | .matrixBlockStep _ _ => True
  | .chainBoundary _ _ => True

instance (kind : GateKind) (y : List Bool) : Decidable (gatePred kind y) := by
  unfold gatePred
  cases kind <;> dsimp only
  · cases y with
    | nil => exact isFalse id
    | cons b bs =>
      cases bs with
      | nil => exact inferInstance
      | cons _ _ => exact isFalse id
  · exact isFalse id
  · cases y with
    | nil => exact isFalse id
    | cons b0 bs =>
      cases bs with
      | nil => exact isFalse id
      | cons b1 bs =>
        cases bs with
        | nil => exact inferInstance
        | cons _ _ => exact isFalse id
  · cases y with
    | nil => exact isFalse id
    | cons b0 bs =>
      cases bs with
      | nil => exact isFalse id
      | cons b1 bs =>
        cases bs with
        | nil => exact isFalse id
        | cons b2 bs =>
          cases bs with
          | nil => exact inferInstance
          | cons _ _ => exact isFalse id
  · cases y with
    | nil => exact isFalse id
    | cons b0 bs =>
      cases bs with
      | nil => exact isFalse id
      | cons b1 bs =>
        cases bs with
        | nil => exact isFalse id
        | cons b2 bs =>
          cases bs with
          | nil => exact isFalse id
          | cons b3 bs =>
            cases bs with
            | nil => exact isFalse id
            | cons b4 bs =>
              cases bs with
              | nil => exact inferInstance
              | cons _ _ => exact isFalse id
  · cases y with
    | nil => exact isFalse id
    | cons b0 bs =>
      cases bs with
      | nil => exact isFalse id
      | cons b1 bs =>
        cases bs with
        | nil => exact isFalse id
        | cons b2 bs =>
          cases bs with
          | nil => exact isFalse id
          | cons b3 bs =>
            cases bs with
            | nil => exact isFalse id
            | cons b4 bs =>
              cases bs with
              | nil => exact isFalse id
              | cons b5 bs =>
                cases bs with
                | nil => exact inferInstance
                | cons _ _ => exact isFalse id
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial

lemma evalGate_eq_ite_of_isIndicator {P : ℕ} {kind : GateKind} (hInd : kind.isIndicator = true)
    (y : List Bool) :
    evalGate P kind y = if gatePred kind y then 1 else 0 := by
  cases kind <;> simp only [GateKind.isIndicator] at hInd
  · cases y with
    | nil => simp [evalGate, gatePred]
    | cons b bs => cases bs <;> simp [evalGate, gatePred]
  · simp [evalGate, gatePred]
  · cases y with
    | nil => simp [evalGate, gatePred]
    | cons b0 bs => cases bs with
      | nil => simp [evalGate, gatePred]
      | cons b1 bs => cases bs <;> simp [evalGate, gatePred]
  · cases y with
    | nil => simp [evalGate, gatePred]
    | cons b0 bs => cases bs with
      | nil => simp [evalGate, gatePred]
      | cons b1 bs => cases bs with
        | nil => simp [evalGate, gatePred]
        | cons b2 bs => cases bs <;> simp [evalGate, gatePred]
  · cases y with
    | nil => simp [evalGate, gatePred]
    | cons b0 bs => cases bs with
      | nil => simp [evalGate, gatePred]
      | cons b1 bs => cases bs with
        | nil => simp [evalGate, gatePred]
        | cons b2 bs => cases bs with
          | nil => simp [evalGate, gatePred]
          | cons b3 bs => cases bs with
            | nil => simp [evalGate, gatePred]
            | cons b4 bs => cases bs <;> simp [evalGate, gatePred]
  · cases y with
    | nil => simp [evalGate, gatePred]
    | cons b0 bs => cases bs with
      | nil => simp [evalGate, gatePred]
      | cons b1 bs => cases bs with
        | nil => simp [evalGate, gatePred]
        | cons b2 bs => cases bs with
          | nil => simp [evalGate, gatePred]
          | cons b3 bs => cases bs with
            | nil => simp [evalGate, gatePred]
            | cons b4 bs => cases bs with
              | nil => simp [evalGate, gatePred]
              | cons b5 bs => cases bs <;> simp [evalGate, gatePred]
  · simp [evalGate, gatePred]
  · simp only [evalGate, gatePred]
    split_ifs <;> simp_all
  · simp [evalGate, gatePred]
  · cases hInd
  · cases hInd
  · cases hInd

/-- A gate instance in a flat circuit: gate kind together with its ordered list of wire indices. -/
structure GateSpec where
  kind : GateKind
  wires : List ℕ
  deriving DecidableEq, Repr

/-- Universal flat circuit description over `ZMod (2 ^ P)` with `nWires` Boolean wires
(`0, ..., nWires - 1`) and a list of gates. -/
structure CircuitDesc where
  P : ℕ
  nWires : ℕ
  gates : List GateSpec
  hArity : ∀ g ∈ gates, g.wires.length = g.kind.arity
  hBounds : ∀ g ∈ gates, ∀ w ∈ g.wires, w < nWires

namespace CircuitDesc

/-- Total number of port-wire incidences (edges in the bipartite BTN). -/
def edgeCount (D : CircuitDesc) : ℕ :=
  (D.gates.map (fun g => g.wires.length)).sum

/-- Number of gate ports incident to wire `w`. -/
def wireFanout (D : CircuitDesc) (w : ℕ) : ℕ :=
  (D.gates.map (fun g => g.wires.count w)).sum

/-- Maximum wire fanout across `0, ..., nWires - 1`. -/
def maxWireFanout (D : CircuitDesc) : ℕ :=
  (List.range D.nWires).foldl (fun acc w => max acc (D.wireFanout w)) 0

/-- Maximum gate arity across all gates in `D`. -/
def maxGateArity (D : CircuitDesc) : ℕ :=
  D.gates.foldl (fun acc g => max acc g.wires.length) 0

/-- Every wire `0 ≤ w < D.nWires` is incident to at least one gate port. -/
def AllWiresUsed (D : CircuitDesc) : Prop :=
  ∀ w : ℕ, w < D.nWires → 1 ≤ D.wireFanout w

/-- All gates in `D` are `{0, 1}`-valued indicator gates. -/
def IsIndicator (D : CircuitDesc) : Prop :=
  ∀ g ∈ D.gates, g.kind.isIndicator = true

/-- Read the Boolean values assigned to the ports of gate `g` by a wire assignment `w`. -/
def readGate (D : CircuitDesc) (w : Fin D.nWires → Bool) (g : Fin D.gates.length) : List Bool :=
  (D.gates.get g).wires.attach.map (fun ⟨idx, hmem⟩ =>
    w ⟨idx, D.hBounds (D.gates.get g) (List.get_mem _ _) idx hmem⟩)

lemma readGate_length (D : CircuitDesc) (w : Fin D.nWires → Bool) (g : Fin D.gates.length) :
    (D.readGate w g).length = (D.gates.get g).wires.length := by
  simp [readGate]

lemma readGate_eq_map (D : CircuitDesc) (w : Fin D.nWires → Bool) (g : Fin D.gates.length) :
    D.readGate w g =
      (D.gates.get g).wires.map (fun idx => if h : idx < D.nWires then w ⟨idx, h⟩ else false) := by
  unfold readGate
  have h : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < D.nWires),
      l.attach.map (fun ⟨idx, hmem⟩ => w ⟨idx, hl idx hmem⟩) =
        l.map (fun idx => if h : idx < D.nWires then w ⟨idx, h⟩ else false) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl
      have ha : a < D.nWires := hl a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, x < D.nWires := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.attach_cons, List.map_cons, List.map_map, dite_eq_left ha]
      congr 1
      exact ih has
  exact h (D.gates.get g).wires (D.hBounds (D.gates.get g) (List.get_mem _ _))

/-- Wire-sum evaluation `∑_{w : Fin nWires → Bool} ∏_{g} evalGate D.P g.kind (readGate w g)`. -/
def evalWireSum (D : CircuitDesc) : ZMod (2 ^ D.P) :=
  ∑ w : Fin D.nWires → Bool,
    ∏ g : Fin D.gates.length, evalGate D.P (D.gates.get g).kind (D.readGate w g)

/-- Flat ordered list of `(wireIdx, gateIdx)` edge endpoints for `D.toConcreteBTN`. -/
def edgeEndpoints (D : CircuitDesc) : List (Fin D.nWires × Fin D.gates.length) :=
  (List.finRange D.gates.length).flatMap (fun g =>
    (D.gates.get g).wires.attach.map (fun ⟨idx, hmem⟩ =>
      (⟨idx, D.hBounds (D.gates.get g) (List.get_mem _ _) idx hmem⟩, g)))

lemma edgeEndpoints_length (D : CircuitDesc) :
    D.edgeEndpoints.length = D.edgeCount := by
  unfold edgeEndpoints edgeCount
  rw [List.length_flatMap]
  have hmap :
      ((List.finRange D.gates.length).map (fun g =>
        ((D.gates.get g).wires.attach.map (fun ⟨idx, hmem⟩ =>
          ((⟨idx, D.hBounds (D.gates.get g) (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g))).length)) =
      D.gates.map (fun g => g.wires.length) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap]

/-- Equality indicator tensor on a left vertex (wire): `1` iff all incident edges agree. -/
def allEqualTensor (P n : ℕ) (y : Fin n → Bool) : ZMod (2 ^ P) :=
  if ∀ i j : Fin n, y i = y j then 1 else 0

/-- Compile a `CircuitDesc` into a `Model.ConcreteBTN D.P`:
- Left vertices (`Fin D.nWires`) = wires with equality tensor `allEqualTensor`,
- Right vertices (`Fin D.gates.length`) = gates with `evalGate D.P g.kind`,
- Edges (`Fin D.edgeEndpoints.length`) = one edge per `(gate, port)` in canonical order. -/
def toConcreteBTN (D : CircuitDesc) : Model.ConcreteBTN D.P where
  nL := D.nWires
  nR := D.gates.length
  nE := D.edgeEndpoints.length
  leftEnd := fun e => (D.edgeEndpoints.get e).1
  rightEnd := fun e => (D.edgeEndpoints.get e).2
  tensorL := fun _ y => allEqualTensor D.P _ y
  tensorR := fun g y => evalGate D.P (D.gates.get g).kind (List.ofFn y)

/-! ## Section 3: Helper Lemmas on `edgeEndpoints`, `incL`, and `incR` -/

/-- Exact edge count of `D.toConcreteBTN`. -/
theorem edgeCount_toConcreteBTN (D : CircuitDesc) :
    (D.toConcreteBTN).edgeCount = D.edgeCount :=
  D.edgeEndpoints_length

/-- Helper: filtering `List.finRange l.length` by a predicate on `l.get e` maps via `l.get` to
`l.filter`. -/
private lemma map_get_filter_finRange {α : Type*} (l : List α) (p : α → Bool) :
    ((List.finRange l.length).filter (fun e => p (l.get e))).map l.get = l.filter p := by
  have h1 : l = (List.finRange l.length).map l.get := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  conv_rhs => rw [h1]
  rw [List.filter_map]
  rfl

/-- Mapping `edgeEndpoints.get` across `incL w` yields the exact filter of `edgeEndpoints` with
first coordinate `w`. -/
private lemma map_incL_edgeEndpoints (D : CircuitDesc) (w : Fin D.nWires) :
    ((D.toConcreteBTN).incL w).map (D.edgeEndpoints.get) =
      D.edgeEndpoints.filter (fun p => decide (p.1 = w)) := by
  unfold Model.ConcreteBTN.incL toConcreteBTN
  simpa using map_get_filter_finRange D.edgeEndpoints (fun p => decide (p.1 = w))

/-- Mapping `edgeEndpoints.get` across `incR g` yields the exact list of `(wire, g)` pairs for
gate `g`, in exact port order! -/
private lemma map_incR_edgeEndpoints (D : CircuitDesc) (g : Fin D.gates.length) :
    ((D.toConcreteBTN).incR g).map (D.edgeEndpoints.get) =
      (D.gates.get g).wires.attach.map (fun ⟨idx, hmem⟩ =>
        (⟨idx, D.hBounds (D.gates.get g) (List.get_mem _ _) idx hmem⟩, g)) := by
  unfold Model.ConcreteBTN.incR toConcreteBTN
  have h1 := map_get_filter_finRange D.edgeEndpoints (fun p => decide (p.2 = g))
  have h2 : ((List.finRange D.edgeEndpoints.length).filter (fun e =>
      decide ((D.edgeEndpoints.get e).2 = g))).map D.edgeEndpoints.get =
      D.edgeEndpoints.filter (fun p => decide (p.2 = g)) := h1
  rw [show ((List.finRange D.edgeEndpoints.length).filter (fun e => (D.edgeEndpoints.get e).2 = g)) =
      (List.finRange D.edgeEndpoints.length).filter (fun e => decide ((D.edgeEndpoints.get e).2 = g))
      from rfl]
  rw [h2]
  unfold edgeEndpoints
  rw [List.filter_flatMap]
  -- Every `g' ≠ g` contributes `[]`, while `g' = g` keeps all its elements.
  have hfilt : ∀ g' : Fin D.gates.length,
      ((D.gates.get g').wires.attach.map (fun ⟨idx, hmem⟩ =>
        ((⟨idx, D.hBounds (D.gates.get g') (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g'))).filter
        (fun p => decide (p.2 = g)) =
      if g' = g then
        (D.gates.get g').wires.attach.map (fun ⟨idx, hmem⟩ =>
          ((⟨idx, D.hBounds (D.gates.get g') (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g'))
      else [] := by
    intro g'
    by_cases hgg : g' = g
    · subst hgg
      rw [ite_eq_left rfl]
      apply List.filter_eq_self.mpr
      intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      simp
    · rw [ite_eq_right hgg]
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      simp [hgg]
  have hflat : ∀ (l : List (Fin D.gates.length)) (hnd : l.Nodup) (hmem : g ∈ l)
      (F : Fin D.gates.length → List (Fin D.nWires × Fin D.gates.length)),
      l.flatMap (fun g' => if g' = g then F g' else []) = F g := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons a as ih =>
      intro hnd hmem F
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      by_cases hag : a = g
      · subst hag
        rw [ite_eq_left rfl]
        have hnil : as.flatMap (fun g' => if g' = a then F g' else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro x hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
          simp [hne]
        rw [hnil, List.append_nil]
      · rw [ite_eq_right hag, List.nil_append]
        have hmem' : g ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hag
          · exact h
        exact ih hnd.2 hmem' F
  have hrew :
      (List.finRange D.gates.length).flatMap (fun g' =>
        List.filter (fun p => decide (p.2 = g))
          ((D.gates.get g').wires.attach.map (fun ⟨idx, hmem⟩ =>
            ((⟨idx, D.hBounds (D.gates.get g') (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g')))) =
      (List.finRange D.gates.length).flatMap (fun g' =>
        if g' = g then
          (D.gates.get g').wires.attach.map (fun ⟨idx, hmem⟩ =>
            ((⟨idx, D.hBounds (D.gates.get g') (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g'))
        else []) := by
    congr 1; funext g'; exact hfilt g'
  rw [hrew]
  exact hflat (List.finRange D.gates.length) (List.nodup_finRange _) (List.mem_finRange g) _

/-- Exact left degree of wire `w` in `D.toConcreteBTN` equals `D.wireFanout w.val`. -/
theorem degL_toConcreteBTN (D : CircuitDesc) (w : Fin D.nWires) :
    (D.toConcreteBTN).degL w = D.wireFanout w.val := by
  unfold Model.ConcreteBTN.degL
  have hlen : ((D.toConcreteBTN).incL w).length =
      (((D.toConcreteBTN).incL w).map D.edgeEndpoints.get).length := (List.length_map _).symm
  rw [hlen, map_incL_edgeEndpoints]
  unfold edgeEndpoints wireFanout
  rw [List.filter_flatMap, List.length_flatMap]
  have hmap :
      ((List.finRange D.gates.length).map (fun g =>
        (List.filter (fun p : Fin D.nWires × Fin D.gates.length => decide (p.1 = w))
          ((D.gates.get g).wires.attach.map (fun ⟨idx, hmem⟩ =>
            ((⟨idx, D.hBounds (D.gates.get g) (List.get_mem _ _) idx hmem⟩ : Fin D.nWires), g)))).length)) =
      D.gates.map (fun g => g.wires.count w.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      rw [List.filter_map, List.length_map]
      have hcnt : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < D.nWires),
          (l.attach.filter (fun x => decide ((⟨x.1, hl x.1 x.2⟩ : Fin D.nWires) = w))).length =
            l.count w.val := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          have ha : a < D.nWires := hl a (List.mem_cons_self ..)
          have has : ∀ x ∈ as, x < D.nWires := fun x hx => hl x (List.mem_cons_of_mem _ hx)
          simp only [List.attach_cons, List.filter_cons, List.filter_map, List.count_cons,
            Function.comp_def]
          have heq : (decide ((⟨a, ha⟩ : Fin D.nWires) = w)) = (a == w.val) := by
            by_cases h : a = w.val
            · subst h; simp
            · have hne : (⟨a, ha⟩ : Fin D.nWires) ≠ w := fun he => h (congrArg Fin.val he)
              simp [h, hne]
          rw [heq]
          by_cases h : a = w.val
          · subst h
            simp [List.length_map, ih has]
          · have hbeq : (a == w.val) = false := beq_false_of_ne h
            simp [hbeq, List.length_map, ih has]
      have hi : i < (List.finRange D.gates.length).length := by simpa using hi2
      have hres := hcnt (D.gates.get ((List.finRange D.gates.length)[i]'hi)).wires
        (D.hBounds _ (List.get_mem _ _))
      simpa [Function.comp_def, List.get_eq_getElem, List.getElem_finRange] using hres
  rw [hmap]

/-- Exact right degree of gate `g` in `D.toConcreteBTN` equals `(D.gates.get g).wires.length`. -/
theorem degR_toConcreteBTN (D : CircuitDesc) (g : Fin D.gates.length) :
    (D.toConcreteBTN).degR g = (D.gates.get g).wires.length := by
  unfold Model.ConcreteBTN.degR
  have hlen : ((D.toConcreteBTN).incR g).length =
      (((D.toConcreteBTN).incR g).map D.edgeEndpoints.get).length := (List.length_map _).symm
  rw [hlen, map_incR_edgeEndpoints]
  simp

private lemma foldl_max_ge {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init (f a)) (ih (max init (f a)))

private lemma le_foldl_max_of_mem {α : Type*} {l : List α} {f : α → ℕ} {a : α}
    (ha : a ∈ l) (init : ℕ) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · exact le_trans (le_max_right init (f a)) (foldl_max_ge bs f _)
    · exact ih hbs _

private lemma foldl_max_le {α : Type*} {l : List α} {f : α → ℕ} {init B : ℕ}
    (hinit : init ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hinit (hl a (List.mem_cons_self ..)))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

lemma wireFanout_le_maxWireFanout (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires) :
    D.wireFanout w ≤ D.maxWireFanout :=
  le_foldl_max_of_mem (List.mem_range.mpr hw) 0

lemma gate_length_le_maxGateArity (D : CircuitDesc) {g : GateSpec} (hg : g ∈ D.gates) :
    g.wires.length ≤ D.maxGateArity :=
  le_foldl_max_of_mem (f := fun g : GateSpec => g.wires.length) hg 0

lemma maxWireFanout_le_iff (D : CircuitDesc) (B : ℕ) :
    D.maxWireFanout ≤ B ↔ ∀ w < D.nWires, D.wireFanout w ≤ B := by
  constructor
  · intro h w hw; exact le_trans (D.wireFanout_le_maxWireFanout hw) h
  · intro h
    exact foldl_max_le (Nat.zero_le B) (fun w hw => h w (List.mem_range.mp hw))

lemma maxGateArity_le_iff (D : CircuitDesc) (B : ℕ) :
    D.maxGateArity ≤ B ↔ ∀ g ∈ D.gates, g.wires.length ≤ B := by
  constructor
  · intro h g hg; exact le_trans (D.gate_length_le_maxGateArity hg) h
  · intro h
    exact foldl_max_le (Nat.zero_le B) h

/-- Exact maximum degree bound of `D.toConcreteBTN`. -/
theorem maxDegree_toConcreteBTN (D : CircuitDesc) :
    (D.toConcreteBTN).maxDegree = max D.maxWireFanout D.maxGateArity := by
  unfold Model.ConcreteBTN.maxDegree
  congr 1
  · apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro w _
      rw [D.degL_toConcreteBTN w]
      exact D.wireFanout_le_maxWireFanout w.isLt
    · rw [D.maxWireFanout_le_iff]
      intro w hw
      have h := Finset.le_sup (f := fun v : Fin D.nWires => (D.toConcreteBTN).degL v)
        (Finset.mem_univ (⟨w, hw⟩ : Fin D.nWires))
      rw [D.degL_toConcreteBTN] at h
      exact h
  · apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro g _
      rw [D.degR_toConcreteBTN g]
      exact D.gate_length_le_maxGateArity (List.get_mem _ _)
    · rw [D.maxGateArity_le_iff]
      intro g hg
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
      have h := Finset.le_sup (f := fun v : Fin D.gates.length => (D.toConcreteBTN).degR v)
        (Finset.mem_univ idx)
      rw [D.degR_toConcreteBTN] at h
      exact h

lemma maxDegree_toConcreteBTN_le (D : CircuitDesc) {B : ℕ}
    (hL : D.maxWireFanout ≤ B) (hR : D.maxGateArity ≤ B) :
    (D.toConcreteBTN).maxDegree ≤ B := by
  rw [D.maxDegree_toConcreteBTN]
  exact max_le hL hR

/-! ## Section 4: Master Contraction Theorem -/

/-- Reading a wire-induced edge assignment `fun e => w (leftEnd e)` at gate `g` recovers
`D.readGate w g` verbatim. -/
private lemma ofFn_restrictR_wireAssign (D : CircuitDesc) (w : Fin D.nWires → Bool)
    (g : Fin D.gates.length) :
    List.ofFn ((D.toConcreteBTN).restrictR (fun e => w ((D.toConcreteBTN).leftEnd e)) g) =
      D.readGate w g := by
  unfold Model.ConcreteBTN.restrictR readGate
  have h1 :
      List.ofFn (fun i : Fin ((D.toConcreteBTN).incR g).length =>
        w ((D.toConcreteBTN).leftEnd (((D.toConcreteBTN).incR g).get i))) =
      (((D.toConcreteBTN).incR g).map D.edgeEndpoints.get).map (fun p => w p.1) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map]
      exact (List.length_map _).symm
    · intro i hi1 hi2
      simp [toConcreteBTN]
  rw [h1, map_incR_edgeEndpoints, List.map_map]
  rfl

/-- **Master Contraction Theorem**:
Whenever every wire `0 ≤ w < D.nWires` is incident to at least one gate (`D.AllWiresUsed`),
the BTN contraction `(D.toConcreteBTN).contraction` over `ZMod (2 ^ D.P)` equals the exact
sum over wire assignments `w : Fin D.nWires → Bool` of the product of all gate evaluations. -/
theorem contraction_eq_wire_sum (D : CircuitDesc) (hCov : D.AllWiresUsed) :
    (D.toConcreteBTN).contraction = D.evalWireSum := by
  classical
  let N := D.toConcreteBTN
  let lift : (Fin D.nWires → Bool) → (Fin N.nE → Bool) :=
    fun w e => w (N.leftEnd e)
  have hsurj : Function.Surjective N.leftEnd := by
    intro v
    have hpos : 0 < (N.incL v).length := by
      have h1 : 1 ≤ D.wireFanout v.val := hCov v.val v.isLt
      have h2 : (N.incL v).length = D.wireFanout v.val := D.degL_toConcreteBTN v
      omega
    let e := (N.incL v).get ⟨0, hpos⟩
    have hmem : e ∈ N.incL v := List.get_mem _ _
    unfold Model.ConcreteBTN.incL at hmem
    rw [List.mem_filter] at hmem
    exact ⟨e, by simpa using hmem.2⟩
  have hinj : Function.Injective lift := by
    intro w₁ w₂ heq
    funext v
    obtain ⟨e, rfl⟩ := hsurj v
    exact congrFun heq e
  let img : Finset (Fin N.nE → Bool) := Finset.univ.image lift
  -- Every edge assignment outside `img` violates at least one left equality tensor `allEqualTensor`.
  have hvanish : ∀ x : Fin N.nE → Bool, x ∉ img →
      (∏ v : Fin N.nL, N.tensorL v (N.restrictL x v)) *
      (∏ g : Fin N.nR, N.tensorR g (N.restrictR x g)) = 0 := by
    intro x hx
    suffices hL0 : ∏ v : Fin N.nL, N.tensorL v (N.restrictL x v) = 0 by
      rw [hL0, zero_mul]
    by_contra hne
    apply hx
    have hall : ∀ v : Fin N.nL, ∀ i j : Fin (N.incL v).length,
        N.restrictL x v i = N.restrictL x v j := by
      intro v
      by_contra hnot
      apply hne
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      change allEqualTensor D.P (N.incL v).length (N.restrictL x v) = 0
      unfold allEqualTensor
      exact ite_eq_right hnot
    -- Reconstruct wire assignment `w v` from the first incident edge of `v`.
    let w : Fin D.nWires → Bool := fun v =>
      let e := Classical.choose (hsurj v)
      x e
    refine Finset.mem_image.mpr ⟨w, Finset.mem_univ w, ?_⟩
    funext e
    dsimp only [lift, w]
    set v := N.leftEnd e
    set e₀ := Classical.choose (hsurj v)
    have he₀ : N.leftEnd e₀ = v := Classical.choose_spec (hsurj v)
    have hmem_e : e ∈ N.incL v := by
      unfold Model.ConcreteBTN.incL
      rw [List.mem_filter]
      exact ⟨List.mem_finRange e, by simp [v]⟩
    have hmem_e₀ : e₀ ∈ N.incL v := by
      unfold Model.ConcreteBTN.incL
      rw [List.mem_filter]
      exact ⟨List.mem_finRange e₀, by simp [he₀]⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_e
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem_e₀
    have heq_ij := hall v j i
    unfold Model.ConcreteBTN.restrictL at heq_ij
    rw [hj, hi] at heq_ij
    exact heq_ij
  -- Restrict sum over `Fin N.nE → Bool` to `img`, then reindex by `lift`.
  unfold Model.ConcreteBTN.contraction evalWireSum
  change ∑ x : Fin N.nE → Bool,
      (∏ v : Fin N.nL, N.tensorL v (N.restrictL x v)) *
      (∏ g : Fin N.nR, N.tensorR g (N.restrictR x g)) = _
  rw [show ∑ x : Fin N.nE → Bool,
      (∏ v : Fin N.nL, N.tensorL v (N.restrictL x v)) *
      (∏ g : Fin N.nR, N.tensorR g (N.restrictR x g)) =
      ∑ x ∈ img,
        (∏ v : Fin N.nL, N.tensorL v (N.restrictL x v)) *
        (∏ g : Fin N.nR, N.tensorR g (N.restrictR x g)) from
    (Finset.sum_subset (Finset.subset_univ img) (fun x _ hx => hvanish x hx)).symm]
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro w _
  have hL1 : ∏ v : Fin N.nL, N.tensorL v (N.restrictL (lift w) v) = 1 := by
    apply Finset.prod_eq_one
    intro v _
    change allEqualTensor D.P (N.incL v).length (N.restrictL (lift w) v) = 1
    unfold allEqualTensor
    apply ite_eq_left
    intro i j
    have hi : N.leftEnd ((N.incL v).get i) = v := by
      have hm := List.get_mem (N.incL v) i
      unfold Model.ConcreteBTN.incL at hm
      rw [List.mem_filter] at hm
      exact of_decide_eq_true hm.2
    have hj : N.leftEnd ((N.incL v).get j) = v := by
      have hm := List.get_mem (N.incL v) j
      unfold Model.ConcreteBTN.incL at hm
      rw [List.mem_filter] at hm
      exact of_decide_eq_true hm.2
    change w (N.leftEnd ((N.incL v).get i)) = w (N.leftEnd ((N.incL v).get j))
    rw [hi, hj]
  rw [hL1, one_mul]
  apply Finset.prod_congr rfl
  intro g _
  change evalGate D.P (D.gates.get g).kind
    (List.ofFn ((D.toConcreteBTN).restrictR (fun e => w ((D.toConcreteBTN).leftEnd e)) g)) = _
  rw [D.ofFn_restrictR_wireAssign w g]

/-- Indicator contraction corollary: when all gates in `D` are indicator gates and every wire is
used, `(D.toConcreteBTN).contraction` equals the number of satisfying wire assignments
`w : Fin D.nWires → Bool` modulo `2 ^ D.P`. -/
theorem contraction_indicator_eq_card (D : CircuitDesc) (hCov : D.AllWiresUsed)
    (hInd : D.IsIndicator) :
    (D.toConcreteBTN).contraction =
      (((Finset.univ.filter (fun w : Fin D.nWires → Bool =>
          ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g))).card : ℕ) :
        ZMod (2 ^ D.P)) := by
  classical
  rw [D.contraction_eq_wire_sum hCov]
  unfold evalWireSum
  have hterm : ∀ w : Fin D.nWires → Bool,
      (∏ g : Fin D.gates.length, evalGate D.P (D.gates.get g).kind (D.readGate w g)) =
      if ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g) then 1 else 0 := by
    intro w
    have hev : ∀ g : Fin D.gates.length,
        evalGate D.P (D.gates.get g).kind (D.readGate w g) =
          if gatePred (D.gates.get g).kind (D.readGate w g) then 1 else 0 :=
      fun g => evalGate_eq_ite_of_isIndicator (hInd _ (List.get_mem _ _)) _
    simp_rw [hev]
    by_cases hall : ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g)
    · rw [ite_eq_left hall]
      apply Finset.prod_eq_one
      intro g _
      rw [ite_eq_left (hall g)]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨g₀, hg₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ g₀) (ite_eq_right hg₀)
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-! ## Section 5: Fanout Normalization (`normalizeFanout`) -/

/-- Excess fanout above `3` summed across all wires `0 ≤ w < D.nWires`. -/
def totalExcessFanout (D : CircuitDesc) : ℕ :=
  ((List.range D.nWires).map (fun w => D.wireFanout w - 3)).sum

/-- Replace occurrences of `w` in a single wire list starting from the `3`-rd occurrence (tracked by
accumulator `seen`) with `wNew`. -/
def rewriteWiresFromThird (w wNew : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], seen => ([], seen)
  | x :: xs, seen =>
    if x = w then
      let x' := if seen < 2 then w else wNew
      let (xs', seen') := rewriteWiresFromThird w wNew xs (seen + 1)
      (x' :: xs', seen')
    else
      let (xs', seen') := rewriteWiresFromThird w wNew xs seen
      (x :: xs', seen')

/-- Apply `rewriteWiresFromThird` sequentially across a list of gates. -/
def rewriteGatesFromThird (w wNew : ℕ) : List GateSpec → ℕ → List GateSpec × ℕ
  | [], seen => ([], seen)
  | g :: gs, seen =>
    let (wires', seen1) := rewriteWiresFromThird w wNew g.wires seen
    let (gs', seen2) := rewriteGatesFromThird w wNew gs seen1
    (⟨g.kind, wires'⟩ :: gs', seen2)

lemma rewriteWiresFromThird_length (w wNew : ℕ) (xs : List ℕ) (seen : ℕ) :
    (rewriteWiresFromThird w wNew xs seen).1.length = xs.length := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    unfold rewriteWiresFromThird
    split_ifs <;> simp [ih]

lemma rewriteWiresFromThird_seen (w wNew : ℕ) (xs : List ℕ) (seen : ℕ) :
    (rewriteWiresFromThird w wNew xs seen).2 = seen + xs.count w := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    unfold rewriteWiresFromThird
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.count_cons_self, ih]
      omega
    · simp only [List.count_cons, beq_iff_eq, ite_eq_right hxw, ih, add_zero]

lemma rewriteWiresFromThird_bounds {w wNew N : ℕ} (hwNew : wNew < N)
    (xs : List ℕ) (hxs : ∀ u ∈ xs, u < N) (seen : ℕ) :
    ∀ u ∈ (rewriteWiresFromThird w wNew xs seen).1, u < N := by
  induction xs generalizing seen with
  | nil => intro u hu; simp [rewriteWiresFromThird] at hu
  | cons x xs ih =>
    intro u hu
    have hxN : x < N := hxs x (List.mem_cons_self ..)
    have hxsN : ∀ y ∈ xs, y < N := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    unfold rewriteWiresFromThird at hu
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · split_ifs <;> assumption
      · exact ih hxsN (seen + 1) u hrest
    · simp only [ite_eq_right hxw, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact hxN
      · exact ih hxsN seen u hrest

lemma rewriteWiresFromThird_count_other {w wNew u : ℕ} (huw : u ≠ w) (huNew : u ≠ wNew)
    (xs : List ℕ) (seen : ℕ) :
    (rewriteWiresFromThird w wNew xs seen).1.count u = xs.count u := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    unfold rewriteWiresFromThird
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.count_cons, beq_iff_eq, ite_eq_right (Ne.symm huw), ih (seen + 1)]
      by_cases hs : seen < 2 <;> simp [hs, Ne.symm huw, Ne.symm huNew]
    · simp only [ite_eq_right hxw, List.count_cons, ih seen]

lemma rewriteWiresFromThird_count_w {w wNew : ℕ} (hne : w ≠ wNew)
    (xs : List ℕ) (seen : ℕ) :
    (rewriteWiresFromThird w wNew xs seen).1.count w =
      min 2 (seen + xs.count w) - min 2 seen := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    unfold rewriteWiresFromThird
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.count_cons, beq_iff_eq]
      by_cases hs : seen < 2
      · simp only [ite_eq_left hs, ↓reduceIte, ih (seen + 1)]
        omega
      · simp only [ite_eq_right hs, ite_eq_right hne.symm, ih (seen + 1)]
        omega
    · simp only [ite_eq_right hxw, List.count_cons, beq_iff_eq, ih seen]
      omega

lemma rewriteWiresFromThird_count_wNew {w wNew : ℕ} (hne : w ≠ wNew)
    (xs : List ℕ) (hnot : wNew ∉ xs) (seen : ℕ) :
    (rewriteWiresFromThird w wNew xs seen).1.count wNew =
      (seen + xs.count w - 2) - (seen - 2) := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    have hx_ne : x ≠ wNew := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hxs_not : wNew ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    unfold rewriteWiresFromThird
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.count_cons, beq_iff_eq]
      by_cases hs : seen < 2
      · simp only [ite_eq_left hs, ite_eq_right hne, ih hxs_not (seen + 1)]
        omega
      · simp only [ite_eq_right hs, ↓reduceIte, ih hxs_not (seen + 1)]
        omega
    · simp only [ite_eq_right hxw, List.count_cons, beq_iff_eq, ite_eq_right hx_ne, ih hxs_not seen]
      omega

lemma rewriteWiresFromThird_map_agree {w wNew : ℕ} (xs : List ℕ) (seen : ℕ)
    (f : ℕ → Bool) (hfw : f wNew = f w) :
    (rewriteWiresFromThird w wNew xs seen).1.map f = xs.map f := by
  induction xs generalizing seen with
  | nil => simp [rewriteWiresFromThird]
  | cons x xs ih =>
    unfold rewriteWiresFromThird
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte, List.map_cons, ih (seen + 1)]
      congr 1
      split_ifs
      · rfl
      · exact hfw
    · simp only [ite_eq_right hxw, List.map_cons, ih seen]

lemma rewriteGatesFromThird_length (w wNew : ℕ) (gs : List GateSpec) (seen : ℕ) :
    (rewriteGatesFromThird w wNew gs seen).1.length = gs.length := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih => simp [rewriteGatesFromThird, ih]

lemma rewriteGatesFromThird_seen (w wNew : ℕ) (gs : List GateSpec) (seen : ℕ) :
    (rewriteGatesFromThird w wNew gs seen).2 = seen + (gs.map (fun g => g.wires.count w)).sum := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih =>
    simp only [rewriteGatesFromThird, ih, rewriteWiresFromThird_seen, List.map_cons, List.sum_cons]
    omega

lemma rewriteGatesFromThird_map_lengths (w wNew : ℕ) (gs : List GateSpec) (seen : ℕ) :
    (rewriteGatesFromThird w wNew gs seen).1.map (fun g => g.wires.length) =
      gs.map (fun g => g.wires.length) := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih =>
    simp only [rewriteGatesFromThird, List.map_cons, rewriteWiresFromThird_length, ih]

lemma rewriteGatesFromThird_arity (w wNew : ℕ) (gs : List GateSpec)
    (hA : ∀ g ∈ gs, g.wires.length = g.kind.arity) (seen : ℕ) :
    ∀ g ∈ (rewriteGatesFromThird w wNew gs seen).1, g.wires.length = g.kind.arity := by
  induction gs generalizing seen with
  | nil => intro g hg; simp [rewriteGatesFromThird] at hg
  | cons g₀ gs ih =>
    intro g hg
    simp only [rewriteGatesFromThird, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · rw [rewriteWiresFromThird_length]
      exact hA g₀ (List.mem_cons_self ..)
    · exact ih (fun x hx => hA x (List.mem_cons_of_mem _ hx)) _ g hrest

lemma rewriteGatesFromThird_bounds {w wNew N : ℕ} (hwNew : wNew < N) (gs : List GateSpec)
    (hB : ∀ g ∈ gs, ∀ u ∈ g.wires, u < N) (seen : ℕ) :
    ∀ g ∈ (rewriteGatesFromThird w wNew gs seen).1, ∀ u ∈ g.wires, u < N := by
  induction gs generalizing seen with
  | nil => intro g hg; simp [rewriteGatesFromThird] at hg
  | cons g₀ gs ih =>
    intro g hg u hu
    simp only [rewriteGatesFromThird, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · exact rewriteWiresFromThird_bounds hwNew g₀.wires (hB g₀ (List.mem_cons_self ..)) seen u hu
    · exact ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)) _ g hrest u hu

lemma rewriteGatesFromThird_count_other {w wNew u : ℕ} (huw : u ≠ w) (huNew : u ≠ wNew)
    (gs : List GateSpec) (seen : ℕ) :
    ((rewriteGatesFromThird w wNew gs seen).1.map (fun g => g.wires.count u)).sum =
      (gs.map (fun g => g.wires.count u)).sum := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih =>
    simp only [rewriteGatesFromThird, List.map_cons, List.sum_cons,
      rewriteWiresFromThird_count_other huw huNew, ih]

lemma rewriteGatesFromThird_count_w {w wNew : ℕ} (hne : w ≠ wNew)
    (gs : List GateSpec) (seen : ℕ) :
    ((rewriteGatesFromThird w wNew gs seen).1.map (fun g => g.wires.count w)).sum =
      min 2 (seen + (gs.map (fun g => g.wires.count w)).sum) - min 2 seen := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih =>
    simp only [rewriteGatesFromThird, List.map_cons, List.sum_cons,
      rewriteWiresFromThird_count_w hne, ih, rewriteWiresFromThird_seen]
    omega

lemma rewriteGatesFromThird_count_wNew {w wNew : ℕ} (hne : w ≠ wNew)
    (gs : List GateSpec) (hnot : ∀ g ∈ gs, wNew ∉ g.wires) (seen : ℕ) :
    ((rewriteGatesFromThird w wNew gs seen).1.map (fun g => g.wires.count wNew)).sum =
      (seen + (gs.map (fun g => g.wires.count w)).sum - 2) - (seen - 2) := by
  induction gs generalizing seen with
  | nil => simp [rewriteGatesFromThird]
  | cons g gs ih =>
    simp only [rewriteGatesFromThird, List.map_cons, List.sum_cons,
      rewriteWiresFromThird_count_wNew hne g.wires (hnot g (List.mem_cons_self ..)),
      ih (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), rewriteWiresFromThird_seen]
    omega

lemma rewriteGatesFromThird_getElem {w wNew : ℕ} (gs : List GateSpec) (seen : ℕ)
    (f : ℕ → Bool) (hfw : f wNew = f w) (i : ℕ) (hi : i < gs.length) :
    let g' := (rewriteGatesFromThird w wNew gs seen).1[i]'(by rw [rewriteGatesFromThird_length]; exact hi)
    g'.kind = gs[i].kind ∧ g'.wires.map f = gs[i].wires.map f := by
  induction gs generalizing seen i with
  | nil => cases hi
  | cons g₀ gs ih =>
    cases i with
    | zero =>
      dsimp only [rewriteGatesFromThird, List.getElem_cons_zero]
      exact ⟨rfl, rewriteWiresFromThird_map_agree g₀.wires seen f hfw⟩
    | succ i =>
      simp only [rewriteGatesFromThird, List.getElem_cons_succ]
      exact ih _ i (Nat.lt_of_succ_lt_succ hi)

/-- Single fanout-splitting step: splits wire `w` (keeping its first 2 occurrences and redirecting
all remaining occurrences to a fresh wire `D.nWires`) and appends one `eq2 [w, D.nWires]` gate. -/
def splitWireOnce (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) : CircuitDesc where
  P := D.P
  nWires := D.nWires + 1
  gates := (rewriteGatesFromThird w D.nWires D.gates 0).1 ++ [⟨.eq2, [w, D.nWires]⟩]
  hArity := by
    intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact rewriteGatesFromThird_arity w D.nWires D.gates D.hArity 0 g h1
    · rfl
  hBounds := by
    intro g hg u hu
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact rewriteGatesFromThird_bounds (Nat.lt_succ_self D.nWires) D.gates
        (fun g' hg' x hx => Nat.lt_succ_of_lt (D.hBounds g' hg' x hx)) 0 g h1 u hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> omega

lemma splitWireOnce_P (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) :
    (D.splitWireOnce w hw).P = D.P := rfl

lemma splitWireOnce_edgeCount (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) :
    (D.splitWireOnce w hw).edgeCount = D.edgeCount + 2 := by
  unfold splitWireOnce edgeCount
  simp [List.map_append, List.sum_append, rewriteGatesFromThird_map_lengths]

lemma splitWireOnce_maxGateArity_le (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) :
    (D.splitWireOnce w hw).maxGateArity ≤ max 2 D.maxGateArity := by
  rw [maxGateArity_le_iff]
  intro g hg
  unfold splitWireOnce at hg
  dsimp only at hg
  rw [List.mem_append, List.mem_singleton] at hg
  rcases hg with h1 | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    have hi' : i < D.gates.length := by rwa [rewriteGatesFromThird_length] at hi
    have hlen : ((rewriteGatesFromThird w D.nWires D.gates 0).1[i]'hi).wires.length =
        D.gates[i].wires.length := by
      have hmap := congrArg (fun l => l[i]?) (rewriteGatesFromThird_map_lengths w D.nWires D.gates 0)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at hmap
      exact hmap
    rw [hlen]
    exact le_trans (D.gate_length_le_maxGateArity (List.getElem_mem hi')) (le_max_right _ _)
  · exact le_trans (by decide : 2 ≤ 2) (le_max_left _ _)

lemma splitWireOnce_fanout_other (D : CircuitDesc) {w u : ℕ} (hw : w < D.nWires)
    (huw : u ≠ w) (huN : u ≠ D.nWires) :
    (D.splitWireOnce w hw).wireFanout u = D.wireFanout u := by
  unfold splitWireOnce wireFanout
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [rewriteGatesFromThird_count_other huw huN]
  simp [huw.symm, huN.symm]

lemma splitWireOnce_fanout_w (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires)
    (hfan : 4 ≤ D.wireFanout w) :
    (D.splitWireOnce w hw).wireFanout w = 3 := by
  unfold splitWireOnce wireFanout
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [rewriteGatesFromThird_count_w (Nat.ne_of_lt hw)]
  simp only [List.count_cons, beq_iff_eq, ite_eq_right (Nat.ne_of_gt hw), ↓reduceIte,
    List.count_nil, zero_add]
  unfold wireFanout at hfan
  omega

lemma splitWireOnce_fanout_new (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires)
    (hfan : 4 ≤ D.wireFanout w) :
    (D.splitWireOnce w hw).wireFanout D.nWires = D.wireFanout w - 1 := by
  unfold splitWireOnce wireFanout
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hnot : ∀ g ∈ D.gates, D.nWires ∉ g.wires := fun g hg hmem =>
    Nat.lt_irrefl _ (D.hBounds g hg D.nWires hmem)
  rw [rewriteGatesFromThird_count_wNew (Nat.ne_of_lt hw) D.gates hnot]
  simp only [List.count_cons, beq_iff_eq, ite_eq_right (Nat.ne_of_lt hw), ↓reduceIte,
    List.count_nil]
  unfold wireFanout at hfan
  omega

lemma splitWireOnce_allWiresUsed (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires)
    (hfan : 4 ≤ D.wireFanout w) (hCov : D.AllWiresUsed) :
    (D.splitWireOnce w hw).AllWiresUsed := by
  intro u hu
  change u < D.nWires + 1 at hu
  by_cases huN : u = D.nWires
  · subst huN
    rw [D.splitWireOnce_fanout_new hw hfan]
    omega
  · by_cases huw : u = w
    · subst huw
      rw [D.splitWireOnce_fanout_w hw hfan]
      omega
    · rw [D.splitWireOnce_fanout_other hw huw huN]
      exact hCov u (by omega)

lemma splitWireOnce_isIndicator (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires)
    (hInd : D.IsIndicator) :
    (D.splitWireOnce w hw).IsIndicator := by
  intro g hg
  unfold splitWireOnce at hg
  dsimp only at hg
  rw [List.mem_append, List.mem_singleton] at hg
  rcases hg with h1 | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    have hi' : i < D.gates.length := by rwa [rewriteGatesFromThird_length] at hi
    have hk := (rewriteGatesFromThird_getElem (w := w) (wNew := D.nWires) D.gates 0 (fun _ => false) rfl i hi').1
    rw [hk]
    exact hInd _ (List.getElem_mem hi')
  · rfl

lemma splitWireOnce_totalExcessFanout (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires)
    (hfan : 4 ≤ D.wireFanout w) :
    (D.splitWireOnce w hw).totalExcessFanout + 1 = D.totalExcessFanout := by
  unfold totalExcessFanout
  change ((List.range (D.nWires + 1)).map (fun u => (D.splitWireOnce w hw).wireFanout u - 3)).sum + 1 = _
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [D.splitWireOnce_fanout_new hw hfan]
  -- Compare sums over `List.range D.nWires` using Finset sums.
  have hsum_eq : ∀ (f : ℕ → ℕ), ((List.range D.nWires).map f).sum = ∑ u ∈ Finset.range D.nWires, f u := by
    intro f
    have : ∀ n, ((List.range n).map f).sum = ∑ u ∈ Finset.range n, f u := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ih]
    exact this D.nWires
  rw [hsum_eq, hsum_eq]
  have hwmem : w ∈ Finset.range D.nWires := Finset.mem_range.mpr hw
  rw [← Finset.add_sum_erase _ _ hwmem, ← Finset.add_sum_erase _ _ hwmem]
  have herase :
      ∑ u ∈ (Finset.range D.nWires).erase w, ((D.splitWireOnce w hw).wireFanout u - 3) =
      ∑ u ∈ (Finset.range D.nWires).erase w, (D.wireFanout u - 3) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_erase, Finset.mem_range] at hu
    rw [D.splitWireOnce_fanout_other hw hu.1 (Nat.ne_of_lt hu.2)]
  rw [herase, D.splitWireOnce_fanout_w hw hfan]
  omega

lemma splitWireOnce_evalWireSum (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires) :
    (D.splitWireOnce w hw).evalWireSum = D.evalWireSum := by
  classical
  let D' := D.splitWireOnce w hw
  have hDnW : D'.nWires = D.nWires + 1 := rfl
  let extend : (Fin D.nWires → Bool) → (Fin D'.nWires → Bool) :=
    fun val i => if h : i.val < D.nWires then val ⟨i.val, h⟩ else val ⟨w, hw⟩
  have hinj : Function.Injective extend := by
    intro v₁ v₂ heq
    funext i
    have h := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [extend, i.isLt] using h
  let img := Finset.univ.image extend
  -- Last gate of `D'` is `eq2 [w, D.nWires]`, so any assignment with `val D.nWires ≠ val w` gives 0.
  have hlast_idx : D.gates.length < D'.gates.length := by
    change D.gates.length < ((rewriteGatesFromThird w D.nWires D.gates 0).1 ++ [(⟨.eq2, [w, D.nWires]⟩ : GateSpec)]).length
    rw [List.length_append, rewriteGatesFromThird_length, List.length_singleton]
    omega
  have hlast_gate : D'.gates.get ⟨D.gates.length, hlast_idx⟩ = ⟨.eq2, [w, D.nWires]⟩ := by
    simp only [D', splitWireOnce, List.get_eq_getElem]
    rw [List.getElem_append_right (by rw [rewriteGatesFromThird_length])]
    simp [rewriteGatesFromThird_length]
  have hwD' : w < D'.nWires := Nat.lt_succ_of_lt hw
  have hND' : D.nWires < D'.nWires := Nat.lt_succ_self D.nWires
  have hvanish : ∀ val : Fin D'.nWires → Bool, val ∉ img →
      ∏ g : Fin D'.gates.length, evalGate D.P (D'.gates.get g).kind (D'.readGate val g) = 0 := by
    intro val hnot
    have hneq : val ⟨w, hwD'⟩ ≠ val ⟨D.nWires, hND'⟩ := by
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨fun i => val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, Finset.mem_univ _, ?_⟩
      funext i
      dsimp only [extend]
      by_cases hi : i.val < D.nWires
      · simp [hi]
      · rw [dite_eq_right hi]
        have hi_lt : i.val < D.nWires + 1 := i.isLt
        have hiN : i = ⟨D.nWires, hND'⟩ := Fin.ext (by dsimp only; omega)
        rw [hiN, heq]
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨D.gates.length, hlast_idx⟩)
    rw [D'.readGate_eq_map, hlast_gate]
    simp only [List.map_cons, List.map_nil, dite_eq_left hwD', dite_eq_left hND', evalGate,
      ite_eq_right hneq]
  unfold evalWireSum
  change ∑ val : Fin D'.nWires → Bool,
      ∏ g : Fin D'.gates.length, evalGate D.P (D'.gates.get g).kind (D'.readGate val g) =
      ∑ val : Fin D.nWires → Bool,
        ∏ g : Fin D.gates.length, evalGate D.P (D.gates.get g).kind (D.readGate val g)
  rw [show (∑ val : Fin D'.nWires → Bool,
      ∏ g : Fin D'.gates.length, evalGate D.P (D'.gates.get g).kind (D'.readGate val g)) =
      ∑ val ∈ img,
        ∏ g : Fin D'.gates.length, evalGate D.P (D'.gates.get g).kind (D'.readGate val g) from
    (Finset.sum_subset (Finset.subset_univ img) (fun val _ hval => hvanish val hval)).symm]
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro val _
  have hlenD' : D'.gates.length = D.gates.length + 1 := by
    simp [D', splitWireOnce, rewriteGatesFromThird_length]
  have hreidx :
      (∏ g : Fin D'.gates.length, evalGate D.P (D'.gates.get g).kind (D'.readGate (extend val) g)) =
      ∏ g : Fin (D.gates.length + 1),
        evalGate D.P (D'.gates.get (g.cast hlenD'.symm)).kind
          (D'.readGate (extend val) (g.cast hlenD'.symm)) :=
    Fintype.prod_equiv (finCongr hlenD') _ _ (fun g => by simp [finCongr])
  rw [hreidx, Fin.prod_univ_castSucc]
  -- Last gate evaluates to `1` on `extend val`.
  have hlast_one :
      evalGate D.P (D'.gates.get ((Fin.last D.gates.length).cast hlenD'.symm)).kind
        (D'.readGate (extend val) ((Fin.last D.gates.length).cast hlenD'.symm)) = 1 := by
    have hidx : (Fin.last D.gates.length).cast hlenD'.symm = ⟨D.gates.length, hlast_idx⟩ :=
      Fin.ext rfl
    rw [hidx, D'.readGate_eq_map, hlast_gate]
    simp [extend, hw, hwD', hND', evalGate]
  rw [hlast_one, mul_one]
  apply Finset.prod_congr rfl
  intro g _
  rw [D'.readGate_eq_map, D.readGate_eq_map]
  have hg_lt : g.val < (rewriteGatesFromThird w D.nWires D.gates 0).1.length := by
    rw [rewriteGatesFromThird_length]; exact g.isLt
  have hget : D'.gates.get (g.castSucc.cast hlenD'.symm) =
      (rewriteGatesFromThird w D.nWires D.gates 0).1[g.val]'hg_lt := by
    rw [List.get_eq_getElem]
    have hval : (g.castSucc.cast hlenD'.symm).val = g.val := rfl
    simp only [hval]
    change ((rewriteGatesFromThird w D.nWires D.gates 0).1 ++ [(⟨.eq2, [w, D.nWires]⟩ : GateSpec)])[g.val]'(by
      rw [List.length_append]; omega) = _
    rw [List.getElem_append_left hg_lt]
  rw [hget]
  let f : ℕ → Bool := fun idx => if h : idx < D'.nWires then extend val ⟨idx, h⟩ else false
  have hfw : f D.nWires = f w := by
    simp [f, extend, hw, hwD', hND']
  have hrew := rewriteGatesFromThird_getElem D.gates 0 f hfw g.val g.isLt
  have hf_eq : ∀ idx ∈ D.gates[g.val].wires,
      f idx = (if h : idx < D.nWires then val ⟨idx, h⟩ else false) := by
    intro idx hmem
    have hlt : idx < D.nWires := D.hBounds _ (List.getElem_mem _) idx hmem
    have hlt' : idx < D'.nWires := Nat.lt_succ_of_lt hlt
    simp [f, extend, hlt, hlt']
  have hmap_eq : D.gates[g.val].wires.map f =
      D.gates[g.val].wires.map (fun idx => if h : idx < D.nWires then val ⟨idx, h⟩ else false) :=
    List.map_congr_left hf_eq
  rw [hrew.1]
  change evalGate D.P D.gates[g.val].kind _ = _
  rw [show ((rewriteGatesFromThird w D.nWires D.gates 0).1[g.val]'hg_lt).wires.map
      (fun idx => if h : idx < D'.nWires then extend val ⟨idx, h⟩ else false) =
      ((rewriteGatesFromThird w D.nWires D.gates 0).1[g.val]'hg_lt).wires.map f from rfl]
  rw [hrew.2, hmap_eq]
  rfl

/-- Find the first wire `w < D.nWires` with `4 ≤ D.wireFanout w`, if one exists. -/
def findHighFanoutWire (D : CircuitDesc) : Option { w : ℕ // w < D.nWires ∧ 4 ≤ D.wireFanout w } :=
  let rec go (w : ℕ) : Option { u : ℕ // u < D.nWires ∧ 4 ≤ D.wireFanout u } :=
    if h : w < D.nWires then
      if h4 : 4 ≤ D.wireFanout w then some ⟨w, h, h4⟩
      else go (w + 1)
    else none
  termination_by D.nWires - w
  go 0

private lemma findHighFanoutWire_go_none (D : CircuitDesc) :
    ∀ k, findHighFanoutWire.go D k = none → ∀ w, k ≤ w → w < D.nWires → D.wireFanout w ≤ 3 := by
  intro k
  induction hn : D.nWires - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    intro hnone w hkw hw
    unfold findHighFanoutWire.go at hnone
    rw [dite_eq_left (lt_of_le_of_lt hkw hw)] at hnone
    split_ifs at hnone with h4
    by_cases hkeq : w = k
    · subst hkeq; omega
    · exact ih (D.nWires - (k + 1)) (by omega) (k + 1) rfl hnone w (by omega) hw

lemma findHighFanoutWire_none_iff (D : CircuitDesc) :
    D.findHighFanoutWire = none → D.maxWireFanout ≤ 3 := by
  intro hnone
  rw [D.maxWireFanout_le_iff]
  intro w hw
  exact findHighFanoutWire_go_none D 0 hnone w (Nat.zero_le w) hw

/-- Normalize wire fanout to `≤ 3` by repeatedly applying `splitWireOnce`. -/
def normalizeFanout (D : CircuitDesc) : CircuitDesc :=
  match h : D.findHighFanoutWire with
  | none => D
  | some ⟨w, hw, h4⟩ =>
    have hdec : (D.splitWireOnce w hw).totalExcessFanout < D.totalExcessFanout := by
      have := D.splitWireOnce_totalExcessFanout hw h4
      omega
    normalizeFanout (D.splitWireOnce w hw)
termination_by D.totalExcessFanout

theorem normalizeFanout_P (D : CircuitDesc) : D.normalizeFanout.P = D.P := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · rfl
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      exact ih _ (by omega) _ rfl

theorem normalizeFanout_maxWireFanout_le (D : CircuitDesc) :
    D.normalizeFanout.maxWireFanout ≤ 3 := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · rename_i hnone; exact D.findHighFanoutWire_none_iff hnone
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      exact ih _ (by omega) _ rfl

theorem normalizeFanout_maxGateArity_le (D : CircuitDesc) :
    D.normalizeFanout.maxGateArity ≤ max 2 D.maxGateArity := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    rw [normalizeFanout]
    split
    · exact le_max_right _ _
    · rename_i w hw h4 _
      dsimp only
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      have h1 := ih _ (by omega) (D.splitWireOnce w hw) rfl
      have h2 := D.splitWireOnce_maxGateArity_le w hw
      omega

theorem normalizeFanout_allWiresUsed (D : CircuitDesc) (hCov : D.AllWiresUsed) :
    D.normalizeFanout.AllWiresUsed := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · exact hCov
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      exact ih _ (by omega) _ (D.splitWireOnce_allWiresUsed hw h4 hCov) rfl

theorem normalizeFanout_isIndicator (D : CircuitDesc) (hInd : D.IsIndicator) :
    D.normalizeFanout.IsIndicator := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · exact hInd
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      exact ih _ (by omega) _ (D.splitWireOnce_isIndicator hw hInd) rfl

private lemma normalizeFanout_evalWireSum_heq (D : CircuitDesc) :
    HEq D.normalizeFanout.evalWireSum D.evalWireSum := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    rw [normalizeFanout]
    split
    · exact HEq.rfl
    · rename_i w hw h4 _
      dsimp only
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      have h1 := ih _ (by omega) (D.splitWireOnce w hw) rfl
      have h2 : HEq (D.splitWireOnce w hw).evalWireSum D.evalWireSum :=
        heq_of_eq (D.splitWireOnce_evalWireSum hw)
      exact h1.trans h2

theorem normalizeFanout_evalWireSum (D : CircuitDesc) :
    D.normalizeFanout.evalWireSum = cast (by rw [D.normalizeFanout_P]) D.evalWireSum :=
  eq_of_heq ((D.normalizeFanout_evalWireSum_heq).trans (cast_heq _ _).symm)

theorem normalizeFanout_edgeCount_eq (D : CircuitDesc) :
    D.normalizeFanout.edgeCount = D.edgeCount + 2 * D.totalExcessFanout := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · rename_i hnone
      have hle := D.findHighFanoutWire_none_iff hnone
      have h0 : D.totalExcessFanout = 0 := by
        unfold totalExcessFanout
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have := (D.maxWireFanout_le_iff 3).mp hle w (List.mem_range.mp hw)
        omega
      omega
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      have h1 := ih _ (by omega) (D.splitWireOnce w hw) rfl
      rw [h1, D.splitWireOnce_edgeCount]
      omega

lemma sum_wireFanout_eq_edgeCount (D : CircuitDesc) :
    ((List.range D.nWires).map (fun w => D.wireFanout w)).sum = D.edgeCount := by
  -- Both sides count `D.edgeEndpoints.length` via `degL_toConcreteBTN`.
  have h1 : ((List.range D.nWires).map (fun w => D.wireFanout w)).sum =
      ∑ w : Fin D.nWires, (D.toConcreteBTN).degL w := by
    have hrange : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Fin.sum_univ_castSucc, ih]
        rfl
    rw [hrange]
    apply Finset.sum_congr rfl
    intro w _
    exact (D.degL_toConcreteBTN w).symm
  rw [h1]
  have h2 : ∑ w : Fin (D.toConcreteBTN).nL, (D.toConcreteBTN).degL w = (D.toConcreteBTN).edgeCount := by
    classical
    unfold Model.ConcreteBTN.degL Model.ConcreteBTN.incL Model.ConcreteBTN.edgeCount
    have hcard : ∀ w : Fin (D.toConcreteBTN).nL,
        ((List.finRange (D.toConcreteBTN).nE).filter (fun e => (D.toConcreteBTN).leftEnd e = w)).length =
        (Finset.univ.filter (fun e : Fin (D.toConcreteBTN).nE => (D.toConcreteBTN).leftEnd e = w)).card := by
      intro w
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext e
      simp
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion
          (fun w : Fin (D.toConcreteBTN).nL =>
            Finset.univ.filter (fun e : Fin (D.toConcreteBTN).nE => (D.toConcreteBTN).leftEnd e = w)) =
          Finset.univ := by
        ext e
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  change (∑ w : Fin (D.toConcreteBTN).nL, (D.toConcreteBTN).degL w) = D.edgeCount
  rw [h2, D.edgeCount_toConcreteBTN]

theorem normalizeFanout_edgeCount_le (D : CircuitDesc) :
    D.normalizeFanout.edgeCount ≤ 3 * D.edgeCount := by
  rw [D.normalizeFanout_edgeCount_eq]
  have hex : D.totalExcessFanout ≤ D.edgeCount := by
    rw [← D.sum_wireFanout_eq_edgeCount]
    unfold totalExcessFanout
    have hle : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h a (List.mem_cons_self ..))
          (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact hle (List.range D.nWires) _ _ (fun _ _ => Nat.sub_le _ _)
  omega

theorem normalizeFanout_maxDegree_le (D : CircuitDesc) :
    (D.normalizeFanout.toConcreteBTN).maxDegree ≤ max 3 D.maxGateArity := by
  rw [D.normalizeFanout.maxDegree_toConcreteBTN]
  have h1 := D.normalizeFanout_maxWireFanout_le
  have h2 := D.normalizeFanout_maxGateArity_le
  omega

theorem normalizeFanout_contraction (D : CircuitDesc) (hCov : D.AllWiresUsed) :
    (D.normalizeFanout.toConcreteBTN).contraction =
      cast (by rw [D.normalizeFanout_P]) (D.toConcreteBTN).contraction := by
  rw [D.normalizeFanout.contraction_eq_wire_sum (D.normalizeFanout_allWiresUsed hCov),
    D.contraction_eq_wire_sum hCov, D.normalizeFanout_evalWireSum]

end CircuitDesc

end PrimeDirichletTM2.BTNMath
