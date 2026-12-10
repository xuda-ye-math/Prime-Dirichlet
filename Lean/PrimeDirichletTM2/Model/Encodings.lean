import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs

/-!
# Binary Encodings and Input Domains

Pure-Mathlib definitions of the input domains and exact-width `M`-padded binary encodings used by
every `Turing.FinTM2` machine in `PrimeDirichletTM2`.

Multi-parameter inputs (`(N, k)`, `(N, q, k)`, `(N, N₀)`, `(N, a, b, M)`) are padded to exact
bit-width `M` (or `(2 r + 1) (M + 1) + r` for fixed `r ≥ 1`) so that the encoded input length
uniquely determines the bit-length parameter `M` with no length collisions.
-/

open Turing Computability

namespace PrimeDirichletTM2.Model

/-- Binary bit-length `M := ⌊log₂ N⌋ + 1` (Paper Section 3). -/
def bitLen (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- Fixed-width LSB-first binary word of exact length `w`. -/
def fixedWidthBits (w n : ℕ) : List Bool :=
  (List.range w).map (fun j => n.testBit j)

/-- Standard Mathlib LSB-first binary encoding of `ℕ`. -/
abbrev natBitEnc : ℕ → List Bool := encodingNatBool.encode

/-- Canonical LSB-first signed binary encoding of `ℤ`: sign bit (`true` iff negative) followed by
`encodingNatBool.encode z.natAbs`. -/
def intBitEnc (z : ℤ) : List Bool :=
  decide (z < 0) :: encodingNatBool.encode z.natAbs

/-- Canonical binary encoding of `Option ℕ`: `[false]` for `none`, `true :: natBitEnc n` for `some n`. -/
def optionNatBitEnc : Option ℕ → List Bool
  | none => [false]
  | some n => true :: encodingNatBool.encode n

/-- Canonical encoding of `ℕ × ℕ` over `Option Bool` using `none` as a separator. -/
def natPairEnc (p : ℕ × ℕ) : List (Option Bool) :=
  (encodingNatBool.encode p.1).map some ++ [none] ++ (encodingNatBool.encode p.2).map some

/-- Canonical encoding of `Option (ℕ × ℕ)` over `Option Bool`. -/
def optionNatPairEnc : Option (ℕ × ℕ) → List (Option Bool)
  | none => []
  | some p => some true :: natPairEnc p

/-- Canonical reduced encoding of `ℚ` over `Option Bool`: `(sign, |num|)` then `none` then `den`. -/
def ratEnc (q : ℚ) : List (Option Bool) :=
  (intBitEnc q.num).map some ++ [none] ++ (encodingNatBool.encode q.den).map some

/-- Canonical encoding of a list of natural numbers over `Option Bool` (`none`-terminated). -/
def natListEnc (xs : List ℕ) : List (Option Bool) :=
  xs.flatMap (fun x => (encodingNatBool.encode x).map some ++ [none])

/-! ## Valid Input Domains and Exact-Width `M`-Padded Encodings -/

/-- Valid input `(N, k)` for Theorems 1 and 2: `2 ≤ N`, `1 ≤ k < N`, `Nat.Coprime k N`. -/
structure APInput where
  N : ℕ
  k : ℕ
  hN : 2 ≤ N
  hk1 : 1 ≤ k
  hkN : k < N
  hcop : Nat.Coprime k N

/-- Exact bit-width `M := ⌊log₂ N⌋ + 1` of an `APInput`. -/
def APInput.M (x : APInput) : ℕ := bitLen x.N

/-- Exact-width `M`-padded encoding of `(N, k)` over `Bool × Bool`: length equals `x.M` exactly. -/
def encodeAPInput (x : APInput) : List (Bool × Bool) :=
  (List.range x.M).map (fun j => (x.N.testBit j, x.k.testBit j))

/-- Valid input `(N, q, k)` for Corollary 4 (`π(N; q, k)`): `2 ≤ N`, `1 ≤ q`, `1 ≤ k ≤ q`. -/
structure PiAPInput where
  N : ℕ
  q : ℕ
  k : ℕ
  hN : 2 ≤ N
  hq : 1 ≤ q
  hk1 : 1 ≤ k
  hkq : k ≤ q

/-- Bit-length parameter `M := max 3 (⌊log₂ max(N, q)⌋ + 1)` of Corollary 4. -/
def PiAPInput.M (x : PiAPInput) : ℕ := max 3 (bitLen (max x.N x.q))

/-- Exact-width `M`-padded encoding of `(N, q, k)` over `Bool × Bool × Bool`: length equals `x.M`. -/
def encodePiAPInput (x : PiAPInput) : List (Bool × Bool × Bool) :=
  (List.range x.M).map (fun j => (x.N.testBit j, x.q.testBit j, x.k.testBit j))

/-- Valid input `N ≥ 2` for Corollary 5 and Remark 1. -/
structure NatGe2 where
  N : ℕ
  hN : 2 ≤ N

/-- Bit-length parameter `M := max 3 (⌊log₂ N⌋ + 1)` for `NatGe2`. -/
def NatGe2.M (x : NatGe2) : ℕ := max 3 (bitLen x.N)

/-- Exact-width binary encoding of `NatGe2`: `fixedWidthBits x.M x.N` has length `x.M`. -/
def encodeNatGe2 (x : NatGe2) : List Bool :=
  fixedWidthBits x.M x.N

/-- Valid even input `N ≥ 4` for Corollary 6 (`G(N)` and least Goldbach pair). -/
structure EvenGe4 where
  N : ℕ
  hN : 4 ≤ N
  hEven : Even N

/-- Bit-length parameter `M := ⌊log₂ N⌋ + 1` (automatically `≥ 3` for `N ≥ 4`). -/
def EvenGe4.M (x : EvenGe4) : ℕ := bitLen x.N

/-- Exact-width binary encoding of `EvenGe4`: length equals `x.M`. -/
def encodeEvenGe4 (x : EvenGe4) : List Bool :=
  fixedWidthBits x.M x.N

/-- Valid input `(N, N₀)` for Corollary 6 prefix count `G(N; N₀)`: even `N ≥ 4`, `2 ≤ N₀ ≤ N / 2`. -/
structure GoldbachPrefixInput where
  N : ℕ
  N₀ : ℕ
  hN : 4 ≤ N
  hEven : Even N
  hN₀_lo : 2 ≤ N₀
  hN₀_hi : N₀ ≤ N / 2

/-- Bit-length parameter `M := ⌊log₂ N⌋ + 1` for `GoldbachPrefixInput`. -/
def GoldbachPrefixInput.M (x : GoldbachPrefixInput) : ℕ := bitLen x.N

/-- Exact-width `M`-padded encoding of `(N, N₀)` over `Bool × Bool`: length equals `x.M`. -/
def encodeGoldbachPrefixInput (x : GoldbachPrefixInput) : List (Bool × Bool) :=
  (List.range x.M).map (fun j => (x.N.testBit j, x.N₀.testBit j))

/-- **Definition 5 (`def:affine-counts`)**: specification of `r` coupled affine forms
`a_i n + b_i` over `1 ≤ n ≤ N` with bit-length bound `M ≥ 3` obeying `max_i (a_i N + |b_i|) ≤ 2^M`. -/
structure AffineSpec (r : ℕ) where
  a : Fin r → ℕ
  ha_pos : ∀ i : Fin r, 0 < a i
  b : Fin r → ℤ
  N : ℕ
  hN_pos : 1 ≤ N
  M : ℕ
  hM_ge : 3 ≤ M
  hbound : ∀ i : Fin r, (a i * N : ℤ) + |b i| ≤ (2 ^ M : ℤ)

/-- Exact-width `(M + 1)`-padded encoding of `AffineSpec r` over `Bool`:
length equals `(2 * r + 1) * (x.M + 1) + r` exactly, uniquely determining `x.M` for fixed `r`. -/
def encodeAffineSpec {r : ℕ} (x : AffineSpec r) : List Bool :=
  fixedWidthBits (x.M + 1) x.N ++
    (List.finRange r).flatMap (fun i =>
      fixedWidthBits (x.M + 1) (x.a i) ++
        [decide (x.b i < 0)] ++
        fixedWidthBits (x.M + 1) (x.b i).natAbs)

end PrimeDirichletTM2.Model
