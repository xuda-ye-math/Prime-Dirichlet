import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bipartite Boolean Tensor Networks (Definition 2)

Pure-Mathlib formalization of Definition 2 (`def:btn`, Eq. (5.1)) of `Paper/main.tex` using
canonical finite vertex and edge index sets `Fin nL`, `Fin nR`, `Fin nE`.
-/

open Finset BigOperators

namespace PrimeDirichletTM2.Model

/-- **Definition 2 (`def:btn`)**: a finite bipartite Boolean tensor network over `ZMod (2 ^ P)`
with canonical left vertices `Fin nL`, right vertices `Fin nR`, and edges `Fin nE`. -/
structure ConcreteBTN (P : ℕ) where
  nL : ℕ
  nR : ℕ
  nE : ℕ
  leftEnd : Fin nE → Fin nL
  rightEnd : Fin nE → Fin nR
  tensorL : ∀ v : Fin nL,
    (Fin ((List.finRange nE).filter (fun e => leftEnd e = v)).length → Bool) → ZMod (2 ^ P)
  tensorR : ∀ v : Fin nR,
    (Fin ((List.finRange nE).filter (fun e => rightEnd e = v)).length → Bool) → ZMod (2 ^ P)

namespace ConcreteBTN

variable {P : ℕ} (N : ConcreteBTN P)

/-- Ordered list of edges incident to left vertex `v`. -/
def incL (v : Fin N.nL) : List (Fin N.nE) :=
  (List.finRange N.nE).filter (fun e => N.leftEnd e = v)

/-- Ordered list of edges incident to right vertex `v`. -/
def incR (v : Fin N.nR) : List (Fin N.nE) :=
  (List.finRange N.nE).filter (fun e => N.rightEnd e = v)

/-- Degree of left vertex `v`. -/
def degL (v : Fin N.nL) : ℕ := (N.incL v).length

/-- Degree of right vertex `v`. -/
def degR (v : Fin N.nR) : ℕ := (N.incR v).length

/-- Number of edges `|E(G)|`. -/
def edgeCount : ℕ := N.nE

/-- Maximum degree `Δ(G) = max_{v ∈ V} deg(v)`. -/
def maxDegree : ℕ :=
  max (Finset.univ.sup (fun v : Fin N.nL => N.degL v))
      (Finset.univ.sup (fun v : Fin N.nR => N.degR v))

/-- Restriction of a Boolean edge assignment `x : Fin nE → Bool` to the ordered incident edges
of left vertex `v`. -/
def restrictL (x : Fin N.nE → Bool) (v : Fin N.nL) : Fin (N.incL v).length → Bool :=
  fun i => x ((N.incL v).get i)

/-- Restriction of a Boolean edge assignment `x : Fin nE → Bool` to the ordered incident edges
of right vertex `v`. -/
def restrictR (x : Fin N.nE → Bool) (v : Fin N.nR) : Fin (N.incR v).length → Bool :=
  fun i => x ((N.incR v).get i)

/-- **Contraction value** `Z(N) ∈ ZMod (2 ^ P)` (Paper Eq. (5.1)):
`∑_{x : Fin nE → Bool} (∏_{v ∈ V_L} T_v(x|_{δ(v)})) * (∏_{v ∈ V_R} T_v(x|_{δ(v)}))`. -/
def contraction : ZMod (2 ^ P) :=
  ∑ x : Fin N.nE → Bool,
    (∏ v : Fin N.nL, N.tensorL v (N.restrictL x v)) *
    (∏ v : Fin N.nR, N.tensorR v (N.restrictR x v))

/-- Canonical flat graph description `(P, nL, nR, [(leftEnd e, rightEnd e) | e < nE])` encoded as
a list of natural numbers for `UniformPolyTimeBTNFamTM2.adjMachine`. -/
def graphNatList : List ℕ :=
  [P, N.nL, N.nR, N.nE] ++
    (List.finRange N.nE).flatMap (fun e => [(N.leftEnd e).val, (N.rightEnd e).val])

end ConcreteBTN

end PrimeDirichletTM2.Model
