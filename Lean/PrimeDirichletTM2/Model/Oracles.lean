import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PrimeDirichletTM2.Model.TimeAndWorkSpace
import PrimeDirichletTM2.Model.InputOutputDiscipline
import PrimeDirichletTM2.Model.BTNModel
import PrimeDirichletTM2.Model.TargetFunctions

/-!
# External Oracles and Classical Analytic Hypotheses

Collects every external assumption used anywhere in `PrimeDirichletTM2` in one transparent,
pure-Mathlib file:

1. **Oracle 1 (GRH, `ora:grh`)**: `RiemannZetaZerosOnLine` and `DirichletLZerosOnLine` (verbatim
   Mathlib types matching `grh-lean/grh-compact/src/Statements.lean`), together with the explicit
   classical analytic bridge `GRHAnalyticConsequences` (Bach–Sorenson 1996, Lamzouri–Li–
   Soundararajan 2015, Miller 1976 / Bach 1990).
2. **Oracle 2 (Linear-Precision BTN Contraction, `ora:btn`)**: `UniformPolyTimeBTNFamTM2`
   (carrying genuine `Turing.FinTM2` + `TM2IODiscipline` machines `adjMachine` and `tensorMachine`,
   nonempty bipartite multigraphs with polynomial vertex count) and `BTNOracleTM2` (requiring ONE
   fixed `Turing.FinTM2` + `TM2IODiscipline` contraction machine per admissible family obeying
   `|E(G)| ≤ C * s`, `Δ(G) ≤ ⌈s^(9/10)⌉`, and **linear precision `1 ≤ P ≤ C * s`**, with family-
   and `C`-dependent exponential/polynomial constants matching Paper Eq. (5.2)).
3. **Unconditional Linnik bound (`UnconditionalLinnik5`)**: Xylouris (2018), `p(N, k) ≤ C₀ N^5`.
4. **Trapezoidal quadrature error bounds (`TrefethenWeidemanInterface`)**: Trefethen–Weideman
   (2014), Theorems 3.2 and 5.1.
-/

open Turing Computability MeasureTheory

namespace PrimeDirichletTM2.Model

/-! ## 1. Oracle 1: Generalized Riemann Hypothesis & Classical Consequences -/

/-- Riemann Hypothesis for `ζ(s)` (matching `grh-lean/grh-compact/src/Statements.lean`). -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Dirichlet GRH for all `L(s, χ)` (matching `grh-lean/grh-compact/src/Statements.lean`). -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Classical explicit analytic consequences of Oracle 1 used in Section 4.1:
- Bach–Sorenson (1996): `p(N, k) < 2 (N log N)^2` for all coprime `1 ≤ k < N` (`N ≥ 2`);
- Lamzouri–Li–Soundararajan (2015): `p(N, k) ≤ (φ(N) log N)^2` for `N > 3`;
- Miller (1976) / Bach (1990): proper-subgroup witness bound `b < 2 (log n)^2` for odd composite `n > 2`. -/
structure DirichletGRHConsequences : Prop where
  linnik_bach_sorenson :
    ∀ (N k : ℕ) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N),
      (leastPrimeAP N k hN hcop : ℝ) < 2 * ((N : ℝ) * Real.log N) ^ 2
  linnik_lls :
    ∀ (N k : ℕ) (hN : 3 < N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N),
      (leastPrimeAP N k (by omega) hcop : ℝ) ≤ ((Nat.totient N : ℝ) * Real.log N) ^ 2
  miller_bach_subgroup :
    ∀ n : ℕ, 2 < n → Odd n → ¬ n.Prime →
      ∃ G : Subgroup (ZMod n)ˣ, G < ⊤ ∧
        (∀ a : ℕ, Nat.Coprime a n → StrongProbablePrime n a → RepresentedInSubgroup n G a) ∧
        (∃ b : ℕ, 1 ≤ b ∧ (b : ℝ) < 2 * (Real.log n) ^ 2 ∧ ¬ RepresentedInSubgroup n G b)

/-- Explicit analytic bridge from Oracle 1 (`RiemannZetaZerosOnLine` + `DirichletLZerosOnLine`)
to its classical number-theoretic consequences. -/
def GRHAnalyticBridge : Prop :=
  RiemannZetaZerosOnLine → DirichletLZerosOnLine → DirichletGRHConsequences

/-! ## 2. Oracle 2: Subexponential Bipartite BTN Contraction on `Turing.FinTM2` -/

/-- Canonical query encoding `(inst, isRight, vertexIdx, incidentBits)` over `Option Bool`
for local tensor evaluation in `UniformPolyTimeBTNFamTM2`. -/
def encodeTensorQuery (instBits : List Bool) (isRight : Bool) (v : ℕ) (y : List Bool) :
    List (Option Bool) :=
  instBits.map some ++ [none, some isRight, none] ++
    (encodingNatBool.encode v).map some ++ [none] ++ y.map some

/-- A uniformly polynomial-time evaluable family of bipartite BTNs indexed by an instance type
`α` with bit-string encoding `eInst : α → List Bool` (Paper Definition 2).

Both the graph incidence description (`adjMachine`) and every local tensor entry (`tensorMachine`)
are computed by genuine deterministic `Turing.FinTM2` machines satisfying `TM2IODiscipline` in
per-instance `poly(size a)` bit time and working space. -/
structure UniformPolyTimeBTNFamTM2 (α : Type) (eInst : α → List Bool) where
  /-- Size parameter `s = size a ≥ 2`. -/
  size : α → ℕ
  size_ge_two : ∀ a, 2 ≤ size a
  /-- Anti-cheat input length bound `(eInst a).length ≤ poly(size a)`. -/
  inLenC : ℕ
  inLenD : ℕ
  inLen_le : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD
  /-- Ring bit-precision `P a ≥ 1`. -/
  P : α → ℕ
  P_pos : ∀ a, 1 ≤ P a
  /-- Concrete bipartite BTN for each instance `a`. -/
  net : ∀ a : α, ConcreteBTN (P a)
  /-- Nonempty finite bipartite multigraph (Paper Definition 2). -/
  net_nonempty : ∀ a, 0 < (net a).nL + (net a).nR
  /-- Polynomial vertex count bound `|V(G)| ≤ poly(size a)` (ensuring explicit adjacency-list
  enumeration in `poly(size a)` time). -/
  vC : ℕ
  vD : ℕ
  vCount_le : ∀ a, (net a).nL + (net a).nR ≤ vC * (size a) ^ vD
  /-- Genuine `FinTM2` computing the graph incidence description `(P, nL, nR, nE, endpoints)`. -/
  adjMachine : TM2ComputableAux Bool (Option Bool)
  adjIO : TM2IODiscipline adjMachine.tm
  adjTimeC : ℕ
  adjTimeD : ℕ
  adjSpaceC : ℕ
  adjSpaceD : ℕ
  adjRuns :
    ∀ a : α,
      TM2OutputsInTimeSpace adjMachine.tm
        (List.map adjMachine.inputAlphabet.invFun (eInst a))
        (some (List.map adjMachine.outputAlphabet.invFun (natListEnc (net a).graphNatList)))
        (adjTimeC * (size a) ^ adjTimeD)
        (adjSpaceC * (size a) ^ adjSpaceD)
  /-- Genuine `FinTM2` computing every local tensor entry `T_v(y).val` (left or right side). -/
  tensorMachine : TM2ComputableAux (Option Bool) Bool
  tensorIO : TM2IODiscipline tensorMachine.tm
  tensorTimeC : ℕ
  tensorTimeD : ℕ
  tensorSpaceC : ℕ
  tensorSpaceD : ℕ
  tensorRunsL :
    ∀ (a : α) (v : Fin (net a).nL) (y : Fin ((net a).incL v).length → Bool),
      TM2OutputsInTimeSpace tensorMachine.tm
        (List.map tensorMachine.inputAlphabet.invFun
          (encodeTensorQuery (eInst a) false v.val ((List.finRange _).map y)))
        (some (List.map tensorMachine.outputAlphabet.invFun
          (encodingNatBool.encode ((net a).tensorL v y).val)))
        (tensorTimeC * (size a) ^ tensorTimeD)
        (tensorSpaceC * (size a) ^ tensorSpaceD)
  tensorRunsR :
    ∀ (a : α) (v : Fin (net a).nR) (y : Fin ((net a).incR v).length → Bool),
      TM2OutputsInTimeSpace tensorMachine.tm
        (List.map tensorMachine.inputAlphabet.invFun
          (encodeTensorQuery (eInst a) true v.val ((List.finRange _).map y)))
        (some (List.map tensorMachine.outputAlphabet.invFun
          (encodingNatBool.encode ((net a).tensorR v y).val)))
        (tensorTimeC * (size a) ^ tensorTimeD)
        (tensorSpaceC * (size a) ^ tensorSpaceD)

/-- **Oracle 2 (`ora:btn`, Paper Eq. (5.2))**: for every uniformly polynomial-time evaluable
bipartite BTN family `F` and fixed `C > 0` obeying `|E(G)| ≤ C * s`, `Δ(G) ≤ ⌈s^(9/10)⌉`, and
**linear bit-precision** `1 ≤ P ≤ C * s`, there exists ONE fixed `Turing.FinTM2` machine `M`
with `TM2IODiscipline M.tm` computing `Z(F.net a).val` in per-instance bit time
`A_t * s^d_t * 2^(c_t * s / √(log s))` and working space `A_s * s^d_s` (with constants depending
only on `C` and the family's polynomial evaluation bounds). -/
def BTNOracleTM2 : Prop :=
  ∀ (α : Type) (eInst : α → List Bool) (F : UniformPolyTimeBTNFamTM2 α eInst) (C : ℝ),
    0 < C →
    (∀ a : α, ((F.net a).edgeCount : ℝ) ≤ C * (F.size a : ℝ)) →
    (∀ a : α, (F.net a).maxDegree ≤ ⌈((F.size a : ℝ) ^ (9 / 10 : ℝ))⌉₊) →
    (∀ a : α, (F.P a : ℝ) ≤ C * (F.size a : ℝ)) →
    ∃ (M : TM2ComputableAux Bool Bool) (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      TM2IODiscipline M.tm ∧
      ∀ a : α,
        ∃ T S : ℕ,
          Nonempty (TM2OutputsInTimeSpace M.tm
            (List.map M.inputAlphabet.invFun (eInst a))
            (some (List.map M.outputAlphabet.invFun
              (encodingNatBool.encode (F.net a).contraction.val)))
            T S) ∧
          (T : ℝ) ≤ (A_t : ℝ) * (F.size a : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * (F.size a : ℝ) / Real.sqrt (Real.log (F.size a : ℝ))) ∧
          S ≤ A_s * (F.size a) ^ d_s

/-! ## 3. Unconditional Linnik Bound (Xylouris 2018) -/

/-- Unconditional Linnik theorem with exponent `5` (Xylouris 2018, `L < 5`; used in Lemma 3,
Theorem 2, Lemma 10, and Theorem 3 via the unconditional FFT prime). -/
def UnconditionalLinnik5 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧
    ∀ (N k : ℕ) (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5

/-! ## 4. Trapezoidal Rule Error Bounds (Trefethen–Weideman 2014) -/

/-- Periodic and real-line trapezoidal quadrature error bounds
(Trefethen–Weideman 2014, Theorems 3.2 and 5.1; used in Lemma 5). -/
structure TrefethenWeidemanInterface : Prop where
  periodic_trap :
    ∀ {g : ℂ → ℂ} {a B : ℝ} {L : ℕ},
      0 < a → 0 ≤ B → 1 ≤ L →
      (∀ z : ℂ, g (z + (2 * Real.pi : ℂ)) = g z) →
      DifferentiableOn ℂ g {z : ℂ | |z.im| < a} →
      (∀ z : ℂ, |z.im| ≤ a → ‖g z‖ ≤ B) →
      ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.range L,
          g ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ : ℂ)‖ ≤
        2 * B / (Real.exp (a * (L : ℝ)) - 1)
  real_line_trap :
    ∀ {f : ℂ → ℂ} {h_dom : ℝ → ℝ} {a M_strip η shift : ℝ},
      0 < a → 0 ≤ M_strip → 0 < η →
      DifferentiableOn ℂ f {z : ℂ | |z.im| < a} →
      (∀ z : ℂ, |z.im| ≤ a → ‖f z‖ ≤ h_dom z.re) →
      Integrable h_dom →
      (∫ u : ℝ, h_dom u) = M_strip →
      Integrable (fun u : ℝ => f (u : ℂ)) →
      ‖((η : ℂ) * ∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) -
        ∫ u : ℝ, f (u : ℂ)‖ ≤
        2 * M_strip / (Real.exp (2 * Real.pi * a / η) - 1)

end PrimeDirichletTM2.Model
