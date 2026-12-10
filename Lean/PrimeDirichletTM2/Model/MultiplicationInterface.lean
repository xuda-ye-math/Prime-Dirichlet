import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import PrimeDirichletTM2.Model.TimeAndWorkSpace
import PrimeDirichletTM2.Model.InputOutputDiscipline

/-!
# Integer Multiplication Interfaces on `Turing.FinTM2`

Defines two deterministic `Turing.FinTM2` integer multiplication interfaces corresponding to
Section 3 (`sec:notation`, Eq. (3.1)) of `Paper/main.tex`:

1. **`SubNLogNMul`** (time-only): definitionally equal to `IntegerMultBounds.MathlibTM2.Statement`
   from `platypii/integer-mult-bounds-lean` (`κ = 4223103985 / 2^46`). Discharged unconditionally
   in `PrimeDirichletTM2/IntegerMultiplication`.
2. **`LinearSpaceMulTM2 κ`** (time and linear working space with `TM2IODiscipline`): a fixed
   `FinTM2` satisfying `TM2IODiscipline`, multiplying two integers in worst-case time
   `O(n (log n)^(1 - κ))` and linear working space `O(n)` (`0 ≤ κ < 1/2`), matching Paper
   Section 3 Eq. (3.1).
-/

open Turing Computability Asymptotics Filter

namespace PrimeDirichletTM2.Model

/-- Input encoding for `(a, b)` matching `platypii`: `a` over `Sum.inl`, `b` over `Sum.inr`. -/
abbrev pairEnc : ℕ × ℕ → List (Bool ⊕ Bool) :=
  (encodingProd encodingNatBool encodingNatBool).encode

/-- A fixed deterministic `FinTM2` multiplies any pair `(a, b)` in worst-case time
`O(n (log n)^(1 - κ))`, where `n = (pairEnc (a, b)).length`. -/
def MulInTime (κ : ℝ) : Prop :=
  ∃ M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2),
    (fun n : ℕ => (M.time n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ)

/-- Existence of some positive saving exponent `κ > 0` for `FinTM2` integer multiplication
(time bound only, matching `IntegerMultBounds.MathlibTM2.Statement`). -/
def SubNLogNMul : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ MulInTime κ

/-- Linear-space deterministic `FinTM2` integer multiplication (Paper Section 3, Eq. (3.1)):
a single `FinTM2` with the strict input/output discipline multiplying `(a, b)` in worst-case time
`O(n (log n)^(1 - κ))` and linear working space `O(n)`, for fixed `0 ≤ κ < 1/2`. -/
def LinearSpaceMulTM2 (κ : ℝ) : Prop :=
  0 ≤ κ ∧ κ < 1 / 2 ∧
  ∃ M : TM2ComputableInTimeSpace pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2),
    TM2IODiscipline M.tm ∧
    (fun n : ℕ => (M.time n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ)) ∧
    (fun n : ℕ => (M.space n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))

end PrimeDirichletTM2.Model
