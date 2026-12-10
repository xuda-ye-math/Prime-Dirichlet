module

import IntegerMultBounds.MathlibTM2.Theorem
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer Multiplication Below `n log n` on `Turing.FinTM2` (Imported Theorem)

Re-exports `IntegerMultBounds.MathlibTM2.statement` (`κ = 4223103985 / 2^46`) from
`platypii/integer-mult-bounds-lean` (commit `94b7e77e6710fe394b1a603a8f940f2f08928f45`)
through a `module` boundary, definitionally proving `PrimeDirichletTM2.Model.SubNLogNMul`.
-/

@[expose] public section

namespace PrimeDirichletTM2.TM2.Main

open Turing Computability Asymptotics Filter

/-- Unconditional sub-`n log n` deterministic `Turing.FinTM2` integer multiplication
re-exported from `IntegerMultBounds.MathlibTM2.statement`. -/
theorem subNLogNMul_bridge :
    ∃ κ : ℝ, 0 < κ ∧
      ∃ M : TM2ComputableInTime
          (encodingProd encodingNatBool encodingNatBool).encode
          encodingNatBool.encode
          (fun p : ℕ × ℕ => p.1 * p.2),
        (fun n : ℕ => (M.time n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ) :=
  IntegerMultBounds.MathlibTM2.statement

end PrimeDirichletTM2.TM2.Main
