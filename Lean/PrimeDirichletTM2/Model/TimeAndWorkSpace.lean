import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Working-Space Extension of Mathlib's `Turing.FinTM2` Model

Defines `TM2OutputsInTimeSpace`, Mathlib's `Turing.TM2OutputsInTime` with a bound `s` on the working
space, and `TM2ComputableInTimeSpace`, Mathlib's `Turing.TM2ComputableInTime` with a second function
`space : ℕ → ℕ`. The working space of a configuration is the total number of symbols on the stacks
other than the input stack `k₀` and the output stack `k₁`, and the bound holds at every step of the
halting run. Because `tm.K`, `tm.Λ` and `tm.σ` are finite, the input alphabet is finite and every
pushed symbol is a value of a function of the state, so a machine uses finitely many symbols and
this agrees with Definition 1 of `Paper/main.tex` up to a constant factor.
-/

open Turing Computability StateTransition

namespace PrimeDirichletTM2.Model

/-- Total symbol count across all working stacks (excluding `k₀` and `k₁`) of a `FinTM2` config. -/
def workSpaceCfg (tm : FinTM2) (c : tm.Cfg) : ℕ :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  ∑ k ∈ Finset.univ.filter (fun k : tm.K => k ≠ tm.k₀ ∧ k ≠ tm.k₁), (c.stk k).length

/-- Proof that `tm` halts on input `l` with output `l'` in at most `t` steps and peak working-stack
size at most `s` at every intermediate configuration along the trace. -/
structure TM2OutputsInTimeSpace (tm : FinTM2) (l : List (tm.Γ tm.k₀))
    (l' : Option (List (tm.Γ tm.k₁))) (t s : ℕ) extends
    TM2OutputsInTime tm l l' t where
  space_le : ∀ i ≤ steps, ∀ c : tm.Cfg,
    (flip bind tm.step)^[i] (some (initList tm l)) = some c → workSpaceCfg tm c ≤ s

/-- A fixed deterministic `FinTM2` machine computing `f` in worst-case time `time` and worst-case
peak working space `space` (both parameterized by the encoded input length). -/
structure TM2ComputableInTimeSpace {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) extends
    TM2ComputableAux αΓ βΓ where
  /-- Worst-case step bound as a function of input length. -/
  time : ℕ → ℕ
  /-- Worst-case peak working-stack symbol count as a function of input length. -/
  space : ℕ → ℕ
  /-- Correctness, time bound, and peak working-space bound on every input `a`. -/
  outputsFun :
    ∀ a,
      TM2OutputsInTimeSpace tm (List.map inputAlphabet.invFun (ea a))
        (Option.some (List.map outputAlphabet.invFun (eb (f a))))
        (time (ea a).length)
        (space (ea a).length)

/-- Forgetful map into Mathlib's native `Turing.TM2ComputableInTime`. -/
def TM2ComputableInTimeSpace.toTM2ComputableInTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInTimeSpace ea eb f) : TM2ComputableInTime ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time
  outputsFun a := (M.outputsFun a).toEvalsToInTime

end PrimeDirichletTM2.Model
