import Mathlib.Computability.TuringMachine.Computable

/-!
# Input and Output Discipline of a `Turing.FinTM2`

A `Turing.FinTM2` has finitely many stacks. One of them, `k₀`, holds the input when the machine
starts, and one of them, `k₁`, holds the output when the machine halts. Mathlib lets a machine
push onto `k₀` and pop from `k₁`, so the two stacks could serve as free working storage.

`TM2IODiscipline` forbids this. It is a condition on the program text of the machine:

- `tm.k₀ ≠ tm.k₁`;
- no instruction pushes onto the input stack `tm.k₀` (`stmtNoPush`);
- no instruction pops or peeks the output stack `tm.k₁` (`stmtWriteOnly`).

Under this discipline the input stack is read once, from the top down, and the output stack is
write-only; a read-once input stack is a special case of the read-only input tape of Definition
`def:mtm` of `Paper/main.tex`.
-/

open Turing

namespace PrimeDirichletTM2.Model

/-- Predicate asserting a `Turing.TM2.Stmt` never pushes onto stack `k` (read/pop-only). -/
def stmtNoPush {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) : TM2.Stmt Γ Λ σ → Prop
  | .push k' _ q => k' ≠ k ∧ stmtNoPush k q
  | .peek _ _ q => stmtNoPush k q
  | .pop _ _ q => stmtNoPush k q
  | .load _ q => stmtNoPush k q
  | .branch _ q₁ q₂ => stmtNoPush k q₁ ∧ stmtNoPush k q₂
  | .goto _ => True
  | .halt => True

/-- Predicate asserting a `Turing.TM2.Stmt` never pops or peeks stack `k` (strictly write-only). -/
def stmtWriteOnly {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) : TM2.Stmt Γ Λ σ → Prop
  | .push _ _ q => stmtWriteOnly k q
  | .peek k' _ q => k' ≠ k ∧ stmtWriteOnly k q
  | .pop k' _ q => k' ≠ k ∧ stmtWriteOnly k q
  | .load _ q => stmtWriteOnly k q
  | .branch _ q₁ q₂ => stmtWriteOnly k q₁ ∧ stmtWriteOnly k q₂
  | .goto _ => True
  | .halt => True

/-- Strict input and output discipline on `Turing.FinTM2` (a special case of the input and output
tapes of Definition 1 of `Paper/main.tex`):
- `tm.k₀ ≠ tm.k₁` (distinct input and output stacks),
- every instruction is read/pop-only on `tm.k₀` (never pushes onto `tm.k₀`), and
- every instruction is strictly write-only on `tm.k₁` (never pops or peeks `tm.k₁`).

This syntactically prevents any machine from hiding temporary data on `tm.k₀` or `tm.k₁`. -/
def TM2IODiscipline (tm : FinTM2) : Prop :=
  tm.k₀ ≠ tm.k₁ ∧
  (∀ l : tm.Λ, stmtNoPush tm.k₀ (tm.m l)) ∧
  (∀ l : tm.Λ, stmtWriteOnly tm.k₁ (tm.m l))

end PrimeDirichletTM2.Model
