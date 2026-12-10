import PrimeDirichletTM2.MultSummatory.DivisorTotientTM2
import PrimeDirichletTM2.MultSummatory.MertensEvalTM2
import PrimeDirichletTM2.MultSummatory.SquarefreeEvalTM2

/-!
# End-to-End Formal Proof of `Model.Remark1_MultSummatory` (`Remark1Main`)

Combines all four multiplicative summatory function `FinTM2` machines with `TM2IODiscipline`,
subexponential bit time `2^(O(M / √(log M)))`, and polynomial working space `poly(M)`:
1. Mertens sum `M(N) = ∑_{n ≤ N} μ(n)` (`remark1_mertensSum_tm2`);
2. Squarefree count `Q(N) = ∑_{n ≤ N} μ(n)^2` (`remark1_squarefreeCount_tm2`);
3. Divisor sum `D(N) = ∑_{d ≤ N} ⌊N / d⌋` (`remark1_divisorSum_tm2`);
4. Euler totient sum `Φ(N) = ∑_{n ≤ N} φ(n)` (`remark1_totientSum_tm2`).
-/

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-- **Four Multiplicative Summatory Functions (Paper Section 2, `Model.Remark1_MultSummatory`)**:
complete end-to-end proof combining the Mertens sum, squarefree count, divisor sum, and Euler
totient sum `FinTM2` machines. -/
theorem remark1_multSummatory_tm2 : Model.Remark1_MultSummatory :=
  fun hBTN hL hTW =>
    ⟨remark1_mertensSum_tm2 hBTN hL hTW,
     remark1_squarefreeCount_tm2 hBTN hL hTW,
     remark1_divisorSum_tm2 hBTN hL,
     remark1_totientSum_tm2 hBTN hL⟩

end PrimeDirichletTM2.TM2.MultSummatory
