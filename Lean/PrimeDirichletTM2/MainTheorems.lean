import PrimeDirichletTM2.Model
import PrimeDirichletTM2.GRHSearch
import PrimeDirichletTM2.SubexpLeastPrime.PiJEvalMachine
import PrimeDirichletTM2.AffineCounting.CoupledEvalMachine
import PrimeDirichletTM2.AffineCounting.GoldbachEvalMachine
import PrimeDirichletTM2.MultSummatory.Remark1Main

/-!
# Top-Level Assembly of All Main Theorems (`PrimeDirichletTM2.MainTheorems`)

Assembles every numbered result from `PrimeDirichletTM2.Model.MainStatements` into one unified
entry point:

1. **Theorem 1 (`thm:grh-ap`)**:
   - `main_theorem1_linearSpace` (`Model.Theorem1_LinearSpace κ`, strict `O(M)` space)
   - `main_theorem1_linearSpace_of_nearSquareRoot` (from verbatim `NearSquareRoot.UniformWorstCaseSpec`)
   - `main_theorem1_ofSubNLogNMul` (`Model.Theorem1_OfSubNLogNMul`)
   - `main_theorem1_platypii_unconditional` (discharging multiplication unconditionally via `platypii`)
2. **Theorem 2 (`thm:btn-ap`)**:
   - `main_theorem2_btnLeastPrime` (`Model.Theorem2_BTNLeastPrime`, literal Algorithm 3 `T₀ = max(2, k)`)
3. **Theorem 3 (`thm:affine`)**:
   - `main_theorem3_affineCounting` (`Model.Theorem3_AffineCounting r hr`, both `π_{a,b}(N)` and `Π_{a,b}^{(1,...,1)}(N)`)
4. **Corollary 4 (`cor:pi-ap`)**:
   - `main_corollary4_piAP` (`Model.Corollary4_PiAP`)
5. **Corollary 5 (`cor:twin`)**:
   - `main_corollary5_twinTuples` (`Model.Corollary5_TwinTuples r hr a ha b`)
6. **Corollary 6 (`cor:goldbach`)**:
   - `main_corollary6_goldbach` (`Model.Corollary6_Goldbach`)
7. **Four Multiplicative Summatory Functions (Paper Section 2 / `Model.Remark1_MultSummatory`)**:
   - `main_remark1_multSummatory` (`Model.Remark1_MultSummatory`)
8. **Literal Uniform-Constant Paper Oracle 2 (`UniformPaperBTNOracle2`)**:
   - `btnOracleTM2_of_uniformPaperBTNOracle2` showing that the uniform-constant quantifier order of
     Paper Oracle 2 implies `Model.BTNOracleTM2`, together with the direct named corollaries for
     Theorems 2–3, Corollaries 4–6, and all four multiplicative summatory functions, plus the
     combined bundle `main_all_btn_results_of_uniformPaperOracle`.
-/

open Turing Computability

namespace PrimeDirichletTM2.MainTheorems

set_option Elab.async false

/-! ## Section 1: All Eight Propositions of `Model.MainStatements` -/

theorem main_theorem1_linearSpace (κ : ℝ) : Model.Theorem1_LinearSpace κ :=
  TM2.GRHSearch.theorem1_linearSpace κ

theorem main_theorem1_ofSubNLogNMul : Model.Theorem1_OfSubNLogNMul :=
  TM2.GRHSearch.theorem1_ofSubNLogNMul

theorem main_theorem1_linearSpace_of_nearSquareRoot
    (hNSR : NearSquareRoot.UniformWorstCaseSpec)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hZeta : Model.RiemannZetaZerosOnLine) (hDir : Model.DirichletLZerosOnLine)
    (hBridge : Model.GRHAnalyticBridge) :
    ∃ M : Model.TM2ComputableInTimeSpace Model.encodeAPInput Model.natBitEnc Model.leastPrimeOfInput,
      Model.TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : Model.APInput,
          (M.time (Model.encodeAPInput x).length : ℝ) ≤
            C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
          (M.space (Model.encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) :=
  TM2.GRHSearch.theorem1_linearSpace_of_nearSquareRoot hNSR κ hκ0 hκ1 hZeta hDir hBridge

theorem main_theorem1_platypii_unconditional
    (hZeta : Model.RiemannZetaZerosOnLine) (hDir : Model.DirichletLZerosOnLine)
    (hBridge : Model.GRHAnalyticBridge) :
    ∃ κ : ℝ, 0 < κ ∧
      ∃ M : Model.TM2ComputableInTimeSpace Model.encodeAPInput Model.natBitEnc Model.leastPrimeOfInput,
        Model.TM2IODiscipline M.tm ∧
        ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
          ∀ x : Model.APInput,
            (M.time (Model.encodeAPInput x).length : ℝ) ≤
              C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
            (M.space (Model.encodeAPInput x).length : ℝ) ≤
              C_s * (x.M : ℝ) * (Real.log (x.M : ℝ)) ^ (1 - κ) :=
  TM2.GRHSearch.theorem1_platypii_unconditional hZeta hDir hBridge

theorem main_theorem2_btnLeastPrime : Model.Theorem2_BTNLeastPrime :=
  TM2.SubexpLeastPrime.theorem2_btnLeastPrime

theorem main_theorem3_affineCounting (r : ℕ) (hr : 1 ≤ r) : Model.Theorem3_AffineCounting r hr :=
  TM2.AffineCounting.theorem3_affineCounting r hr

theorem main_corollary4_piAP : Model.Corollary4_PiAP :=
  TM2.AffineCounting.corollary4_piAP

theorem main_corollary5_twinTuples (r : ℕ) (hr : 1 ≤ r)
    (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ) :
    Model.Corollary5_TwinTuples r hr a ha b :=
  TM2.AffineCounting.corollary5_twinTuples r hr a ha b

theorem main_corollary6_goldbach : Model.Corollary6_Goldbach :=
  TM2.AffineCounting.corollary6_goldbach

theorem main_remark1_multSummatory : Model.Remark1_MultSummatory :=
  TM2.MultSummatory.remark1_multSummatory_tm2

/-! ## Section 2: Literal Uniform-Constant Paper Oracle 2 Bridge -/

/-- Literal uniform-constant quantifier order of Paper Oracle 2 (`ora:btn`):
the resource constants `(c_t, A_t, d_t, A_s, d_s)` depend ONLY on `C` and the family's polynomial
evaluation parameters `(inLenC, inLenD, vC, vD, adjTime*, adjSpace*, tensorTime*, tensorSpace*)`,
not on the specific family `F`. -/
def UniformPaperBTNOracle2 : Prop :=
  ∀ (C : ℝ), 0 < C →
  ∀ (inLenC inLenD vC vD adjTimeC adjTimeD adjSpaceC adjSpaceD
     tensorTimeC tensorTimeD tensorSpaceC tensorSpaceD : ℕ),
    ∃ (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      ∀ (α : Type) (eInst : α → List Bool) (F : Model.UniformPolyTimeBTNFamTM2 α eInst),
        F.inLenC = inLenC → F.inLenD = inLenD →
        F.vC = vC → F.vD = vD →
        F.adjTimeC = adjTimeC → F.adjTimeD = adjTimeD →
        F.adjSpaceC = adjSpaceC → F.adjSpaceD = adjSpaceD →
        F.tensorTimeC = tensorTimeC → F.tensorTimeD = tensorTimeD →
        F.tensorSpaceC = tensorSpaceC → F.tensorSpaceD = tensorSpaceD →
        (∀ a : α, ((F.net a).edgeCount : ℝ) ≤ C * (F.size a : ℝ)) →
        (∀ a : α, (F.net a).maxDegree ≤ ⌈((F.size a : ℝ) ^ (9 / 10 : ℝ))⌉₊) →
        (∀ a : α, (F.P a : ℝ) ≤ C * (F.size a : ℝ)) →
        ∃ (M : TM2ComputableAux Bool Bool),
          Model.TM2IODiscipline M.tm ∧
          ∀ a : α,
            ∃ T S : ℕ,
              Nonempty (Model.TM2OutputsInTimeSpace M.tm
                (List.map M.inputAlphabet.invFun (eInst a))
                (some (List.map M.outputAlphabet.invFun
                  (encodingNatBool.encode (F.net a).contraction.val)))
                T S) ∧
              (T : ℝ) ≤ (A_t : ℝ) * (F.size a : ℝ) ^ d_t *
                (2 : ℝ) ^ (c_t * (F.size a : ℝ) / Real.sqrt (Real.log (F.size a : ℝ))) ∧
              S ≤ A_s * (F.size a) ^ d_s

/-- `UniformPaperBTNOracle2` implies `Model.BTNOracleTM2`, so every theorem proved from
`Model.BTNOracleTM2` holds immediately under the literal uniform-constant Paper Oracle 2. -/
theorem btnOracleTM2_of_uniformPaperBTNOracle2
    (hPaper : UniformPaperBTNOracle2) : Model.BTNOracleTM2 := by
  intro α eInst F C hC hE hD hP
  obtain ⟨c_t, A_t, d_t, A_s, d_s, hc_pos, hFam⟩ :=
    hPaper C hC F.inLenC F.inLenD F.vC F.vD
      F.adjTimeC F.adjTimeD F.adjSpaceC F.adjSpaceD
      F.tensorTimeC F.tensorTimeD F.tensorSpaceC F.tensorSpaceD
  obtain ⟨M, hIO, hRuns⟩ :=
    hFam α eInst F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hE hD hP
  exact ⟨M, c_t, A_t, d_t, A_s, d_s, hc_pos, hIO, hRuns⟩

/-- Helper type extractor: extracts the post-oracle conclusion `P` of any statement
`Model.BTNOracleTM2 → Model.UnconditionalLinnik5 → Model.TrefethenWeidemanInterface → P`. -/
abbrev WithUniformPaperOracle {P : Prop}
    (_h : Model.BTNOracleTM2 → Model.UnconditionalLinnik5 → Model.TrefethenWeidemanInterface → P) : Prop :=
  UniformPaperBTNOracle2 → Model.UnconditionalLinnik5 → Model.TrefethenWeidemanInterface → P

theorem main_theorem2_of_uniformPaperOracle :
    WithUniformPaperOracle main_theorem2_btnLeastPrime :=
  fun hPaper hL hTW =>
    main_theorem2_btnLeastPrime (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

theorem main_theorem3_of_uniformPaperOracle (r : ℕ) (hr : 1 ≤ r) :
    WithUniformPaperOracle (main_theorem3_affineCounting r hr) :=
  fun hPaper hL hTW =>
    main_theorem3_affineCounting r hr (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

theorem main_corollary4_of_uniformPaperOracle :
    WithUniformPaperOracle main_corollary4_piAP :=
  fun hPaper hL hTW =>
    main_corollary4_piAP (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

theorem main_corollary5_of_uniformPaperOracle (r : ℕ) (hr : 1 ≤ r)
    (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ) :
    WithUniformPaperOracle (main_corollary5_twinTuples r hr a ha b) :=
  fun hPaper hL hTW =>
    main_corollary5_twinTuples r hr a ha b (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

theorem main_corollary6_of_uniformPaperOracle :
    WithUniformPaperOracle main_corollary6_goldbach :=
  fun hPaper hL hTW =>
    main_corollary6_goldbach (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

theorem main_remark1_of_uniformPaperOracle :
    WithUniformPaperOracle main_remark1_multSummatory :=
  fun hPaper hL hTW =>
    main_remark1_multSummatory (btnOracleTM2_of_uniformPaperBTNOracle2 hPaper) hL hTW

/-- Complete bundle of all six BTN-based results (Theorems 2–3, Corollaries 4–6, and all four
Section 2 multiplicative summatory functions) under `UniformPaperBTNOracle2`. -/
theorem main_all_btn_results_of_uniformPaperOracle :
    WithUniformPaperOracle main_theorem2_btnLeastPrime ∧
    (∀ (r : ℕ) (hr : 1 ≤ r), WithUniformPaperOracle (main_theorem3_affineCounting r hr)) ∧
    WithUniformPaperOracle main_corollary4_piAP ∧
    (∀ (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ),
      WithUniformPaperOracle (main_corollary5_twinTuples r hr a ha b)) ∧
    WithUniformPaperOracle main_corollary6_goldbach ∧
    WithUniformPaperOracle main_remark1_multSummatory :=
  ⟨main_theorem2_of_uniformPaperOracle,
   main_theorem3_of_uniformPaperOracle,
   main_corollary4_of_uniformPaperOracle,
   main_corollary5_of_uniformPaperOracle,
   main_corollary6_of_uniformPaperOracle,
   main_remark1_of_uniformPaperOracle⟩

end PrimeDirichletTM2.MainTheorems
