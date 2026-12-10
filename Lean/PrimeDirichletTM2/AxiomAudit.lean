import Lean
import PrimeDirichletTM2.MainTheorems

/-!
# Executable Kernel Axiom Audit (`PrimeDirichletTM2.AxiomAudit`)

1. Verifies exact type conformance of every exported theorem in `PrimeDirichletTM2.MainTheorems`
   against `PrimeDirichletTM2.Model.MainStatements` and `UniformPaperBTNOracle2`.
2. Runs an **executable fail-fast compile-time allowlist check** (`Lean.collectAxioms`) that
   **fails the build** if ANY exported declaration depends on any axiom outside the three standard
   Lean/Mathlib axioms `{propext, Classical.choice, Quot.sound}`.
3. Prints the transitive kernel axiom dependencies via `#print axioms` for human inspection in the
   build log.
-/

namespace PrimeDirichletTM2.AxiomAudit

open PrimeDirichletTM2.MainTheorems

/-! ## Section 1: Exact Type Conformance Checks (All 18 Exported Declarations) -/

#check (main_theorem1_linearSpace : ∀ κ : ℝ, Model.Theorem1_LinearSpace κ)
#check (main_theorem1_ofSubNLogNMul : Model.Theorem1_OfSubNLogNMul)
#check (main_theorem1_linearSpace_of_nearSquareRoot :
  NearSquareRoot.UniformWorstCaseSpec →
  ∀ κ : ℝ, 0 ≤ κ → κ < 1 / 2 →
  Model.RiemannZetaZerosOnLine → Model.DirichletLZerosOnLine → Model.GRHAnalyticBridge →
  ∃ M : Model.TM2ComputableInTimeSpace Model.encodeAPInput Model.natBitEnc Model.leastPrimeOfInput,
    Model.TM2IODiscipline M.tm ∧
    ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : Model.APInput,
        (M.time (Model.encodeAPInput x).length : ℝ) ≤
          C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
        (M.space (Model.encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ))
#check (main_theorem1_platypii_unconditional :
  Model.RiemannZetaZerosOnLine → Model.DirichletLZerosOnLine → Model.GRHAnalyticBridge →
  ∃ κ : ℝ, 0 < κ ∧
    ∃ M : Model.TM2ComputableInTimeSpace Model.encodeAPInput Model.natBitEnc Model.leastPrimeOfInput,
      Model.TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : Model.APInput,
          (M.time (Model.encodeAPInput x).length : ℝ) ≤
            C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
          (M.space (Model.encodeAPInput x).length : ℝ) ≤
            C_s * (x.M : ℝ) * (Real.log (x.M : ℝ)) ^ (1 - κ))
#check (main_theorem2_btnLeastPrime : Model.Theorem2_BTNLeastPrime)
#check (main_theorem3_affineCounting : ∀ (r : ℕ) (hr : 1 ≤ r), Model.Theorem3_AffineCounting r hr)
#check (main_corollary4_piAP : Model.Corollary4_PiAP)
#check (main_corollary5_twinTuples :
  ∀ (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ),
    Model.Corollary5_TwinTuples r hr a ha b)
#check (main_corollary6_goldbach : Model.Corollary6_Goldbach)
#check (main_remark1_multSummatory : Model.Remark1_MultSummatory)
#check (btnOracleTM2_of_uniformPaperBTNOracle2 : UniformPaperBTNOracle2 → Model.BTNOracleTM2)
#check (main_theorem2_of_uniformPaperOracle : WithUniformPaperOracle main_theorem2_btnLeastPrime)
#check (main_theorem3_of_uniformPaperOracle :
  ∀ (r : ℕ) (hr : 1 ≤ r), WithUniformPaperOracle (main_theorem3_affineCounting r hr))
#check (main_corollary4_of_uniformPaperOracle : WithUniformPaperOracle main_corollary4_piAP)
#check (main_corollary5_of_uniformPaperOracle :
  ∀ (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ),
    WithUniformPaperOracle (main_corollary5_twinTuples r hr a ha b))
#check (main_corollary6_of_uniformPaperOracle : WithUniformPaperOracle main_corollary6_goldbach)
#check (main_remark1_of_uniformPaperOracle : WithUniformPaperOracle main_remark1_multSummatory)
#check (main_all_btn_results_of_uniformPaperOracle :
  WithUniformPaperOracle main_theorem2_btnLeastPrime ∧
  (∀ (r : ℕ) (hr : 1 ≤ r), WithUniformPaperOracle (main_theorem3_affineCounting r hr)) ∧
  WithUniformPaperOracle main_corollary4_piAP ∧
  (∀ (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ),
    WithUniformPaperOracle (main_corollary5_twinTuples r hr a ha b)) ∧
  WithUniformPaperOracle main_corollary6_goldbach ∧
  WithUniformPaperOracle main_remark1_multSummatory)

/-! ## Section 2: Executable Fail-Fast Kernel Axiom Allowlist Gate -/

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    ``main_theorem1_linearSpace,
    ``main_theorem1_ofSubNLogNMul,
    ``main_theorem1_linearSpace_of_nearSquareRoot,
    ``main_theorem1_platypii_unconditional,
    ``main_theorem2_btnLeastPrime,
    ``main_theorem3_affineCounting,
    ``main_corollary4_piAP,
    ``main_corollary5_twinTuples,
    ``main_corollary6_goldbach,
    ``main_remark1_multSummatory,
    ``btnOracleTM2_of_uniformPaperBTNOracle2,
    ``main_theorem2_of_uniformPaperOracle,
    ``main_theorem3_of_uniformPaperOracle,
    ``main_corollary4_of_uniformPaperOracle,
    ``main_corollary5_of_uniformPaperOracle,
    ``main_corollary6_of_uniformPaperOracle,
    ``main_remark1_of_uniformPaperOracle,
    ``main_all_btn_results_of_uniformPaperOracle
  ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    let forbidden := axioms.toList.filter (fun ax => !allowed.contains ax)
    if !forbidden.isEmpty then
      throwError "AxiomAudit FAILED: {decl} depends on disallowed axioms {forbidden}"
  Lean.logInfo m!"AxiomAudit PASSED: all {targets.length} exported theorems depend strictly on {allowed}"

/-! ## Section 3: Explicit `#print axioms` Record -/

#print axioms main_theorem1_linearSpace
#print axioms main_theorem1_ofSubNLogNMul
#print axioms main_theorem1_linearSpace_of_nearSquareRoot
#print axioms main_theorem1_platypii_unconditional
#print axioms main_theorem2_btnLeastPrime
#print axioms main_theorem3_affineCounting
#print axioms main_corollary4_piAP
#print axioms main_corollary5_twinTuples
#print axioms main_corollary6_goldbach
#print axioms main_remark1_multSummatory
#print axioms btnOracleTM2_of_uniformPaperBTNOracle2
#print axioms main_theorem2_of_uniformPaperOracle
#print axioms main_theorem3_of_uniformPaperOracle
#print axioms main_corollary4_of_uniformPaperOracle
#print axioms main_corollary5_of_uniformPaperOracle
#print axioms main_corollary6_of_uniformPaperOracle
#print axioms main_remark1_of_uniformPaperOracle
#print axioms main_all_btn_results_of_uniformPaperOracle

end PrimeDirichletTM2.AxiomAudit
