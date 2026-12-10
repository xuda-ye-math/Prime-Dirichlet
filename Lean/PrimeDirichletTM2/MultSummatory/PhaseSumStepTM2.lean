import PrimeDirichletTM2.MultSummatory.PhaseSumMath
import PrimeDirichletTM2.BTNEngine.QuadratureMachine
import PrimeDirichletTM2.BTNEngine.MatrixChainDriver
import PrimeDirichletTM2.AffineCounting.SubexpBoundsTM2
import PrimeDirichletTM2.AffineCounting.CoupledEvalCoreTM2

/-!
# Generic Phase-Only Single-Term `FinTM2` Driver (`PhaseSumStepTM2`)

Builds the reusable single-term evaluator for Remark 1 phase-only quadrature (shared by Mertens
and Squarefree):
1. `[irreducible]` `PTM2` parameter/input extractors (`ptmPhaseP0`, `ptmPhaseP2`, `ptmPhaseShift`,
   `ptmQParams`, `ptmQWires`, `ptmQPhaseWeightsIn`, `ptmQPhaseScalarIn`, `ptmRealDot`).
2. `PhaseBoxCircuitFamily M₀ hM₀`: abstract interface bundling a base indicator BTN circuit family
   over `PhaseBoxInst M₀` with `PolySize` builder and dyadic box correctness.
3. `PhaseTermOracle M₀ hM₀ fam` and **`buildPhaseTermOracle`**: invokes `matrixChain_driver_tm2`
   and `tmPhaseScalarApprox` to compute `phaseTermInt` for any `(box, idx) : PhaseBoxQuery M₀` in
   bit time `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))` and working space `A_s * (M')^d_s`.
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Raw Query Type & `[irreducible]` `PTM2` Extractors -/

abbrev PhaseBoxRaw := ((ℕ × ℕ) × ℕ) × List Bool
abbrev phaseBoxRawEnc : PhaseBoxRaw → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
abbrev PhaseQueryRaw := PhaseBoxRaw × ℕ
abbrev phaseQueryRawEnc : PhaseQueryRaw → List Bool :=
  pairBitEnc phaseBoxRawEnc natEnc

def phaseBoxToRaw {M₀ : ℕ} (b : PhaseBoxInst M₀) : PhaseBoxRaw :=
  (((b.N, b.M'), b.ℓ_d), List.replicate b.M' false)

def phaseQueryToRaw {M₀ : ℕ} (q : PhaseBoxQuery M₀) : PhaseQueryRaw :=
  (phaseBoxToRaw q.box, q.idx)

/-- `PTM2` for `phaseP0 M' = mcP0 1 3 1212 M' (2 * M') (20 * M')`. -/
noncomputable def ptmPhaseP0 : PTM2 natEnc natEnc phaseP0 :=
  let mM := PTM2.id natEnc
  let mK := mM.comp PTM2.natShiftL1
  let mP1 := ((PTM2.const natEnc natEnc 20).pair mM).comp PTM2.natMul
  let mP0 := (mM.pair (mK.pair mP1)).comp ⟨tmMcP0 1 3 1212, polyTM2_mcP0 1 3 1212⟩
  mP0.weaken (fun _ => rfl)
attribute [irreducible] ptmPhaseP0

/-- `PTM2` for `phaseP2 M' = phaseP0 M' + 2`. -/
noncomputable def ptmPhaseP2 : PTM2 natEnc natEnc phaseP2 :=
  (ptmPhaseP0.comp (PTM2.addConst 2)).weaken (fun _ => rfl)
attribute [irreducible] ptmPhaseP2

/-- `PTM2` for `phaseShift M' = (2 * M') * phaseP0 M' + phaseP2 M'`. -/
noncomputable def ptmPhaseShift : PTM2 natEnc natEnc phaseShift :=
  let m2M := (PTM2.id natEnc).comp PTM2.natShiftL1
  (((m2M.pair ptmPhaseP0).comp PTM2.natMul).pair ptmPhaseP2).comp PTM2.natAdd |>.weaken (fun _ => rfl)
attribute [irreducible] ptmPhaseShift

/-- `PTM2` extracting `(M', (20 * M', M'))` from `PhaseQueryRaw`. -/
noncomputable def ptmQParams :
    PTM2 phaseQueryRawEnc nat3Enc (fun p => (p.1.1.1.2, (phaseP1 p.1.1.1.2, p.1.1.1.2))) :=
  let mHdr := (PTM2.fst phaseBoxRawEnc natEnc).comp (PTM2.fst (pairBitEnc nat2Enc natEnc) boolListBitEnc)
  let mM := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.snd natEnc natEnc)
  let mP1 := ((PTM2.const phaseQueryRawEnc natEnc 20).pair mM).comp PTM2.natMul
  (mM.pair (mP1.pair mM)).weaken (fun _ => rfl)
attribute [irreducible] ptmQParams

/-- `PTM2` building `List.range (2 * wBus.length)` from `PhaseQueryRaw`. -/
noncomputable def ptmQWires :
    PTM2 phaseQueryRawEnc BTNEngine.natListBitEnc (fun p => List.range (2 * p.1.2.length)) :=
  let mWBus := (PTM2.fst phaseBoxRawEnc natEnc).comp (PTM2.snd (pairBitEnc nat2Enc natEnc) boolListBitEnc)
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  (((PTM2.const phaseQueryRawEnc natEnc 0).pair mWBus2).comp ptmRangeFromBool).weaken (fun p => by
    dsimp only
    have hlen : (p.1.2 ++ p.1.2).length = 2 * p.1.2.length := by rw [List.length_append]; omega
    simp [hlen])
attribute [irreducible] ptmQWires

/-- `PTM2` building the input `PhaseWeightsIn` for `tmPhaseWeightsApprox` from `PhaseQueryRaw`. -/
noncomputable def ptmQPhaseWeightsIn :
    PTM2 phaseQueryRawEnc phaseWeightsInEnc
      (fun p => ((p.1.1.2, p.1.1.1.2),
        (phaseP1 p.1.1.1.2, (phaseTupleRawOfIdx p.1.1.2 (phaseP1 p.1.1.1.2) p.2, phaseP0 p.1.1.1.2)))) :=
  let mBox := PTM2.fst phaseBoxRawEnc natEnc
  let mIdx := PTM2.snd phaseBoxRawEnc natEnc
  let mHdr := mBox.comp (PTM2.fst (pairBitEnc nat2Enc natEnc) boolListBitEnc)
  let mM := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.snd natEnc natEnc)
  let mLd := mHdr.comp (PTM2.snd nat2Enc natEnc)
  let mP1 := ((PTM2.const phaseQueryRawEnc natEnc 20).pair mM).comp PTM2.natMul
  let mSig := (mLd.pair (mP1.pair mIdx)).comp ⟨tmPhaseTupleRawOfIdx, polyTM2_phaseTupleRawOfIdx⟩
  let mP0 := mM.comp ptmPhaseP0
  ((mLd.pair mM).pair (mP1.pair (mSig.pair mP0))).weaken (fun _ => rfl)
attribute [irreducible] ptmQPhaseWeightsIn

/-- `PTM2` building the input `PhaseScalarIn` for `tmPhaseScalarApprox` from `PhaseQueryRaw`. -/
noncomputable def ptmQPhaseScalarIn :
    PTM2 phaseQueryRawEnc phaseScalarInEnc
      (fun p => (p.1.1.2,
        (phaseP1 p.1.1.1.2, (phaseTupleRawOfIdx p.1.1.2 (phaseP1 p.1.1.1.2) p.2, phaseP2 p.1.1.1.2)))) :=
  let mBox := PTM2.fst phaseBoxRawEnc natEnc
  let mIdx := PTM2.snd phaseBoxRawEnc natEnc
  let mHdr := mBox.comp (PTM2.fst (pairBitEnc nat2Enc natEnc) boolListBitEnc)
  let mM := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.snd natEnc natEnc)
  let mLd := mHdr.comp (PTM2.snd nat2Enc natEnc)
  let mP1 := ((PTM2.const phaseQueryRawEnc natEnc 20).pair mM).comp PTM2.natMul
  let mSig := (mLd.pair (mP1.pair mIdx)).comp ⟨tmPhaseTupleRawOfIdx, polyTM2_phaseTupleRawOfIdx⟩
  let mP2 := mM.comp ptmPhaseP2
  (mLd.pair (mP1.pair (mSig.pair mP2))).weaken (fun _ => rfl)
attribute [irreducible] ptmQPhaseScalarIn

/-- `PTM2` computing the real part of `(lam.1 + i lam.2) * (Z.1 + i Z.2)`: `lam.1 * Z.1 - lam.2 * Z.2`. -/
private noncomputable def ptmRealDotRaw :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intBitEnc (fun p => p.1.1 * p.2.1 - p.1.2 * p.2.2) :=
  let mL := PTM2.fst intPairEnc intPairEnc
  let mZ := PTM2.snd intPairEnc intPairEnc
  let mL1 := mL.comp (PTM2.fst intBitEnc intBitEnc)
  let mL2 := mL.comp (PTM2.snd intBitEnc intBitEnc)
  let mZ1 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ2 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  (((mL1.pair mZ1).comp PTM2.intMul).pair ((mL2.pair mZ2).comp PTM2.intMul)).comp PTM2.intSub |>.weaken
    (fun _ => rfl)

noncomputable def tmRealDot :
    TM2Spec (pairBitEnc intPairEnc intPairEnc) intBitEnc (fun p => p.1.1 * p.2.1 - p.1.2 * p.2.2) :=
  ptmRealDotRaw.spec
theorem polyTM2_realDot : PolyTM2 tmRealDot := ptmRealDotRaw.poly
attribute [irreducible] tmRealDot

/-! ## Section 2: `PhaseBoxCircuitFamily`, `PhaseTermOracle`, and `buildPhaseTermOracle` -/

/-- Abstract bundle of a Remark 1 phase-only base indicator BTN circuit family over `PhaseBoxInst M₀`. -/
structure PhaseBoxCircuitFamily (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) where
  baseCirc : PhaseBoxInst M₀ → CircuitDesc
  M_base : TM2Spec (ePhaseBoxInst (M₀ := M₀)) circuitDescEnc baseCirc
  hBasePoly : PolySize (fun b => b.M') M_base
  hInd : ∀ b, (baseCirc b).IsIndicator
  hCov : ∀ b, (baseCirc b).AllWiresUsed
  hCard : ∀ b, (baseSupport (baseCirc b)).card ≤ 2 ^ (3 * b.M')
  C_edge : ℕ
  hEdge : ∀ b, (baseCirc b).edgeCount ≤ C_edge * b.M'
  hDeg : ∀ b, (baseCirc b).maxGateArity ≤ ⌈(b.M' : ℝ) ^ (9 / 10 : ℝ)⌉₊
  hVert : ∀ b, (baseCirc b).nWires + (baseCirc b).gates.length ≤ 2 * C_edge * b.M'
  hNWires : ∀ b, 2 * b.M' ≤ (baseCirc b).nWires
  hBox : ∀ b, ∀ w ∈ baseSupport (baseCirc b),
    let d := busVal (busAt b.M' 0) (extendWire (baseCirc b) w)
    let h := busVal (busAt b.M' 1) (extendWire (baseCirc b) w)
    2 ^ b.ℓ_d ≤ d ∧ d < 2 ^ (b.ℓ_d + 1) ∧ 1 ≤ h ∧ h < d
  target : SummatoryInstance M₀ → ℤ
  hTarget : ∀ a : SummatoryInstance M₀,
    (∑ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
      let b : PhaseBoxInst M₀ :=
        ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1, (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩
      ∑ w ∈ baseSupport (baseCirc b),
        W_phase_exact
          (busVal (busAt a.M' 0) (extendWire (baseCirc b) w))
          (busVal (busAt a.M' 1) (extendWire (baseCirc b) w))) =
    (target a : ℂ)

/-- Decoupled single-term oracle interface produced by `matrixChain_driver_tm2` + `tmPhaseScalarApprox`. -/
structure PhaseTermOracle (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) (fam : PhaseBoxCircuitFamily M₀ hM₀) where
  Zof : PhaseBoxQuery M₀ → IntPair
  hZ : ∀ q : PhaseBoxQuery M₀,
    let σ := phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩
    let Z := Zof q
    ‖((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)) * (2 : ℂ) ^ (-(((2 * q.box.M') * phaseP0 q.box.M' : ℕ) : ℤ)) -
      ∑ w ∈ baseSupport (fam.baseCirc q.box), ∏ t : Fin (2 * q.box.M'),
        if extendWire (fam.baseCirc q.box) w ((List.range (2 * q.box.M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
          phaseTrueWeight q.box.ℓ_d q.box.M' (phaseP1 q.box.M') σ t
        else 1‖ ≤ (2 : ℝ) ^ (-(phaseP1 q.box.M' : ℤ))
  M_term : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) intBitEnc
    (fun q => phaseTermInt q.box.ℓ_d q.box.M' q.idx (Zof q))
  c_t : ℝ
  hc_pos : 0 < c_t
  A_t : ℕ
  d_t : ℕ
  A_s : ℕ
  d_s : ℕ
  hCost : ∀ q : PhaseBoxQuery M₀,
    (M_term.timeOf q : ℝ) ≤ (A_t : ℝ) * (q.box.M' : ℝ) ^ d_t *
      (2 : ℝ) ^ (c_t * (q.box.M' : ℝ) / Real.sqrt (Real.log (q.box.M' : ℝ))) ∧
    M_term.spaceOf q ≤ A_s * q.box.M' ^ d_s

/-- Helper: compose a `PolySize` map `M₁` with a value-polynomial machine `M₂`. -/
private lemma polySize_comp_valuePoly {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {size : α → ℕ} {val : β → ℕ}
    (hSize : ∀ a, 2 ≤ size a)
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn)
    {M₁ : TM2Spec ea eb f} (h1 : PolySize size M₁)
    {M₂ : TM2Spec eb ec g}
    (h2 : ∃ C d, ∀ b, M₂.timeOf b ≤ C * ((eb b).length + val b + 1) ^ d ∧
      M₂.spaceOf b ≤ C * ((eb b).length + val b + 1) ^ d)
    {cV dV : ℕ} (hVal : ∀ a, val (f a) ≤ cV * (size a) ^ dV) :
    PolySize size (TM2Spec.comp M₁ M₂) := by
  rcases h1 with ⟨C₁, d₁, hb1⟩
  rcases h2 with ⟨C₂, d₂, hb2⟩
  set D1 := max d₁ dV
  set D := max (max dIn D1) (D1 * d₂)
  set B := C₁ + cV + 1
  set A2 := C₂ * B ^ d₂
  set K := 10 * (cIn + C₁ + A2 + 2)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hInD : (ea a).length ≤ cIn * (size a) ^ D :=
    le_trans (hIn a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have h1t : M₁.timeOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))))
  have h1s : M₁.spaceOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))))
  have heb_D1 : (eb (f a)).length ≤ C₁ * (size a) ^ D1 :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a)
      (le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _))))
  have hval_D1 : val (f a) ≤ cV * (size a) ^ D1 :=
    le_trans (hVal a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _)))
  have h1D1 : 1 ≤ (size a) ^ D1 := one_le_pow₀ hs1
  have harg : (eb (f a)).length + val (f a) + 1 ≤ B * (size a) ^ D1 := by
    have hr : B * (size a) ^ D1 = C₁ * (size a) ^ D1 + cV * (size a) ^ D1 + (size a) ^ D1 := by
      dsimp only [B]; ring
    omega
  have hpow2 : ((eb (f a)).length + val (f a) + 1) ^ d₂ ≤ B ^ d₂ * (size a) ^ D := by
    calc _ ≤ (B * (size a) ^ D1) ^ d₂ := Nat.pow_le_pow_left harg d₂
      _ = B ^ d₂ * (size a) ^ (D1 * d₂) := by rw [mul_pow, ← pow_mul]
      _ ≤ B ^ d₂ * (size a) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have h2t : M₂.timeOf (f a) ≤ A2 * (size a) ^ D := by
    simpa only [A2, mul_assoc] using le_trans (hb2 (f a)).1 (Nat.mul_le_mul_left C₂ hpow2)
  have h2s : M₂.spaceOf (f a) ≤ A2 * (size a) ^ D := by
    simpa only [A2, mul_assoc] using le_trans (hb2 (f a)).2 (Nat.mul_le_mul_left C₂ hpow2)
  have hebD : (eb (f a)).length ≤ C₁ * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hecD : (ec (g (f a))).length ≤ A2 * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₂ (f a)) h2s
  have hct := tm2Spec_comp_timeOf M₁ M₂ a
  have hcs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  have hK : K * (size a) ^ D = 10 * (cIn * (size a) ^ D) + 10 * (C₁ * (size a) ^ D) +
      10 * (A2 * (size a) ^ D) + 20 * (size a) ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

/-- Cost combination for `M_term = (M_scalar.pair M_mc).comp M_dot`. -/
private lemma combine_scalar_mc_cost
    {α : Type} {ea : α → List Bool} {size : α → ℕ}
    {lamFam Zof : α → IntPair}
    {dotFn : IntPair × IntPair → ℤ}
    (hSize2 : ∀ q, 2 ≤ size q)
    (hInLen : ∀ q, (ea q).length ≤ 100 * size q)
    (M_scalar : TM2Spec ea intPairEnc lamFam) (hpScalar : PolySize size M_scalar)
    (M_mc : TM2Spec ea intPairEnc Zof)
    (M_dot : TM2Spec (pairBitEnc intPairEnc intPairEnc) intBitEnc dotFn) (hDotPoly : PolyTM2 M_dot)
    {c_t : ℝ} {A_mc d_mc As_mc ds_mc : ℕ} (hc_pos : 0 < c_t)
    (hMC_cost : ∀ q,
      (M_mc.timeOf q : ℝ) ≤ (A_mc : ℝ) * (size q : ℝ) ^ d_mc *
        (2 : ℝ) ^ (c_t * (size q : ℝ) / Real.sqrt (Real.log (size q : ℝ))) ∧
      M_mc.spaceOf q ≤ As_mc * (size q) ^ ds_mc) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ q : α,
      ((TM2Spec.comp (TM2Spec.pair M_scalar M_mc) M_dot).timeOf q : ℝ) ≤
        (A_t : ℝ) * (size q : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size q : ℝ) / Real.sqrt (Real.log (size q : ℝ))) ∧
      (TM2Spec.comp (TM2Spec.pair M_scalar M_mc) M_dot).spaceOf q ≤ A_s * (size q) ^ d_s := by
  rcases hpScalar with ⟨Cs, ds, hSc⟩
  rcases hDotPoly with ⟨Cd, dd, hDot⟩
  set D_sp0 := max 1 (max ds ds_mc)
  set B_pair := 4 * (Cs + As_mc + 100) + 10
  set D_sp := max D_sp0 (D_sp0 * dd)
  set C_dot := Cd * B_pair ^ dd
  set A_s := 20 * (100 + Cs + As_mc + C_dot + 20)
  set D_t := max D_sp d_mc
  set A_t := 20 * (A_mc + A_s + 20)
  refine ⟨A_t, D_t, A_s, D_sp, fun q => ?_⟩
  set M := size q
  have hM2 : 2 ≤ M := hSize2 q
  have hM1 : 1 ≤ M := by omega
  have hS0_1 : 1 ≤ M ^ D_sp0 := one_le_pow₀ hM1
  have hS_1 : 1 ≤ M ^ D_sp := one_le_pow₀ hM1
  have hIn_0 : (ea q).length ≤ 100 * M ^ D_sp0 :=
    le_trans (by simpa only [pow_one] using hInLen q)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hSc_t0 : M_scalar.timeOf q ≤ Cs * M ^ D_sp0 :=
    le_trans (hSc q).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hSc_s0 : M_scalar.spaceOf q ≤ Cs * M ^ D_sp0 :=
    le_trans (hSc q).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hMC_s0 : M_mc.spaceOf q ≤ As_mc * M ^ D_sp0 :=
    le_trans (hMC_cost q).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hSc_o0 : (intPairEnc (lamFam q)).length ≤ Cs * M ^ D_sp0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_scalar q) hSc_s0
  have hMC_o0 : (intPairEnc (Zof q)).length ≤ As_mc * M ^ D_sp0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_mc q) hMC_s0
  have hPair_len : (pairBitEnc intPairEnc intPairEnc (lamFam q, Zof q)).length + 1 ≤ B_pair * M ^ D_sp0 := by
    rw [pairBitEnc_length]; dsimp only
    have hr : B_pair * M ^ D_sp0 = 4 * (Cs * M ^ D_sp0) + 4 * (As_mc * M ^ D_sp0) + 410 * M ^ D_sp0 := by
      dsimp only [B_pair]; ring
    linarith only [hSc_o0, hMC_o0, hS0_1, hr]
  have hDot_pow : ((pairBitEnc intPairEnc intPairEnc (lamFam q, Zof q)).length + 1) ^ dd ≤
      B_pair ^ dd * M ^ D_sp := by
    calc _ ≤ (B_pair * M ^ D_sp0) ^ dd := Nat.pow_le_pow_left hPair_len dd
      _ = B_pair ^ dd * M ^ (D_sp0 * dd) := by rw [mul_pow, ← pow_mul]
      _ ≤ B_pair ^ dd * M ^ D_sp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_right _ _))
  have hDot_t : M_dot.timeOf (lamFam q, Zof q) ≤ C_dot * M ^ D_sp := by
    simpa only [C_dot, mul_assoc] using le_trans (hDot _).1 (Nat.mul_le_mul_left Cd hDot_pow)
  have hDot_s : M_dot.spaceOf (lamFam q, Zof q) ≤ C_dot * M ^ D_sp := by
    simpa only [C_dot, mul_assoc] using le_trans (hDot _).2 (Nat.mul_le_mul_left Cd hDot_pow)
  have hDot_o : (intBitEnc (dotFn (lamFam q, Zof q))).length ≤ C_dot * M ^ D_sp :=
    le_trans (tm2Spec_output_length_le_spaceOf M_dot _) hDot_s
  have hD0D : M ^ D_sp0 ≤ M ^ D_sp := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hIn_D : (ea q).length ≤ 100 * M ^ D_sp := le_trans hIn_0 (Nat.mul_le_mul_left _ hD0D)
  have hSc_tD : M_scalar.timeOf q ≤ Cs * M ^ D_sp := le_trans hSc_t0 (Nat.mul_le_mul_left _ hD0D)
  have hSc_sD : M_scalar.spaceOf q ≤ Cs * M ^ D_sp := le_trans hSc_s0 (Nat.mul_le_mul_left _ hD0D)
  have hMC_sD : M_mc.spaceOf q ≤ As_mc * M ^ D_sp := le_trans hMC_s0 (Nat.mul_le_mul_left _ hD0D)
  have hSc_oD : (intPairEnc (lamFam q)).length ≤ Cs * M ^ D_sp := le_trans hSc_o0 (Nat.mul_le_mul_left _ hD0D)
  have hMC_oD : (intPairEnc (Zof q)).length ≤ As_mc * M ^ D_sp := le_trans hMC_o0 (Nat.mul_le_mul_left _ hD0D)
  have hPair_s : (TM2Spec.pair M_scalar M_mc).spaceOf q ≤ 4 * (Cs * M ^ D_sp) + 4 * (As_mc * M ^ D_sp) +
      3 * (100 * M ^ D_sp) + 3 * M ^ D_sp := by
    have h := tm2Spec_pair_spaceOf_le M_scalar M_mc q
    linarith only [h, hSc_sD, hMC_sD, hIn_D, hSc_oD, hMC_oD, hS_1]
  have hPair_l : (pairBitEnc intPairEnc intPairEnc (lamFam q, Zof q)).length ≤
      2 * (Cs * M ^ D_sp) + As_mc * M ^ D_sp + 2 * M ^ D_sp := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hSc_oD, hMC_oD, hS_1]
  have hAs_eq : A_s * M ^ D_sp = 20 * (100 * M ^ D_sp) + 20 * (Cs * M ^ D_sp) +
      20 * (As_mc * M ^ D_sp) + 20 * (C_dot * M ^ D_sp) + 400 * M ^ D_sp := by
    dsimp only [A_s]; ring
  constructor
  · have hct := tm2Spec_comp_timeOf (TM2Spec.pair M_scalar M_mc) M_dot q
    have hpt := tm2Spec_pair_timeOf M_scalar M_mc q
    have hRest : 4 * M_scalar.timeOf q + 2 * M_dot.timeOf (lamFam q, Zof q) +
        16 * (ea q).length + 8 * (intPairEnc (lamFam q)).length +
        8 * (intPairEnc (Zof q)).length + 4 * (pairBitEnc intPairEnc intPairEnc (lamFam q, Zof q)).length +
        4 * (intBitEnc (dotFn (lamFam q, Zof q))).length + 62 ≤ A_s * M ^ D_sp := by
      linarith only [hSc_tD, hDot_t, hIn_D, hSc_oD, hMC_oD, hPair_l, hDot_o, hS_1, hAs_eq]
    have hEqT : (TM2Spec.comp (TM2Spec.pair M_scalar M_mc) M_dot).timeOf q =
        4 * M_mc.timeOf q + (4 * M_scalar.timeOf q +
        2 * M_dot.timeOf (lamFam q, Zof q) + 16 * (ea q).length +
        8 * (intPairEnc (lamFam q)).length + 8 * (intPairEnc (Zof q)).length +
        4 * (pairBitEnc intPairEnc intPairEnc (lamFam q, Zof q)).length +
        4 * (intBitEnc (dotFn (lamFam q, Zof q))).length + 62) := by
      rw [hct, hpt]; ring
    have hNat : (TM2Spec.comp (TM2Spec.pair M_scalar M_mc) M_dot).timeOf q ≤ 4 * M_mc.timeOf q + A_s * M ^ D_sp := by
      rw [hEqT]; exact Nat.add_le_add_left hRest _
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      one_le_two_rpow_subexp hc_pos hM2
    set E := (2 : ℝ) ^ (c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE0 : (0 : ℝ) ≤ E := by linarith only [hE1]
    have hMD0 : (0 : ℝ) ≤ (M : ℝ) ^ D_t := pow_nonneg (Nat.cast_nonneg M) D_t
    have hMC_r : (M_mc.timeOf q : ℝ) ≤ (A_mc : ℝ) * (M : ℝ) ^ D_t * E :=
      le_trans (hMC_cost q).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1r (le_max_right _ _)) (Nat.cast_nonneg _)) hE0)
    have hRest_r : ((A_s * M ^ D_sp : ℕ) : ℝ) ≤ (A_s : ℝ) * (M : ℝ) ^ D_t * E := by
      push_cast
      calc (A_s : ℝ) * (M : ℝ) ^ D_sp ≤ (A_s : ℝ) * (M : ℝ) ^ D_t :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1r (le_max_left _ _)) (Nat.cast_nonneg _)
        _ ≤ (A_s : ℝ) * (M : ℝ) ^ D_t * E := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hMD0) hE1
    have hNatR : ((TM2Spec.comp (TM2Spec.pair M_scalar M_mc) M_dot).timeOf q : ℝ) ≤
        4 * (M_mc.timeOf q : ℝ) + ((A_s * M ^ D_sp : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hAt_nat : A_t = 20 * A_mc + 20 * A_s + 400 := by dsimp only [A_t]; ring
    have hAt_eq : (A_t : ℝ) * (M : ℝ) ^ D_t * E =
        20 * ((A_mc : ℝ) * (M : ℝ) ^ D_t * E) + 20 * ((A_s : ℝ) * (M : ℝ) ^ D_t * E) +
        400 * ((M : ℝ) ^ D_t * E) := by
      rw [hAt_nat]; push_cast; ring
    have hPos3 : (0 : ℝ) ≤ (M : ℝ) ^ D_t * E := mul_nonneg hMD0 hE0
    have hPos1 : (0 : ℝ) ≤ (A_mc : ℝ) * (M : ℝ) ^ D_t * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPos3
    have hPos2 : (0 : ℝ) ≤ (A_s : ℝ) * (M : ℝ) ^ D_t * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPos3
    linarith only [hNatR, hMC_r, hRest_r, hAt_eq, hPos1, hPos2, hPos3]
  · have hcs := tm2Spec_comp_spaceOf_le (TM2Spec.pair M_scalar M_mc) M_dot q
    have h01 : 0 ≤ Cs * M ^ D_sp := Nat.zero_le _
    have h02 : 0 ≤ As_mc * M ^ D_sp := Nat.zero_le _
    have h03 : 0 ≤ C_dot * M ^ D_sp := Nat.zero_le _
    linarith only [hcs, hPair_s, hDot_s, hIn_D, hPair_l, hDot_o, hS_1, hAs_eq, h01, h02, h03]

/-- **Main Single-Term Constructor (`buildPhaseTermOracle`)**:
assembles `matrixChain_driver_tm2` + `tmPhaseScalarApprox` + `ptmRealDot` into a certified
`PhaseTermOracle` for any validated `PhaseBoxCircuitFamily M₀ hM₀`. -/
theorem buildPhaseTermOracle
    (hBTN : Model.BTNOracleTM2)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (fam : PhaseBoxCircuitFamily M₀ hM₀) :
    Nonempty (PhaseTermOracle M₀ hM₀ fam) := by
  have hM16 : 16 ≤ M₀ := by omega
  let sizeQ : PhaseBoxQuery M₀ → ℕ := fun q => q.box.M'
  have hM1024 : ∀ q : PhaseBoxQuery M₀, 1024 ≤ q.box.M' := fun q => le_trans hM₀ q.box.hM'
  have hSize2 : ∀ q : PhaseBoxQuery M₀, 2 ≤ sizeQ q := fun q => le_trans (by decide : 2 ≤ 1024) (hM1024 q)
  have hInLen : ∀ q : PhaseBoxQuery M₀, (ePhaseBoxQuery q).length ≤ 100 * (sizeQ q) ^ 1 := fun q => by
    simpa only [pow_one] using ePhaseBoxQuery_len_le hM16 q
  -- 1. `M_params` on `PhaseBoxQuery M₀`
  let M_params : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) nat3Enc (fun q => (q.box.M', (phaseP1 q.box.M', q.box.M'))) :=
    ptmQParams.spec.pullback phaseQueryToRaw (fun _ => rfl) (fun _ => rfl)
  have hpParams : PolySize sizeQ M_params := by
    have hP : PolyTM2 M_params := by
      rcases ptmQParams.poly with ⟨C, d, h⟩
      exact ⟨C, d, fun q => h (phaseQueryToRaw q)⟩
    exact polySize_of_polyTM2 hSize2 hP hInLen
  -- 2. `M_baseQ` on `PhaseBoxQuery M₀`
  let mProjBox : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) (ePhaseBoxInst (M₀ := M₀)) (fun q => q.box) :=
    (TM2Spec.fst (ePhaseBoxInst (M₀ := M₀)) natEnc).pullback (fun q => (q.box, q.idx))
      (fun _ => rfl) (fun _ => rfl)
  let M_baseQ : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) circuitDescEnc (fun q => fam.baseCirc q.box) :=
    TM2Spec.comp mProjBox fam.M_base
  have hpBaseQ : PolySize sizeQ M_baseQ := by
    have hpProj : PolySize sizeQ mProjBox := by
      have hP : PolyTM2 mProjBox := by
        rcases PolyTM2.fst (ePhaseBoxInst (M₀ := M₀)) natEnc with ⟨C, d, h⟩
        exact ⟨C, d, fun q => h (q.box, q.idx)⟩
      exact polySize_of_polyTM2 hSize2 hP hInLen
    rcases hpProj with ⟨C1, d1, h1⟩
    rcases fam.hBasePoly with ⟨C2, d2, h2⟩
    let D := max 1 (max d1 d2)
    refine ⟨10 * (100 + C1 + C2 + 2), D, fun q => ?_⟩
    have hs1 : 1 ≤ sizeQ q := by have := hSize2 q; omega
    have hS1 : 1 ≤ (sizeQ q) ^ D := one_le_pow₀ hs1
    have hIn : (ePhaseBoxQuery q).length ≤ 100 * (sizeQ q) ^ D :=
      le_trans (hInLen q) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
    have h1t : mProjBox.timeOf q ≤ C1 * (sizeQ q) ^ D :=
      le_trans (h1 q).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h1s : mProjBox.spaceOf q ≤ C1 * (sizeQ q) ^ D :=
      le_trans (h1 q).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h2t : fam.M_base.timeOf q.box ≤ C2 * (sizeQ q) ^ D :=
      le_trans (h2 q.box).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h2s : fam.M_base.spaceOf q.box ≤ C2 * (sizeQ q) ^ D :=
      le_trans (h2 q.box).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h1o := le_trans (tm2Spec_output_length_le_spaceOf mProjBox q) h1s
    have h2o := le_trans (tm2Spec_output_length_le_spaceOf fam.M_base q.box) h2s
    have hct := tm2Spec_comp_timeOf mProjBox fam.M_base q
    have hcs := tm2Spec_comp_spaceOf_le mProjBox fam.M_base q
    have hK : 10 * (100 + C1 + C2 + 2) * (sizeQ q) ^ D =
        10 * (100 * (sizeQ q) ^ D) + 10 * (C1 * (sizeQ q) ^ D) + 10 * (C2 * (sizeQ q) ^ D) + 20 * (sizeQ q) ^ D := by ring
    dsimp only [M_baseQ]; constructor <;> [rw [hct]; skip] <;> omega
  -- 3. `M_weights` on `PhaseBoxQuery M₀`
  let wiresFam : PhaseBoxQuery M₀ → List ℕ := fun q => List.range (2 * q.box.M')
  let uvsFam : PhaseBoxQuery M₀ → List IntPair := fun q =>
    phaseWeightsApprox q.box.ℓ_d q.box.M' (phaseP1 q.box.M')
      (phaseTupleRawOfIdx q.box.ℓ_d (phaseP1 q.box.M') q.idx) (phaseP0 q.box.M')
  let mWiresQ : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) BTNEngine.natListBitEnc wiresFam :=
    ptmQWires.spec.pullback phaseQueryToRaw (fun _ => rfl) (fun q => by
      simp only [wiresFam, phaseQueryToRaw, phaseBoxToRaw, List.length_replicate])
  let mWInQ : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) phaseWeightsInEnc
      (fun q => ((q.box.ℓ_d, q.box.M'), (phaseP1 q.box.M',
        (phaseTupleRawOfIdx q.box.ℓ_d (phaseP1 q.box.M') q.idx, phaseP0 q.box.M')))) :=
    ptmQPhaseWeightsIn.spec.pullback phaseQueryToRaw (fun _ => rfl) (fun _ => rfl)
  let mUvsQRaw := TM2Spec.comp mWInQ tmPhaseWeightsApprox
  let mUvsQ : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) intPairListEnc uvsFam :=
    mUvsQRaw.weaken (fun q => by
      dsimp only [mUvsQRaw, uvsFam]
      have hP16 : 16 ≤ phaseP1 q.box.M' := by unfold phaseP1; have := hM1024 q; omega
      have hraw := (phaseTupleToRaw_ofIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩).symm
      rw [hraw]
      exact tmPhaseWeightsApprox_fn_eq hP16 (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩)
        (phaseP0 q.box.M'))
      mUvsQRaw.timeOf mUvsQRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let M_weights : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) (pairBitEnc BTNEngine.natListBitEnc intPairListEnc)
      (fun q => (wiresFam q, uvsFam q)) :=
    TM2Spec.pair mWiresQ mUvsQ
  have hpWiresQ : PolySize sizeQ mWiresQ :=
    polySize_of_polyTM2 hSize2 (by rcases ptmQWires.poly with ⟨C, d, h⟩; exact ⟨C, d, fun q => h (phaseQueryToRaw q)⟩) hInLen
  have hpWInQ : PolySize sizeQ mWInQ :=
    polySize_of_polyTM2 hSize2 (by rcases ptmQPhaseWeightsIn.poly with ⟨C, d, h⟩; exact ⟨C, d, fun q => h (phaseQueryToRaw q)⟩) hInLen
  have hpUvsQ : PolySize sizeQ mUvsQ :=
    polySize_comp_valuePoly (val := phaseWeightsPadLen) hSize2 hInLen hpWInQ tmPhaseWeightsApprox_cost
      (cV := 3000) (dV := 1) (fun q => by
        have h16 : 16 ≤ q.box.M' := by have := hM1024 q; omega
        have hP0 := (phaseP0_bounds h16).2
        unfold phaseWeightsPadLen phaseP1; dsimp only [sizeQ]; rw [pow_one]; omega)
  have hpWeights : PolySize sizeQ M_weights := polySize_pair hSize2 hInLen hpWiresQ hpUvsQ
  -- 4. Invoke `matrixChain_driver_tm2`
  let wTrueFam : (q : PhaseBoxQuery M₀) → Fin (wiresFam q).length → ℂ := fun q t =>
    phaseTrueWeight q.box.ℓ_d q.box.M' (phaseP1 q.box.M')
      (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩)
      ⟨t.val, by simpa [wiresFam] using t.isLt⟩
  obtain ⟨M_mc, c_t, A_mc, d_mc, As_mc, ds_mc, hc_pos, _, hMC_err, hMC_cost⟩ :=
    matrixChain_driver_tm2 hBTN (r := 1) (C₁ := 3) (C₂ := 1212) (C₃ := 20)
      (by decide) (by decide) (by decide) (by decide)
      sizeQ (fun q => q.box.M') (fun q => phaseP1 q.box.M')
      hM1024 (fun q => by have := hM1024 q; omega) (fun _ => by simp [sizeQ])
      (fun q => by unfold phaseP1; have := hM1024 q; omega)
      100 1 hInLen M_params hpParams
      (fun q => fam.baseCirc q.box) M_baseQ hpBaseQ
      (fun q => fam.hInd q.box) (fun q => fam.hCov q.box)
      (fun q => by simpa using fam.hCard q.box)
      fam.C_edge (fun q => fam.hEdge q.box) (fun q => fam.hDeg q.box)
      (2 * fam.C_edge) 1 (fun q => by simpa only [pow_one] using fam.hVert q.box)
      wiresFam uvsFam M_weights hpWeights
      (fun q => by simp [wiresFam, uvsFam, phaseWeightsApprox_length])
      (fun q => by simp only [wiresFam, List.length_range]; have := hM1024 q; omega)
      (fun q w hw => by
        simp only [wiresFam, List.mem_range] at hw
        exact lt_of_lt_of_le hw (fam.hNWires q.box))
      wTrueFam
      (fun q => by
        have hrew : (∏ t : Fin (wiresFam q).length, max 1 ‖wTrueFam q t‖) =
            ∏ t : Fin (2 * q.box.M'), max 1 ‖phaseTrueWeight q.box.ℓ_d q.box.M' (phaseP1 q.box.M')
              (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩) t‖ := by
          refine Finset.prod_bij (fun t _ => ⟨t.val, by simpa [wiresFam] using t.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by simp [wiresFam]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hrew]
        exact phaseTrueWeight_prod_max_le (by have := hM1024 q; omega) _)
      (fun q t => by
        have hP16 : 16 ≤ phaseP1 q.box.M' := by unfold phaseP1; have := hM1024 q; omega
        have hP0_eq : mcP0 1 3 1212 q.box.M' (wiresFam q).length (phaseP1 q.box.M') = phaseP0 q.box.M' := by
          simp [wiresFam, phaseP0]
        rw [hP0_eq]
        have hraw := (phaseTupleToRaw_ofIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩).symm
        have hr := phaseWeightsApprox_hRound hP16
          (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩) (phaseP0 q.box.M')
          ⟨t.val, by simpa [wiresFam] using t.isLt⟩
        simpa only [uvsFam, wTrueFam, hraw] using hr)
  -- 5. Scalar machine `M_scalar` on `PhaseBoxQuery M₀`
  let lamFam : PhaseBoxQuery M₀ → IntPair := fun q =>
    phaseScalarApprox q.box.ℓ_d (phaseP1 q.box.M')
      (phaseTupleRawOfIdx q.box.ℓ_d (phaseP1 q.box.M') q.idx) (phaseP2 q.box.M')
  let mSInQ : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) phaseScalarInEnc
      (fun q => (q.box.ℓ_d, (phaseP1 q.box.M',
        (phaseTupleRawOfIdx q.box.ℓ_d (phaseP1 q.box.M') q.idx, phaseP2 q.box.M')))) :=
    ptmQPhaseScalarIn.spec.pullback phaseQueryToRaw (fun _ => rfl) (fun _ => rfl)
  let mScalarRaw := TM2Spec.comp mSInQ tmPhaseScalarApprox
  let M_scalar : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) intPairEnc lamFam :=
    mScalarRaw.weaken (fun q => by
      dsimp only [mScalarRaw, lamFam]
      have hP16 : 16 ≤ phaseP1 q.box.M' := by unfold phaseP1; have := hM1024 q; omega
      have hraw := (phaseTupleToRaw_ofIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩).symm
      rw [hraw]
      exact tmPhaseScalarApprox_fn_eq hP16 (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩)
        (phaseP2 q.box.M'))
      mScalarRaw.timeOf mScalarRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  have hpSInQ : PolySize sizeQ mSInQ :=
    polySize_of_polyTM2 hSize2 (by rcases ptmQPhaseScalarIn.poly with ⟨C, d, h⟩; exact ⟨C, d, fun q => h (phaseQueryToRaw q)⟩) hInLen
  have hpScalar : PolySize sizeQ M_scalar :=
    polySize_comp_valuePoly (val := phaseScalarPadLen) hSize2 hInLen hpSInQ tmPhaseScalarApprox_cost
      (cV := 3000) (dV := 1) (fun q => by
        have h16 : 16 ≤ q.box.M' := by have := hM1024 q; omega
        have hP0 := (phaseP0_bounds h16).2
        unfold phaseScalarPadLen phaseP2 phaseP1; dsimp only [sizeQ]; rw [pow_one]; omega)
  -- 6. Combine `M_scalar` and `M_mc` via `ptmRealDot`
  let Zof : PhaseBoxQuery M₀ → IntPair := fun q =>
    (matrixChainZ0 (fam.baseCirc q.box) (mcP0 1 3 1212 q.box.M' (wiresFam q).length (phaseP1 q.box.M')) (wiresFam q) (uvsFam q),
     matrixChainZ1 (fam.baseCirc q.box) (mcP0 1 3 1212 q.box.M' (wiresFam q).length (phaseP1 q.box.M')) (wiresFam q) (uvsFam q))
  let M_comb := TM2Spec.comp (TM2Spec.pair M_scalar M_mc) tmRealDot
  let M_term : TM2Spec (ePhaseBoxQuery (M₀ := M₀)) intBitEnc
      (fun q => phaseTermInt q.box.ℓ_d q.box.M' q.idx (Zof q)) :=
    M_comb.weaken (fun _ => rfl) M_comb.timeOf M_comb.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨A_t, D_t, A_s, D_sp, hComb⟩ := combine_scalar_mc_cost hSize2 (fun q => ePhaseBoxQuery_len_le hM16 q)
    M_scalar hpScalar M_mc tmRealDot polyTM2_realDot hc_pos hMC_cost
  refine ⟨{
    Zof := Zof
    hZ := fun q => by
      have he := hMC_err q
      have hlen : (wiresFam q).length = 2 * q.box.M' := List.length_range
      have hprod_eq : ∀ w ∈ baseSupport (fam.baseCirc q.box),
          (∏ t : Fin (wiresFam q).length,
            if extendWire (fam.baseCirc q.box) w ((wiresFam q)[t.val]'t.isLt) then wTrueFam q t else 1) =
          ∏ t : Fin (2 * q.box.M'),
            if extendWire (fam.baseCirc q.box) w ((List.range (2 * q.box.M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
              phaseTrueWeight q.box.ℓ_d q.box.M' (phaseP1 q.box.M')
                (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩) t
            else 1 := fun w _ => by
        refine Finset.prod_bij (fun t _ => ⟨t.val, by simpa [wiresFam] using t.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by simp [wiresFam]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hsum_eq : ∑ w ∈ baseSupport (fam.baseCirc q.box),
          (∏ t : Fin (wiresFam q).length,
            if extendWire (fam.baseCirc q.box) w ((wiresFam q)[t.val]'t.isLt) then wTrueFam q t else 1) =
          ∑ w ∈ baseSupport (fam.baseCirc q.box), ∏ t : Fin (2 * q.box.M'),
            if extendWire (fam.baseCirc q.box) w ((List.range (2 * q.box.M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
              phaseTrueWeight q.box.ℓ_d q.box.M' (phaseP1 q.box.M')
                (phaseTupleOfIdx q.box.ℓ_d (phaseP1 q.box.M') ⟨q.idx, q.hIdx⟩) t
            else 1 := Finset.sum_congr rfl hprod_eq
      dsimp only [Zof]
      rw [← hsum_eq]
      have hcast : ((2 * q.box.M' * phaseP0 q.box.M' : ℕ) : ℤ) =
          ((wiresFam q).length : ℤ) * (mcP0 1 3 1212 q.box.M' (wiresFam q).length (phaseP1 q.box.M') : ℤ) := by
        rw [hlen, Nat.cast_mul]; rfl
      rw [hcast]
      exact he
    M_term := M_term
    c_t := c_t
    hc_pos := hc_pos
    A_t := A_t
    d_t := D_t
    A_s := A_s
    d_s := D_sp
    hCost := hComb
  }⟩

end PrimeDirichletTM2.TM2.MultSummatory
