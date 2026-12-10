import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.BTNEngine.MatrixChainResidueLoop

/-!
# Constructive `FinTM2` Driver for Paper Lemma 6 (`lem:matrix-chain`)

Main theorem `matrixChain_driver_tm2` assembling `tmAttachCRTMatrixChain`,
`contractCircuitFamilyTM2`, `tmFirstKPrimes`, `build_residue_loop_tm2`, and `tmSignedCRTRecon`
into a `Model.TM2IODiscipline` `FinTM2` machine realizing Paper Lemma 6 with exact integer
contractions `(Z₀, Z₁)`, `2^(-P₁)` complex approximation error, subexponential bit time
`A_t * s^d_t * 2^(c_t * s / √(log s))`, and `poly(s)` working space.
Also re-exports `unweighted_circuit_contraction_tm2` from `MatrixChainHelpers`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath
open scoped BigOperators

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

private lemma ceil_div_le_self {K b : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b) :
    (K + b - 1) / b ≤ K := by
  refine Nat.div_le_of_le_mul ?_
  have h1 : 1 * K + (b - 1) * 1 ≤ 1 * K + (b - 1) * K :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hK) _
  have h2 : 1 * K + (b - 1) * K = b * K := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hb]
  omega

/-- Lift a `PolySize` machine on `α` along a `PolySize` projection `mFstA : MCQuery → α`. -/
private lemma mc_lift_polySize
    {α γ : Type} {eInst : α → List Bool} {eg : γ → List Bool}
    {size : α → ℕ} {PRecFam : α → ℕ}
    {mFstA : TM2Spec (mcQueryEnc eInst PRecFam) eInst (fun x => x.val.1)}
    (hSizeQ : ∀ x : MCQuery α PRecFam, 2 ≤ size x.val.1)
    {qC qD : ℕ} (hQInLen : ∀ x : MCQuery α PRecFam, (mcQueryEnc eInst PRecFam x).length ≤ qC * (size x.val.1) ^ qD)
    (hpFstA : PolySize (fun x => size x.val.1) mFstA)
    {g : α → γ} (Mg : TM2Spec eInst eg g) (hMg : PolySize size Mg) :
    PolySize (fun x => size x.val.1) (TM2Spec.comp mFstA Mg) := by
  rcases hpFstA with ⟨Cf, df, hMf⟩
  rcases hMg with ⟨Cg, dg, hMg⟩
  let D := max (max qD df) dg
  let K := 10 * (qC + Cf + Cg + 2)
  refine ⟨K, D, fun x => ?_⟩
  have hs1 : 1 ≤ size x.val.1 := by have := hSizeQ x; omega
  have hS1 : 1 ≤ (size x.val.1) ^ D := one_le_pow₀ hs1
  have hIn : (mcQueryEnc eInst PRecFam x).length ≤ qC * (size x.val.1) ^ D :=
    le_trans (hQInLen x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left qD df) (le_max_left _ dg))))
  have hf1 : mFstA.timeOf x ≤ Cf * (size x.val.1) ^ D :=
    le_trans (hMf x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right qD df) (le_max_left _ dg))))
  have hf2 : mFstA.spaceOf x ≤ Cf * (size x.val.1) ^ D :=
    le_trans (hMf x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right qD df) (le_max_left _ dg))))
  have hg1 : Mg.timeOf x.val.1 ≤ Cg * (size x.val.1) ^ D :=
    le_trans (hMg x.val.1).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right (max qD df) dg)))
  have hg2 : Mg.spaceOf x.val.1 ≤ Cg * (size x.val.1) ^ D :=
    le_trans (hMg x.val.1).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right (max qD df) dg)))
  have hfo : (eInst x.val.1).length ≤ Cf * (size x.val.1) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf mFstA x) hf2
  have hgo : (eg (g x.val.1)).length ≤ Cg * (size x.val.1) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf Mg x.val.1) hg2
  have hct := tm2Spec_comp_timeOf mFstA Mg x
  have hcs := tm2Spec_comp_spaceOf_le mFstA Mg x
  have hK : K * (size x.val.1) ^ D = 10 * (qC * (size x.val.1) ^ D) +
      10 * (Cf * (size x.val.1) ^ D) + 10 * (Cg * (size x.val.1) ^ D) + 20 * (size x.val.1) ^ D := by
    dsimp only [K]; ring
  dsimp only
  constructor <;> [rw [hct]; skip] <;> omega

/-- Polynomial size bound for computing `firstKPrimes (PRecFam a + 1)` from a `PolySize`
machine for `PRecFam a + 1` when `PRecFam a + 8 ≤ A * (size a)^2`. -/
private lemma mc_firstKPrimes_polySize
    {α : Type} {eInst : α → List Bool} {size PRecFam : α → ℕ}
    (hSize2 : ∀ a, 2 ≤ size a)
    {inLenC inLenD : ℕ} (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    {A : ℕ} (hA1 : 1 ≤ A) (hPR_le : ∀ a, PRecFam a + 8 ≤ A * (size a) ^ 2)
    {mNcrt : TM2Spec eInst natEnc (fun a => PRecFam a + 1)}
    (hpNcrt : PolySize size mNcrt) :
    PolySize size (TM2Spec.comp mNcrt ArithSubroutines.tmFirstKPrimes) := by
  rcases hpNcrt with ⟨Cn, dn, hN⟩
  let D := max (max inLenD dn) 14
  let Cfk := 2 * 10 ^ 21 * A ^ 7
  let K := 20 * (inLenC + Cn + Cfk + 2)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize2 a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hIn : (eInst a).length ≤ inLenC * (size a) ^ D :=
    le_trans (hInLen a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left inLenD dn) (le_max_left _ 14))))
  have hN1 : mNcrt.timeOf a ≤ Cn * (size a) ^ D :=
    le_trans (hN a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right inLenD dn) (le_max_left _ 14))))
  have hN2 : mNcrt.spaceOf a ≤ Cn * (size a) ^ D :=
    le_trans (hN a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right inLenD dn) (le_max_left _ 14))))
  have hNo : (natEnc (PRecFam a + 1)).length ≤ Cn * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf mNcrt a) hN2
  have hL : PRecFam a + 1 + 1 ≤ A * (size a) ^ 2 := by have := hPR_le a; omega
  have hLlen : (natEnc (PRecFam a + 1)).length + 1 ≤ A * (size a) ^ 2 := by
    have := natEnc_length_le_self (PRecFam a + 1); have := hPR_le a; omega
  have hfk := ArithSubroutines.tmFirstKPrimes_cost (PRecFam a + 1)
  have h5 : (PRecFam a + 1 + 1) ^ 5 ≤ A ^ 5 * (size a) ^ 10 := by
    calc _ ≤ (A * (size a) ^ 2) ^ 5 := Nat.pow_le_pow_left hL 5
      _ = A ^ 5 * (size a) ^ 10 := by rw [mul_pow, ← pow_mul]
  have h2 : ((natEnc (PRecFam a + 1)).length + 1) ^ 2 ≤ A ^ 2 * (size a) ^ 4 := by
    calc _ ≤ (A * (size a) ^ 2) ^ 2 := Nat.pow_le_pow_left hLlen 2
      _ = A ^ 2 * (size a) ^ 4 := by rw [mul_pow, ← pow_mul]
  have hprod14 : (PRecFam a + 1 + 1) ^ 5 * ((natEnc (PRecFam a + 1)).length + 1) ^ 2 ≤
      A ^ 7 * (size a) ^ 14 := by
    calc _ ≤ (A ^ 5 * (size a) ^ 10) * (A ^ 2 * (size a) ^ 4) := Nat.mul_le_mul h5 h2
      _ = A ^ 7 * (size a) ^ 14 := by ring
  have h14D : (size a) ^ 14 ≤ (size a) ^ D := Nat.pow_le_pow_right hs1 (le_max_right _ _)
  have h4D : (size a) ^ 4 ≤ (size a) ^ D :=
    le_trans (Nat.pow_le_pow_right hs1 (by decide : 4 ≤ 14)) h14D
  have hA7 : 1 ≤ A ^ 7 := Nat.pow_pos hA1
  have hA7S : 1 ≤ A ^ 7 * (size a) ^ D := Nat.mul_pos hA7 hS1
  have hcfk : Cfk * (size a) ^ D = 2 * 10 ^ 21 * (A ^ 7 * (size a) ^ D) := by dsimp only [Cfk]; ring
  have hfkT : ArithSubroutines.tmFirstKPrimes.timeOf (PRecFam a + 1) ≤ Cfk * (size a) ^ D := by
    have h3 : A ^ 7 * (size a) ^ 14 ≤ A ^ 7 * (size a) ^ D := Nat.mul_le_mul_left _ h14D
    have hmul : 10 ^ 21 * ((PRecFam a + 1 + 1) ^ 5 * ((natEnc (PRecFam a + 1)).length + 1) ^ 2) ≤
        10 ^ 21 * (A ^ 7 * (size a) ^ D) := Nat.mul_le_mul_left _ (le_trans hprod14 h3)
    have hfk1 := hfk.1; rw [mul_assoc] at hfk1
    omega
  have hfkS : ArithSubroutines.tmFirstKPrimes.spaceOf (PRecFam a + 1) ≤ Cfk * (size a) ^ D := by
    have hmul : (PRecFam a + 1 + 1) * ((natEnc (PRecFam a + 1)).length + 1) ≤ A ^ 2 * (size a) ^ 4 := by
      calc _ ≤ (A * (size a) ^ 2) * (A * (size a) ^ 2) := Nat.mul_le_mul hL hLlen
        _ = A ^ 2 * (size a) ^ 4 := by ring
    have h27 : A ^ 2 ≤ A ^ 7 := Nat.pow_le_pow_right hA1 (by decide)
    have h3 : A ^ 2 * (size a) ^ 4 ≤ A ^ 7 * (size a) ^ D := Nat.mul_le_mul h27 h4D
    have hfk2 := hfk.2; rw [mul_assoc] at hfk2
    have hle : 3 * 10 ^ 9 * ((PRecFam a + 1 + 1) * ((natEnc (PRecFam a + 1)).length + 1)) ≤
        3 * 10 ^ 9 * (A ^ 7 * (size a) ^ D) := Nat.mul_le_mul_left _ (le_trans hmul h3)
    omega
  have hfkO := le_trans (tm2Spec_output_length_le_spaceOf ArithSubroutines.tmFirstKPrimes (PRecFam a + 1)) hfkS
  have hct := tm2Spec_comp_timeOf mNcrt ArithSubroutines.tmFirstKPrimes a
  have hcs := tm2Spec_comp_spaceOf_le mNcrt ArithSubroutines.tmFirstKPrimes a
  have hKeq : K * (size a) ^ D = 20 * (inLenC * (size a) ^ D) + 20 * (Cn * (size a) ^ D) +
      20 * (Cfk * (size a) ^ D) + 40 * (size a) ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

/-- Per-component time and space bounds for one CRT reconstruction branch `mZ = ((mQs, mInit ∘ M_loop), mPRec) ∘ tmSignedCRTRecon`. -/
private lemma mc_crt_branch_bounds
    {α : Type} {eInst : α → List Bool} {size PRecFam : α → ℕ}
    {resFn : ResLoopSt α PRecFam → List ℕ} {initSt : α → ResLoopSt α PRecFam}
    (mInit : TM2Spec eInst (resLoopEnc eInst PRecFam) initSt)
    (mQs : TM2Spec eInst natListBitEnc (fun a => ArithSubroutines.firstKPrimes (PRecFam a + 1)))
    (mPRec : TM2Spec eInst natEnc PRecFam)
    (M_loop : TM2Spec (resLoopEnc eInst PRecFam) natListBitEnc resFn)
    {c_t : ℝ} {A_t0 d_t0 : ℕ}
    {inLenC Ci Cq Cp Bs Bt C_sp0 C_sp Ccrt dcrt D_sp0 D_sp D_tm : ℕ}
    (hCrt : ∀ x, ArithSubroutines.tmSignedCRTRecon.timeOf x ≤ Ccrt * ((ArithSubroutines.crtInEnc x).length + 1) ^ dcrt ∧
      ArithSubroutines.tmSignedCRTRecon.spaceOf x ≤ Ccrt * ((ArithSubroutines.crtInEnc x).length + 1) ^ dcrt)
    (hCsp0_def : 20 * (inLenC + Ci + Cq + Cp + Bs + 10) ≤ C_sp0)
    (hDsp_ge : D_sp0 ≤ D_sp ∧ D_sp0 * dcrt ≤ D_sp)
    (hCsp_def : 100 * (C_sp0 + Ccrt * (10 * C_sp0 + 10) ^ dcrt + 10) ≤ C_sp)
    (hDtm_ge : D_sp ≤ D_tm)
    (a : α) (hs1 : 1 ≤ size a)
    (hIn0 : (eInst a).length ≤ inLenC * (size a) ^ D_sp0)
    (hIt0 : mInit.timeOf a ≤ Ci * (size a) ^ D_sp0)
    (hIs0 : mInit.spaceOf a ≤ Ci * (size a) ^ D_sp0)
    (hQt0 : mQs.timeOf a ≤ Cq * (size a) ^ D_sp0)
    (hQs0 : mQs.spaceOf a ≤ Cq * (size a) ^ D_sp0)
    (hPt0 : mPRec.timeOf a ≤ Cp * (size a) ^ D_sp0)
    (hPs0 : mPRec.spaceOf a ≤ Cp * (size a) ^ D_sp0)
    (hLs : M_loop.spaceOf (initSt a) ≤ Bs * (size a) ^ D_sp0)
    (hLt : M_loop.timeOf (initSt a) ≤ Bt * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) :
    let mZ := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQs (TM2Spec.comp mInit M_loop)) mPRec)
      ArithSubroutines.tmSignedCRTRecon
    mZ.timeOf a ≤ 16 * (Bt * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
        10 * (C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) ∧
    mZ.spaceOf a ≤ 10 * (C_sp0 * (size a) ^ D_sp) +
        3 * (Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp) + 100 * (size a) ^ D_sp ∧
    (intBitEnc (ArithSubroutines.signedCRTRecon
      ((ArithSubroutines.firstKPrimes (PRecFam a + 1), resFn (initSt a)), PRecFam a))).length ≤
        Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp := by
  intro mZ
  have hEB1 : 1 ≤ expBudget c_t A_t0 d_t0 (size a) := by unfold expBudget; omega
  have hS0_1 : 1 ≤ (size a) ^ D_sp0 := one_le_pow₀ hs1
  have hS_1 : 1 ≤ (size a) ^ D_sp := one_le_pow₀ hs1
  have hT_1 : 1 ≤ (size a) ^ D_tm := one_le_pow₀ hs1
  have hD0D : (size a) ^ D_sp0 ≤ (size a) ^ D_sp := Nat.pow_le_pow_right hs1 hDsp_ge.1
  have hDDt : (size a) ^ D_sp ≤ (size a) ^ D_tm := Nat.pow_le_pow_right hs1 hDtm_ge
  have hIo0 := le_trans (tm2Spec_output_length_le_spaceOf mInit a) hIs0
  have hQo0 : (listBitEnc natEnc (ArithSubroutines.firstKPrimes (PRecFam a + 1))).length ≤ Cq * (size a) ^ D_sp0 :=
    le_trans (tm2Spec_output_length_le_spaceOf mQs a) hQs0
  have hPo0 := le_trans (tm2Spec_output_length_le_spaceOf mPRec a) hPs0
  have hRo : (listBitEnc natEnc (resFn (initSt a))).length ≤ Bs * (size a) ^ D_sp0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_loop (initSt a)) hLs
  have hCsp0 : 20 * (inLenC * (size a) ^ D_sp0) + 20 * (Ci * (size a) ^ D_sp0) +
      20 * (Cq * (size a) ^ D_sp0) + 20 * (Cp * (size a) ^ D_sp0) +
      20 * (Bs * (size a) ^ D_sp0) + 200 * (size a) ^ D_sp0 ≤ C_sp0 * (size a) ^ D_sp0 := by
    have h1 : 20 * (inLenC + Ci + Cq + Cp + Bs + 10) * (size a) ^ D_sp0 ≤ C_sp0 * (size a) ^ D_sp0 :=
      Nat.mul_le_mul_right _ hCsp0_def
    have h2 : 20 * (inLenC + Ci + Cq + Cp + Bs + 10) * (size a) ^ D_sp0 =
        20 * (inLenC * (size a) ^ D_sp0) + 20 * (Ci * (size a) ^ D_sp0) +
        20 * (Cq * (size a) ^ D_sp0) + 20 * (Cp * (size a) ^ D_sp0) +
        20 * (Bs * (size a) ^ D_sp0) + 200 * (size a) ^ D_sp0 := by ring
    omega
  have hRs_s : (TM2Spec.comp mInit M_loop).spaceOf a ≤ C_sp0 * (size a) ^ D_sp0 := by
    have h1 := tm2Spec_comp_spaceOf_le mInit M_loop a
    simp only [natListBitEnc] at h1; omega
  let crtIn : (List ℕ × List ℕ) × ℕ :=
    ((ArithSubroutines.firstKPrimes (PRecFam a + 1), resFn (initSt a)), PRecFam a)
  have h10C : (10 * C_sp0 + 10) * (size a) ^ D_sp0 =
      10 * (C_sp0 * (size a) ^ D_sp0) + 10 * (size a) ^ D_sp0 := by ring
  have hCrtIn : (ArithSubroutines.crtInEnc crtIn).length + 1 ≤ (10 * C_sp0 + 10) * (size a) ^ D_sp0 := by
    dsimp only [crtIn]
    simp only [ArithSubroutines.crtInEnc, pairBitEnc_length, ArithSubroutines.natListBitEnc]
    omega
  have hCrtB : ArithSubroutines.tmSignedCRTRecon.timeOf crtIn ≤ Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp ∧
      ArithSubroutines.tmSignedCRTRecon.spaceOf crtIn ≤ Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp := by
    have hp : ((ArithSubroutines.crtInEnc crtIn).length + 1) ^ dcrt ≤ (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp := by
      calc _ ≤ ((10 * C_sp0 + 10) * (size a) ^ D_sp0) ^ dcrt := Nat.pow_le_pow_left hCrtIn dcrt
        _ = (10 * C_sp0 + 10) ^ dcrt * (size a) ^ (D_sp0 * dcrt) := by rw [mul_pow, ← pow_mul]
        _ ≤ (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 hDsp_ge.2)
    exact ⟨by simpa only [mul_assoc] using le_trans (hCrt crtIn).1 (Nat.mul_le_mul_left _ hp),
      by simpa only [mul_assoc] using le_trans (hCrt crtIn).2 (Nat.mul_le_mul_left _ hp)⟩
  have hZo := le_trans (tm2Spec_output_length_le_spaceOf ArithSubroutines.tmSignedCRTRecon crtIn) hCrtB.2
  have hCsp0_D : C_sp0 * (size a) ^ D_sp0 ≤ C_sp0 * (size a) ^ D_sp := Nat.mul_le_mul_left _ hD0D
  have hZ_s : mZ.spaceOf a ≤ 10 * (C_sp0 * (size a) ^ D_sp) +
      3 * (Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp) + 100 * (size a) ^ D_sp := by
    have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.pair mQs (TM2Spec.comp mInit M_loop)) mPRec)
      ArithSubroutines.tmSignedCRTRecon a
    have h2 := tm2Spec_pair_spaceOf_le (TM2Spec.pair mQs (TM2Spec.comp mInit M_loop)) mPRec a
    have h3 := tm2Spec_pair_spaceOf_le mQs (TM2Spec.comp mInit M_loop) a
    simp only [pairBitEnc_length, natListBitEnc] at h1 h2 h3
    dsimp only [crtIn] at hCrtB hZo
    dsimp only [mZ]; omega
  have hRs_t : (TM2Spec.comp mInit M_loop).timeOf a ≤
      2 * (Bt * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
      C_sp0 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) := by
    rw [tm2Spec_comp_timeOf]; simp only [natListBitEnc]
    have h1 : 2 * mInit.timeOf a + 4 * (eInst a).length + 4 * (resLoopEnc eInst PRecFam (initSt a)).length +
        4 * (listBitEnc natEnc (resFn (initSt a))).length + 18 ≤ C_sp0 * (size a) ^ D_tm := by
      have : C_sp0 * (size a) ^ D_sp0 ≤ C_sp0 * (size a) ^ D_tm := Nat.mul_le_mul_left _ (le_trans hD0D hDDt)
      omega
    have h1' := le_trans h1 (Nat.le_mul_of_pos_right _ hEB1)
    omega
  have hCsp_eq : 100 * (C_sp0 * (size a) ^ D_sp) +
      100 * (Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp) + 1000 * (size a) ^ D_sp ≤
      C_sp * (size a) ^ D_sp := by
    have h1 := Nat.mul_le_mul_right ((size a) ^ D_sp) hCsp_def
    have h2 : 100 * (C_sp0 + Ccrt * (10 * C_sp0 + 10) ^ dcrt + 10) * (size a) ^ D_sp =
        100 * (C_sp0 * (size a) ^ D_sp) +
        100 * (Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp) + 1000 * (size a) ^ D_sp := by ring
    omega
  have hC0_Dtm : C_sp0 * (size a) ^ D_sp0 ≤ C_sp0 * (size a) ^ D_tm :=
    Nat.mul_le_mul_left _ (le_trans hD0D hDDt)
  have hC0_le_Csp : 20 * (C_sp0 * (size a) ^ D_tm) ≤ C_sp * (size a) ^ D_tm := by
    have : 20 * C_sp0 ≤ C_sp := by omega
    calc 20 * (C_sp0 * (size a) ^ D_tm) = (20 * C_sp0) * (size a) ^ D_tm := by ring
      _ ≤ C_sp * (size a) ^ D_tm := Nat.mul_le_mul_right _ this
  have hCsp_SpTm : C_sp * (size a) ^ D_sp ≤ C_sp * (size a) ^ D_tm := Nat.mul_le_mul_left _ hDDt
  have hCrt_le_Csp : Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp ≤ C_sp * (size a) ^ D_tm :=
    le_trans (by omega) hCsp_SpTm
  have hCsp_eb : C_sp * (size a) ^ D_tm ≤ C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
    Nat.le_mul_of_pos_right _ hEB1
  have hC0_eb : 20 * (C_sp0 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) ≤
      C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) := by
    calc 20 * (C_sp0 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a))
        = (20 * (C_sp0 * (size a) ^ D_tm)) * expBudget c_t A_t0 d_t0 (size a) := by ring
      _ ≤ C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) := Nat.mul_le_mul_right _ hC0_le_Csp
  have h100 : 200 ≤ C_sp * (size a) ^ D_tm := by
    have : 1000 ≤ C_sp := by omega
    calc 200 ≤ C_sp * 1 := by omega
      _ ≤ C_sp * (size a) ^ D_tm := Nat.mul_le_mul_left _ hT_1
  have hZ_t : mZ.timeOf a ≤ 16 * (Bt * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
      10 * (C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) := by
    dsimp only [mZ]
    rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_pair_timeOf]
    simp only [pairBitEnc_length, natListBitEnc]
    have hCrt_t : ArithSubroutines.tmSignedCRTRecon.timeOf crtIn ≤ C_sp * (size a) ^ D_tm :=
      le_trans hCrtB.1 hCrt_le_Csp
    have hZo' : (intBitEnc (ArithSubroutines.signedCRTRecon crtIn)).length ≤ C_sp * (size a) ^ D_tm :=
      le_trans hZo hCrt_le_Csp
    dsimp only [crtIn] at hCrt_t hZo'
    omega
  exact ⟨hZ_t, hZ_s, hZo⟩

/-- Wrap a `TM2Spec` into a strict-IO `FinTM2` preserving subexponential time and polynomial space. -/
private lemma mc_wrap_strict_io
    {α : Type} {eInst : α → List Bool} {size : α → ℕ} {f : α → IntPair}
    (hSize2 : ∀ a, 2 ≤ size a)
    {inLenC inLenD C_tm D_tm C_sp D_sp A_t0 d_t0 : ℕ} {c_t : ℝ} (hc_pos : 0 < c_t)
    (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (hIn_le : inLenC ≤ C_sp ∧ inLenD ≤ D_tm ∧ D_sp ≤ D_tm)
    (mPair : TM2Spec eInst intPairEnc f)
    (hPairBnd : ∀ a,
      mPair.timeOf a ≤ C_tm * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) ∧
      mPair.spaceOf a ≤ C_sp * (size a) ^ D_sp) :
    ∃ (M : TM2Spec eInst intPairEnc f) (A_t d_t A_s d_s : ℕ),
      Model.TM2IODiscipline M.tm ∧
      (∀ a : α,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
        M.spaceOf a ≤ A_s * (size a) ^ d_s) := by
  let strict := tm2SpecToStrictIO_perInstance mPair
  let M_fin : TM2Spec eInst intPairEnc f :=
    TM2Spec.of_perInstanceOutputs strict.machine strict.io strict.timeOf strict.spaceOf
      (fun a => ⟨strict.runs a⟩)
  refine ⟨M_fin, (2 * C_tm + 20 * C_sp + 20) * (A_t0 + 2), D_tm + d_t0,
    4 * C_sp + 4 * inLenC + 10, max D_sp inLenD, strict.io, fun a => ?_⟩
  have hs2 := hSize2 a; have hs1 : 1 ≤ size a := by omega
  have hEB1 : 1 ≤ expBudget c_t A_t0 d_t0 (size a) := by unfold expBudget; omega
  have hOutL : (intPairEnc (f a)).length ≤ C_sp * (size a) ^ D_sp :=
    le_trans (tm2Spec_output_length_le_spaceOf mPair a) (hPairBnd a).2
  have hInS : (eInst a).length ≤ inLenC * (size a) ^ max D_sp inLenD :=
    le_trans (hInLen a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _)))
  have hSpD : (size a) ^ D_sp ≤ (size a) ^ max D_sp inLenD :=
    Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hInT : (eInst a).length ≤ C_sp * (size a) ^ D_tm :=
    le_trans (le_trans (hInLen a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 hIn_le.2.1)))
      (Nat.mul_le_mul_right _ hIn_le.1)
  have hOutT : (intPairEnc (f a)).length ≤ C_sp * (size a) ^ D_tm :=
    le_trans hOutL (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 hIn_le.2.2))
  constructor
  · have hnat : M_fin.timeOf a ≤ (2 * C_tm + 20 * C_sp + 20) * (size a) ^ D_tm *
        expBudget c_t A_t0 d_t0 (size a) := by
      change 2 * mPair.timeOf a + 4 * (eInst a).length + 4 * (intPairEnc (f a)).length + 12 ≤ _
      have ht := (hPairBnd a).1
      have h1 : 1 ≤ (size a) ^ D_tm := one_le_pow₀ hs1
      have hCsp_eb : C_sp * (size a) ^ D_tm ≤ C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
        Nat.le_mul_of_pos_right _ hEB1
      have h1_eb : (size a) ^ D_tm ≤ (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
        Nat.le_mul_of_pos_right _ hEB1
      have hring : (2 * C_tm + 20 * C_sp + 20) * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) =
          2 * (C_tm * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
          20 * (C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
          20 * ((size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) := by ring
      omega
    have hreal : (M_fin.timeOf a : ℝ) ≤
        ((2 * C_tm + 20 * C_sp + 20 : ℕ) : ℝ) * (size a : ℝ) ^ D_tm *
          (expBudget c_t A_t0 d_t0 (size a) : ℝ) := by exact_mod_cast hnat
    have heb := expBudget_le_real hc_pos (A_t := A_t0) (d_t := d_t0) hs2
    have hnn : (0 : ℝ) ≤ ((2 * C_tm + 20 * C_sp + 20 : ℕ) : ℝ) * (size a : ℝ) ^ D_tm :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    calc (M_fin.timeOf a : ℝ)
        ≤ ((2 * C_tm + 20 * C_sp + 20 : ℕ) : ℝ) * (size a : ℝ) ^ D_tm *
            (((A_t0 + 2 : ℕ) : ℝ) * (size a : ℝ) ^ d_t0 *
              (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ)))) :=
          le_trans hreal (mul_le_mul_of_nonneg_left heb hnn)
      _ = (((2 * C_tm + 20 * C_sp + 20) * (A_t0 + 2) : ℕ) : ℝ) * (size a : ℝ) ^ (D_tm + d_t0) *
            (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) := by
          push_cast; rw [pow_add]; ring
  · change max (mPair.spaceOf a) (max (eInst a).length (intPairEnc (f a)).length) + 1 +
        (eInst a).length + (intPairEnc (f a)).length ≤ _
    have h1 : 1 ≤ (size a) ^ max D_sp inLenD := one_le_pow₀ hs1
    have hPs : mPair.spaceOf a ≤ C_sp * (size a) ^ max D_sp inLenD :=
      le_trans (hPairBnd a).2 (Nat.mul_le_mul_left _ hSpD)
    have hOs : (intPairEnc (f a)).length ≤ C_sp * (size a) ^ max D_sp inLenD :=
      le_trans hOutL (Nat.mul_le_mul_left _ hSpD)
    have hmax : max (mPair.spaceOf a) (max (eInst a).length (intPairEnc (f a)).length) ≤
        (C_sp + inLenC) * (size a) ^ max D_sp inLenD :=
      max_le (le_trans hPs (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        (max_le (le_trans hInS (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
          (le_trans hOs (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    have hring : (4 * C_sp + 4 * inLenC + 10) * (size a) ^ max D_sp inLenD =
        4 * (C_sp * (size a) ^ max D_sp inLenD) + 4 * (inLenC * (size a) ^ max D_sp inLenD) +
        10 * (size a) ^ max D_sp inLenD := by ring
    have hmax_ring : (C_sp + inLenC) * (size a) ^ max D_sp inLenD =
        C_sp * (size a) ^ max D_sp inLenD + inLenC * (size a) ^ max D_sp inLenD := by ring
    omega

/-- Assemble the two residue-collection loops, signed CRT reconstructions, pairing, and strict-IO
wrapper into the final `Model.TM2IODiscipline` machine with explicit subexponential time and
polynomial space bounds. -/
private lemma mc_assemble_pair_tm2
    {α : Type} {eInst : α → List Bool} {size PRecFam : α → ℕ}
    (hSize2 : ∀ a, 2 ≤ size a)
    {inLenC inLenD : ℕ} (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    {res0Fn res1Fn : ResLoopSt α PRecFam → List ℕ}
    {initSt : α → ResLoopSt α PRecFam}
    (mInit : TM2Spec eInst (resLoopEnc eInst PRecFam) initSt) (hpInit : PolySize size mInit)
    (mQs : TM2Spec eInst natListBitEnc (fun a => ArithSubroutines.firstKPrimes (PRecFam a + 1)))
    (hpQs : PolySize size mQs)
    (mPRec : TM2Spec eInst natEnc PRecFam) (hpPRec : PolySize size mPRec)
    (M_loop0 : TM2Spec (resLoopEnc eInst PRecFam) natListBitEnc res0Fn)
    (M_loop1 : TM2Spec (resLoopEnc eInst PRecFam) natListBitEnc res1Fn)
    {c_t : ℝ} {A_t0 d_t0 Bt0 dbt0 Bs0 dbs0 Bt1 dbt1 Bs1 dbs1 : ℕ} (hc_pos : 0 < c_t)
    (hLoop0 : ∀ a,
      M_loop0.timeOf (initSt a) ≤ Bt0 * (size a) ^ dbt0 * expBudget c_t A_t0 d_t0 (size a) ∧
      M_loop0.spaceOf (initSt a) ≤ Bs0 * (size a) ^ dbs0)
    (hLoop1 : ∀ a,
      M_loop1.timeOf (initSt a) ≤ Bt1 * (size a) ^ dbt1 * expBudget c_t A_t0 d_t0 (size a) ∧
      M_loop1.spaceOf (initSt a) ≤ Bs1 * (size a) ^ dbs1)
    {Z0Fam Z1Fam : α → ℤ}
    (hExact : ∀ a,
      ArithSubroutines.signedCRTRecon
        ((ArithSubroutines.firstKPrimes (PRecFam a + 1), res0Fn (initSt a)), PRecFam a) = Z0Fam a ∧
      ArithSubroutines.signedCRTRecon
        ((ArithSubroutines.firstKPrimes (PRecFam a + 1), res1Fn (initSt a)), PRecFam a) = Z1Fam a) :
    ∃ (M : TM2Spec eInst intPairEnc (fun a => (Z0Fam a, Z1Fam a)))
      (A_t d_t A_s d_s : ℕ),
      Model.TM2IODiscipline M.tm ∧
      (∀ a : α,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
        M.spaceOf a ≤ A_s * (size a) ^ d_s) := by
  let mZ0Raw := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQs (TM2Spec.comp mInit M_loop0)) mPRec)
    ArithSubroutines.tmSignedCRTRecon
  let mZ1Raw := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQs (TM2Spec.comp mInit M_loop1)) mPRec)
    ArithSubroutines.tmSignedCRTRecon
  let mPairRaw := TM2Spec.pair mZ0Raw mZ1Raw
  let mPair : TM2Spec eInst intPairEnc (fun a => (Z0Fam a, Z1Fam a)) :=
    mPairRaw.weaken (fun a => Prod.ext (hExact a).1 (hExact a).2)
      mPairRaw.timeOf mPairRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  rcases hpInit with ⟨Ci, di, hInit⟩
  rcases hpQs with ⟨Cq, dq, hQs⟩
  rcases hpPRec with ⟨Cp, dp, hPRp⟩
  rcases polyTM2_signedCRTRecon with ⟨Ccrt, dcrt, hCrt⟩
  let D_sp0 := max (max (max inLenD di) (max dq dp)) (max dbs0 dbs1)
  let C_sp0 := 20 * (inLenC + Ci + Cq + Cp + Bs0 + Bs1 + 10)
  let D_sp := max D_sp0 (D_sp0 * dcrt)
  let C_sp := 100 * (C_sp0 + Ccrt * (10 * C_sp0 + 10) ^ dcrt + 10)
  let D_tm := max D_sp (max dbt0 dbt1)
  let C_tm := 200 * (C_sp + Bt0 + Bt1 + 10)
  have hPairBnd : ∀ a : α,
      mPair.timeOf a ≤ C_tm * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) ∧
      mPair.spaceOf a ≤ C_sp * (size a) ^ D_sp := fun a => by
    have hs1 : 1 ≤ size a := by have := hSize2 a; omega
    have hEB1 : 1 ≤ expBudget c_t A_t0 d_t0 (size a) := by unfold expBudget; omega
    have hS_1 : 1 ≤ (size a) ^ D_sp := one_le_pow₀ hs1
    have hT_1 : 1 ≤ (size a) ^ D_tm := one_le_pow₀ hs1
    have hD0D : (size a) ^ D_sp0 ≤ (size a) ^ D_sp := Nat.pow_le_pow_right hs1 (le_max_left _ _)
    have hDDt : (size a) ^ D_sp ≤ (size a) ^ D_tm := Nat.pow_le_pow_right hs1 (le_max_left _ _)
    have hP0 : ∀ d, d ≤ D_sp0 → (size a) ^ d ≤ (size a) ^ D_sp0 := fun d hd => Nat.pow_le_pow_right hs1 hd
    have hIn0 : (eInst a).length ≤ inLenC * (size a) ^ D_sp0 :=
      le_trans (hInLen a) (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_left inLenD di) (le_max_left _ _)) (le_max_left _ _))))
    have hIt0 : mInit.timeOf a ≤ Ci * (size a) ^ D_sp0 :=
      le_trans (hInit a).1 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_right inLenD di) (le_max_left _ _)) (le_max_left _ _))))
    have hIs0 : mInit.spaceOf a ≤ Ci * (size a) ^ D_sp0 :=
      le_trans (hInit a).2 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_right inLenD di) (le_max_left _ _)) (le_max_left _ _))))
    have hQt0 : mQs.timeOf a ≤ Cq * (size a) ^ D_sp0 :=
      le_trans (hQs a).1 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_left dq dp) (le_max_right _ _)) (le_max_left _ _))))
    have hQs0 : mQs.spaceOf a ≤ Cq * (size a) ^ D_sp0 :=
      le_trans (hQs a).2 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_left dq dp) (le_max_right _ _)) (le_max_left _ _))))
    have hPt0 : mPRec.timeOf a ≤ Cp * (size a) ^ D_sp0 :=
      le_trans (hPRp a).1 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_right dq dp) (le_max_right _ _)) (le_max_left _ _))))
    have hPs0 : mPRec.spaceOf a ≤ Cp * (size a) ^ D_sp0 :=
      le_trans (hPRp a).2 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_trans (le_max_right dq dp) (le_max_right _ _)) (le_max_left _ _))))
    have hL0s : M_loop0.spaceOf (initSt a) ≤ Bs0 * (size a) ^ D_sp0 :=
      le_trans (hLoop0 a).2 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_max_left dbs0 dbs1) (le_max_right _ _))))
    have hL1s : M_loop1.spaceOf (initSt a) ≤ Bs1 * (size a) ^ D_sp0 :=
      le_trans (hLoop1 a).2 (Nat.mul_le_mul_left _ (hP0 _ (le_trans (le_max_right dbs0 dbs1) (le_max_right _ _))))
    have hL0t : M_loop0.timeOf (initSt a) ≤ Bt0 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
      le_trans (hLoop0 a).1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hs1 (le_trans (le_max_left dbt0 dbt1) (le_max_right D_sp _)))))
    have hL1t : M_loop1.timeOf (initSt a) ≤ Bt1 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
      le_trans (hLoop1 a).1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hs1 (le_trans (le_max_right dbt0 dbt1) (le_max_right D_sp _)))))
    have ⟨hZ0_t, hZ0_s, hZ0o⟩ := mc_crt_branch_bounds (C_sp0 := C_sp0) (C_sp := C_sp) (D_sp := D_sp) (D_tm := D_tm)
      mInit mQs mPRec M_loop0 hCrt
      (by dsimp only [C_sp0]; omega) ⟨le_max_left _ _, le_max_right _ _⟩ le_rfl (le_max_left _ _)
      a hs1 hIn0 hIt0 hIs0 hQt0 hQs0 hPt0 hPs0 hL0s hL0t
    have ⟨hZ1_t, hZ1_s, hZ1o⟩ := mc_crt_branch_bounds (C_sp0 := C_sp0) (C_sp := C_sp) (D_sp := D_sp) (D_tm := D_tm)
      mInit mQs mPRec M_loop1 hCrt
      (by dsimp only [C_sp0]; omega) ⟨le_max_left _ _, le_max_right _ _⟩ le_rfl (le_max_left _ _)
      a hs1 hIn0 hIt0 hIs0 hQt0 hQs0 hPt0 hPs0 hL1s hL1t
    have hCsp_eq : C_sp * (size a) ^ D_sp = 100 * (C_sp0 * (size a) ^ D_sp) +
        100 * (Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp) + 1000 * (size a) ^ D_sp := by
      dsimp only [C_sp]; ring
    have hIn_Sp : (eInst a).length ≤ C_sp0 * (size a) ^ D_sp :=
      le_trans hIn0 (le_trans (Nat.mul_le_mul_left _ hD0D) (Nat.mul_le_mul_right _ (by dsimp only [C_sp0]; omega)))
    have hCrt_Sp : Ccrt * (10 * C_sp0 + 10) ^ dcrt * (size a) ^ D_sp ≤ C_sp * (size a) ^ D_sp := by omega
    have hPair_s : mPair.spaceOf a ≤ C_sp * (size a) ^ D_sp := by
      have hp := tm2Spec_pair_spaceOf_le mZ0Raw mZ1Raw a
      dsimp only [mZ0Raw, mZ1Raw] at hp
      change mPairRaw.spaceOf a ≤ _; dsimp only [mPairRaw, mZ0Raw, mZ1Raw]; omega
    have hPair_t : mPair.timeOf a ≤ C_tm * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) := by
      change mPairRaw.timeOf a ≤ _; dsimp only [mPairRaw]; rw [tm2Spec_pair_timeOf]
      dsimp only [mZ0Raw, mZ1Raw]
      have hCsp_SpTm : C_sp * (size a) ^ D_sp ≤ C_sp * (size a) ^ D_tm := Nat.mul_le_mul_left _ hDDt
      have hInT : (eInst a).length ≤ C_sp * (size a) ^ D_tm :=
        le_trans hIn_Sp (le_trans (by omega : C_sp0 * (size a) ^ D_sp ≤ C_sp * (size a) ^ D_sp) hCsp_SpTm)
      have hZ0o' : (intBitEnc (ArithSubroutines.signedCRTRecon
          ((ArithSubroutines.firstKPrimes (PRecFam a + 1), res0Fn (initSt a)), PRecFam a))).length ≤
          C_sp * (size a) ^ D_tm := le_trans hZ0o (le_trans hCrt_Sp hCsp_SpTm)
      have hZ1o' : (intBitEnc (ArithSubroutines.signedCRTRecon
          ((ArithSubroutines.firstKPrimes (PRecFam a + 1), res1Fn (initSt a)), PRecFam a))).length ≤
          C_sp * (size a) ^ D_tm := le_trans hZ1o (le_trans hCrt_Sp hCsp_SpTm)
      have hCsp_eb : C_sp * (size a) ^ D_tm ≤ C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) :=
        Nat.le_mul_of_pos_right _ hEB1
      have h1_eb : 1 ≤ (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) := Nat.mul_pos hT_1 hEB1
      have hCtm_eq : C_tm * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a) =
          200 * (C_sp * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
          200 * (Bt0 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
          200 * (Bt1 * (size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) +
          2000 * ((size a) ^ D_tm * expBudget c_t A_t0 d_t0 (size a)) := by
        dsimp only [C_tm]; ring
      omega
    exact ⟨hPair_t, hPair_s⟩
  exact mc_wrap_strict_io hSize2 hc_pos hInLen
    ⟨by dsimp only [C_sp, C_sp0]; omega,
     le_trans (le_trans (le_trans (le_max_left inLenD di) (le_max_left _ _)) (le_max_left _ _))
       (le_trans (le_max_left _ _) (le_max_left _ _)),
     le_max_left _ _⟩
    mPair hPairBnd

/-- **Paper Lemma 6 (`lem:matrix-chain`) Constructive `FinTM2` Driver (`matrixChain_driver_tm2`)**:
given a `PolySize` base indicator circuit family `M_base`, a `PolySize` designated-wire & rounded
weight-list machine `M_weights` obeying the `5/8` half-upward rounding bound, a `PolySize` parameter
extractor `M_params`, and `hBTN : Model.BTNOracleTM2`, constructs a `Model.TM2IODiscipline`
`FinTM2` machine computing the exact signed integer contractions `(Z₀, Z₁) : ℤ × ℤ` satisfying
`‖((Z₀ : ℂ) + i Z₁) · 2^{-(K P₀)} - ∑_{x ∈ D} ∏_t w_t^{x_t}‖ ≤ 2^{-P₁}` in subexponential bit time
`A_t * s^d_t * 2^(c_t * s / √(log s))` and `poly(s)` working space. -/
theorem matrixChain_driver_tm2
    (hBTN : Model.BTNOracleTM2)
    {r C₁ C₂ C₃ : ℕ} (hr : 1 ≤ r) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (_hC₃ : 1 ≤ C₃)
    {α : Type} {eInst : α → List Bool} (size M_param P1_param : α → ℕ)
    (hSize : ∀ a, 1024 ≤ size a)
    (hM : ∀ a, 16 ≤ M_param a)
    (hRM : ∀ a, r * M_param a ≤ size a)
    (hP1 : ∀ a, 1 ≤ P1_param a ∧ P1_param a ≤ C₃ * r * M_param a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (M_params : TM2Spec eInst nat3Enc (fun a => (M_param a, (P1_param a, size a))))
    (hParamsPoly : PolySize size M_params)
    (baseCirc : α → CircuitDesc) (M_base : TM2Spec eInst circuitDescEnc baseCirc)
    (hBasePoly : PolySize size M_base)
    (hInd : ∀ a, (baseCirc a).IsIndicator)
    (hCov : ∀ a, (baseCirc a).AllWiresUsed)
    (hCard : ∀ a, (baseSupport (baseCirc a)).card ≤ 2 ^ (C₁ * r * M_param a))
    (C₀ : ℕ) (hEdge0 : ∀ a, (baseCirc a).edgeCount ≤ C₀ * size a)
    (hDeg0 : ∀ a, (baseCirc a).maxGateArity ≤ ⌈(size a : ℝ) ^ (9 / 10 : ℝ)⌉₊)
    (vC vD : ℕ) (hVert0 : ∀ a, (baseCirc a).nWires + (baseCirc a).gates.length ≤ vC * (size a) ^ vD)
    (wires : α → List ℕ) (uvs : α → List IntPair)
    (M_weights : TM2Spec eInst (pairBitEnc natListBitEnc intPairListEnc) (fun a => (wires a, uvs a)))
    (hWeightsPoly : PolySize size M_weights)
    (hWLen : ∀ a, (wires a).length = (uvs a).length)
    (hK : ∀ a, 1 ≤ (wires a).length ∧ (wires a).length ≤ 8 * r * M_param a)
    (hWires : ∀ a, ∀ w ∈ wires a, w < (baseCirc a).nWires)
    (wTrue : (a : α) → Fin (wires a).length → ℂ)
    (hWProd : ∀ a, ∏ t : Fin (wires a).length, max 1 ‖wTrue a t‖ ≤ (2 : ℝ) ^ (C₂ * r ^ 2 * M_param a))
    (hRound : ∀ a (t : Fin (wires a).length),
      |(((uvs a)[t.val]'(by rw [← hWLen a]; exact t.isLt)).1 : ℝ) -
        (2 : ℝ) ^ (mcP0 r C₁ C₂ (M_param a) (wires a).length (P1_param a)) * (wTrue a t).re| ≤ 5 / 8 ∧
      |(((uvs a)[t.val]'(by rw [← hWLen a]; exact t.isLt)).2 : ℝ) -
        (2 : ℝ) ^ (mcP0 r C₁ C₂ (M_param a) (wires a).length (P1_param a)) * (wTrue a t).im| ≤ 5 / 8) :
    let P0Fam : α → ℕ := fun a => mcP0 r C₁ C₂ (M_param a) (wires a).length (P1_param a)
    let Z0Fam : α → ℤ := fun a => matrixChainZ0 (baseCirc a) (P0Fam a) (wires a) (uvs a)
    let Z1Fam : α → ℤ := fun a => matrixChainZ1 (baseCirc a) (P0Fam a) (wires a) (uvs a)
    ∃ (M : TM2Spec eInst intPairEnc (fun a => (Z0Fam a, Z1Fam a)))
      (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      Model.TM2IODiscipline M.tm ∧
      (∀ a : α,
        ‖((Z0Fam a : ℂ) + Complex.I * (Z1Fam a : ℂ)) * (2 : ℂ) ^ (-((wires a).length * P0Fam a : ℤ)) -
          ∑ w ∈ baseSupport (baseCirc a), ∏ t : Fin (wires a).length,
            if extendWire (baseCirc a) w ((wires a)[t.val]'t.isLt) then wTrue a t else 1‖ ≤
          (2 : ℝ) ^ (-(P1_param a : ℤ))) ∧
      (∀ a : α,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
        M.spaceOf a ≤ A_s * (size a) ^ d_s) := by
  intro P0Fam Z0Fam Z1Fam
  have hSize2 : ∀ a, 2 ≤ size a := fun a => le_trans (by decide : 2 ≤ 1024) (hSize a)
  let PRecFam : α → ℕ := fun a => mcPRec r C₁ C₂ (M_param a) (wires a).length (P1_param a)
  let A₀ := C₃ + (C₁ + 2 * C₂ + 10) * r + 16
  let Aq := 2 * (9 * A₀ + 8) ^ 2
  have hPR_le : ∀ a, PRecFam a + 8 ≤ (9 * A₀ + 8) * (size a) ^ 2 := fun a => by
    have h1 := (mcPRec_le (C₁ := C₁) (C₂ := C₂) hr (hRM a) (hK a).2 (hP1 a).2 (hSize2 a)).2
    have hsq : 1 ≤ (size a) ^ 2 := one_le_pow₀ (by have := hSize2 a; omega)
    dsimp only [PRecFam, A₀] at h1 ⊢
    have hring : (9 * (C₃ + (C₁ + 2 * C₂ + 10) * r + 16) + 8) * (size a) ^ 2 =
        9 * (C₃ + (C₁ + 2 * C₂ + 10) * r + 16) * (size a) ^ 2 + 8 * (size a) ^ 2 := by ring
    omega
  have hq_le : ∀ x : MCQuery α PRecFam, x.val.2.1 ≤ Aq * (size x.val.1) ^ 4 := fun x => by
    calc x.val.2.1 ≤ 2 * (PRecFam x.val.1 + 8) ^ 2 := x.property.2
      _ ≤ 2 * ((9 * A₀ + 8) * (size x.val.1) ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hPR_le x.val.1) 2)
      _ = Aq * (size x.val.1) ^ 4 := by dsimp only [Aq]; ring
  -- Step 1: Build the attached `CircuitDesc` family on `MCQuery α PRecFam`.
  let validIn : MCQuery α PRecFam → CRTAttachValidIn := fun x =>
    { D := baseCirc x.val.1
      wires := wires x.val.1
      uvs := uvs x.val.1
      P₀ := P0Fam x.val.1
      b_blk := Nat.clog 2 (size x.val.1)
      P_lin := mcPLin r C₁ (M_param x.val.1) (wires x.val.1).length (size x.val.1) x.val.2.1
      q := x.val.2.1
      β := x.val.2.2
      hq := by have := x.property.1; omega
      hb := by have := Nat.clog_pos (by decide : 1 < 2) (by have := hSize2 x.val.1; omega : 1 < size x.val.1); omega
      hlen := hWLen x.val.1
      hWires := hWires x.val.1 }
  let circFam : MCQuery α PRecFam → CircuitDesc := fun x => (validIn x).attach
  let sizeQ : MCQuery α PRecFam → ℕ := fun x => size x.val.1
  have hSizeQ : ∀ x, 2 ≤ sizeQ x := fun x => hSize2 x.val.1
  have hQInLen : ∀ x : MCQuery α PRecFam,
      (mcQueryEnc eInst PRecFam x).length ≤ (2 * inLenC + 2 * Aq + 12) * (sizeQ x) ^ (max inLenD 4) := fun x => by
    have hs1 : 1 ≤ sizeQ x := by have := hSizeQ x; omega
    have h1 := le_trans (hInLen x.val.1) (Nat.mul_le_mul_left inLenC (Nat.pow_le_pow_right hs1 (le_max_left inLenD 4)))
    have h2 := le_trans (le_trans (natEnc_length_le_self x.val.2.1) (hq_le x))
      (Nat.mul_le_mul_left Aq (Nat.pow_le_pow_right hs1 (le_max_right inLenD 4)))
    have h0 : 1 ≤ (sizeQ x) ^ max inLenD 4 := one_le_pow₀ hs1
    simp only [mcQueryEnc, pairBitEnc_length, boolBitEnc, List.length_singleton]
    have hring : (2 * inLenC + 2 * Aq + 12) * (sizeQ x) ^ max inLenD 4 =
        2 * (inLenC * (sizeQ x) ^ max inLenD 4) + 2 * (Aq * (sizeQ x) ^ max inLenD 4) +
          12 * (sizeQ x) ^ max inLenD 4 := by ring
    omega
  let peQB := pairBitEnc natEnc boolBitEnc
  let mFstA : TM2Spec (mcQueryEnc eInst PRecFam) eInst (fun x => x.val.1) :=
    { tm := (TM2Spec.fst eInst peQB).tm, inputAlphabet := (TM2Spec.fst eInst peQB).inputAlphabet,
      outputAlphabet := (TM2Spec.fst eInst peQB).outputAlphabet,
      timeOf := fun x => (TM2Spec.fst eInst peQB).timeOf x.val,
      spaceOf := fun x => (TM2Spec.fst eInst peQB).spaceOf x.val,
      runs := fun x => (TM2Spec.fst eInst peQB).runs x.val }
  let mSndQB : TM2Spec (mcQueryEnc eInst PRecFam) peQB (fun x => x.val.2) :=
    { tm := (TM2Spec.snd eInst peQB).tm, inputAlphabet := (TM2Spec.snd eInst peQB).inputAlphabet,
      outputAlphabet := (TM2Spec.snd eInst peQB).outputAlphabet,
      timeOf := fun x => (TM2Spec.snd eInst peQB).timeOf x.val,
      spaceOf := fun x => (TM2Spec.snd eInst peQB).spaceOf x.val,
      runs := fun x => (TM2Spec.snd eInst peQB).runs x.val }
  let mQ : TM2Spec (mcQueryEnc eInst PRecFam) natEnc (fun x => x.val.2.1) :=
    TM2Spec.comp mSndQB (TM2Spec.fst natEnc boolBitEnc)
  let mBeta : TM2Spec (mcQueryEnc eInst PRecFam) boolBitEnc (fun x => x.val.2.2) :=
    TM2Spec.comp mSndQB (TM2Spec.snd natEnc boolBitEnc)
  let mBaseQ := TM2Spec.comp mFstA M_base
  let mWtsQ := TM2Spec.comp mFstA M_weights
  let mParQ := TM2Spec.comp mFstA M_params
  let mMQ := TM2Spec.comp mParQ (TM2Spec.fst natEnc nat2Enc)
  let mP1SQ := TM2Spec.comp mParQ (TM2Spec.snd natEnc nat2Enc)
  let mP1Q := TM2Spec.comp mP1SQ (TM2Spec.fst natEnc natEnc)
  let mSQ := TM2Spec.comp mP1SQ (TM2Spec.snd natEnc natEnc)
  let mKQ := TM2Spec.comp (TM2Spec.comp mWtsQ (TM2Spec.fst natListBitEnc intPairListEnc))
    (tmListLength natEnc 0)
  let mP0Q := TM2Spec.comp (TM2Spec.pair mMQ (TM2Spec.pair mKQ mP1Q)) (tmMcP0 r C₁ C₂)
  let mBblkQ := TM2Spec.comp mSQ tmClog2
  let mPlinQ := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mMQ mKQ) (TM2Spec.pair mSQ mQ))
    (tmMcPLin r C₁)
  let mValidInRaw := TM2Spec.pair (TM2Spec.pair mBaseQ mWtsQ)
    (TM2Spec.pair (TM2Spec.pair mP0Q mBblkQ) (TM2Spec.pair (TM2Spec.pair mPlinQ mQ) mBeta))
  let mValidIn : TM2Spec (mcQueryEnc eInst PRecFam) crtAttachValidInEnc validIn :=
    { tm := mValidInRaw.tm, inputAlphabet := mValidInRaw.inputAlphabet,
      outputAlphabet := mValidInRaw.outputAlphabet,
      timeOf := mValidInRaw.timeOf, spaceOf := mValidInRaw.spaceOf, runs := mValidInRaw.runs }
  let M_circ : TM2Spec (mcQueryEnc eInst PRecFam) circuitDescEnc circFam :=
    TM2Spec.comp mValidIn tmAttachCRTMatrixChain
  have hpFstA : PolySize sizeQ mFstA :=
    polySize_of_polyTM2 hSizeQ (by rcases PolyTM2.fst eInst peQB with ⟨C, d, h⟩; exact ⟨C, d, fun x => h x.val⟩) hQInLen
  have hpSndQB : PolySize sizeQ mSndQB :=
    polySize_of_polyTM2 hSizeQ (by rcases PolyTM2.snd eInst peQB with ⟨C, d, h⟩; exact ⟨C, d, fun x => h x.val⟩) hQInLen
  have hpQ : PolySize sizeQ mQ := polySize_comp_polyTM2 hSizeQ hQInLen hpSndQB (PolyTM2.fst _ _)
  have hpBeta : PolySize sizeQ mBeta := polySize_comp_polyTM2 hSizeQ hQInLen hpSndQB (PolyTM2.snd _ _)
  have hpBaseQ : PolySize sizeQ mBaseQ := mc_lift_polySize hSizeQ hQInLen hpFstA M_base hBasePoly
  have hpWtsQ : PolySize sizeQ mWtsQ := mc_lift_polySize hSizeQ hQInLen hpFstA M_weights hWeightsPoly
  have hpParQ : PolySize sizeQ mParQ := mc_lift_polySize hSizeQ hQInLen hpFstA M_params hParamsPoly
  have hpMQ : PolySize sizeQ mMQ := polySize_comp_polyTM2 hSizeQ hQInLen hpParQ (PolyTM2.fst _ _)
  have hpP1SQ : PolySize sizeQ mP1SQ := polySize_comp_polyTM2 hSizeQ hQInLen hpParQ (PolyTM2.snd _ _)
  have hpP1Q : PolySize sizeQ mP1Q := polySize_comp_polyTM2 hSizeQ hQInLen hpP1SQ (PolyTM2.fst _ _)
  have hpSQ : PolySize sizeQ mSQ := polySize_comp_polyTM2 hSizeQ hQInLen hpP1SQ (PolyTM2.snd _ _)
  have hpKQ : PolySize sizeQ mKQ :=
    polySize_comp_polyTM2 hSizeQ hQInLen
      (polySize_comp_polyTM2 hSizeQ hQInLen hpWtsQ (PolyTM2.fst _ _)) (polyTM2_listLength natEnc 0)
  have hpP0Q : PolySize sizeQ mP0Q :=
    polySize_comp_polyTM2 hSizeQ hQInLen
      (polySize_pair hSizeQ hQInLen hpMQ (polySize_pair hSizeQ hQInLen hpKQ hpP1Q)) (polyTM2_mcP0 r C₁ C₂)
  have hpBblkQ : PolySize sizeQ mBblkQ := polySize_comp_polyTM2 hSizeQ hQInLen hpSQ polyTM2_clog2
  have hpPlinQ : PolySize sizeQ mPlinQ :=
    polySize_comp_polyTM2 hSizeQ hQInLen
      (polySize_pair hSizeQ hQInLen (polySize_pair hSizeQ hQInLen hpMQ hpKQ)
        (polySize_pair hSizeQ hQInLen hpSQ hpQ)) (polyTM2_mcPLin r C₁)
  have hpValidIn : PolySize sizeQ mValidIn :=
    polySize_pair hSizeQ hQInLen (polySize_pair hSizeQ hQInLen hpBaseQ hpWtsQ)
      (polySize_pair hSizeQ hQInLen (polySize_pair hSizeQ hQInLen hpP0Q hpBblkQ)
        (polySize_pair hSizeQ hQInLen (polySize_pair hSizeQ hQInLen hpPlinQ hpQ) hpBeta))
  have hpCirc : PolySize sizeQ M_circ :=
    polySize_comp_polyTM2 hSizeQ hQInLen hpValidIn polyTM2_attachCRTMatrixChain
  rcases hpCirc with ⟨cCirc, dCirc, hCircBnd⟩
  -- Step 2: Invoke `contractCircuitFamilyTM2 hBTN` on `circFam`.
  let C_lin : ℕ := max (3 * C₀ + 80) (C₁ + 9 * (Nat.clog 2 Aq + 5) + 1)
  have hC_lin_pos : (0 : ℝ) < (C_lin : ℝ) := by
    have : 1 ≤ C_lin := le_trans (by omega : 1 ≤ 3 * C₀ + 80) (le_max_left _ _)
    exact_mod_cast this
  obtain ⟨M_ora, c_t, A_t0, d_t0, A_s0, d_s0, hc_pos, _, hOra⟩ :=
    contractCircuitFamilyTM2 hBTN sizeQ hSizeQ (2 * inLenC + 2 * Aq + 12) (max inLenD 4) hQInLen
      circFam M_circ cCirc dCirc cCirc dCirc (fun x => (hCircBnd x).1) (fun x => (hCircBnd x).2)
      (fun x => attachCRTMatrixChain_allWiresUsed _ _ _
        (chunkSteps_wires _ _ _ (stepsOfComplexIntMod_wires _ _ _ _ (hWires x.val.1))) _ _ (hCov x.val.1))
      (fun x => Or.inl (by change 0 < (baseCirc x.val.1).nWires + _; omega))
      (vC + 20) (max vD 1)
      (fun x => by
        have hs1 : 1 ≤ sizeQ x := by have := hSizeQ x; omega
        have hv1 := le_trans (hVert0 x.val.1) (Nat.mul_le_mul_left vC (Nat.pow_le_pow_right hs1 (le_max_left vD 1)))
        have hs_p : sizeQ x ≤ (sizeQ x) ^ max vD 1 := by
          simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_right vD 1)
        have hbl : (chunkSteps (validIn x).b_blk (validIn x).hb
            (stepsOfComplexIntMod x.val.2.1 (P0Fam x.val.1) (wires x.val.1) (uvs x.val.1))).length ≤ 8 * sizeQ x := by
          have h1 := chunkSteps_length_le (validIn x).b_blk (validIn x).hb
            (stepsOfComplexIntMod x.val.2.1 (P0Fam x.val.1) (wires x.val.1) (uvs x.val.1))
          rw [stepsOfComplexIntMod_length _ _ _ _ (hWLen x.val.1)] at h1
          have h2 : ((wires x.val.1).length + (validIn x).b_blk - 1) / (validIn x).b_blk ≤ (wires x.val.1).length :=
            ceil_div_le_self (hK x.val.1).1 (validIn x).hb
          have h3 : (wires x.val.1).length ≤ 8 * sizeQ x := by
            calc (wires x.val.1).length ≤ 8 * (r * M_param x.val.1) := by simpa only [mul_assoc] using (hK x.val.1).2
              _ ≤ 8 * sizeQ x := Nat.mul_le_mul_left 8 (hRM x.val.1)
          omega
        dsimp only [circFam, CRTAttachValidIn.attach, attachCRTMatrixChain, validIn]
        dsimp only [validIn] at hbl
        simp only [List.length_append, List.length_cons, List.length_map, List.length_attach,
          List.length_range, List.length_nil]
        have hs2 := hSizeQ x
        have h20 : 20 * sizeQ x ≤ 20 * (sizeQ x) ^ max vD 1 := Nat.mul_le_mul_left 20 hs_p
        have hring : (vC + 20) * (sizeQ x) ^ max vD 1 =
            vC * (sizeQ x) ^ max vD 1 + 20 * (sizeQ x) ^ max vD 1 := by ring
        omega)
      (fun x => by
        dsimp only [circFam, CRTAttachValidIn.attach, attachCRTMatrixChain, validIn, mcPLin]; omega)
      (C_lin : ℝ) hC_lin_pos
      (fun x => by
        have hnb := attachCRTMatrixChain_normalizeFanout_bounds (baseCirc x.val.1) x.val.2.1
          (stepsOfComplexIntMod x.val.2.1 (P0Fam x.val.1) (wires x.val.1) (uvs x.val.1))
          (validIn x).b_blk (validIn x).hb
          (stepsOfComplexIntMod_wires _ _ _ _ (hWires x.val.1)) x.val.2.2 (validIn x).P_lin
        have h1 := hnb.1
        rw [stepsOfComplexIntMod_length _ _ _ _ (hWLen x.val.1)] at h1
        have hdiv : ((wires x.val.1).length + (validIn x).b_blk - 1) / (validIn x).b_blk ≤ (wires x.val.1).length :=
          ceil_div_le_self (hK x.val.1).1 (validIn x).hb
        have hKs : (wires x.val.1).length ≤ 8 * sizeQ x := by
          calc (wires x.val.1).length ≤ 8 * (r * M_param x.val.1) := by simpa only [mul_assoc] using (hK x.val.1).2
            _ ≤ 8 * sizeQ x := Nat.mul_le_mul_left 8 (hRM x.val.1)
        have hE0 := hEdge0 x.val.1
        have hs2 := hSizeQ x
        have hnat : (circFam x).normalizeFanout.edgeCount ≤ C_lin * sizeQ x := by
          have hC : 3 * C₀ + 80 ≤ C_lin := le_max_left _ _
          have hmul : (3 * C₀ + 80) * sizeQ x ≤ C_lin * sizeQ x := Nat.mul_le_mul_right _ hC
          have hring : (3 * C₀ + 80) * sizeQ x = 3 * (C₀ * sizeQ x) + 80 * sizeQ x := by ring
          dsimp only [circFam, CRTAttachValidIn.attach, validIn]
          dsimp only [validIn] at h1 hdiv
          dsimp only [sizeQ] at hKs hs2 hmul hring ⊢
          omega
        exact_mod_cast hnat)
      (fun x => by
        have hnb := attachCRTMatrixChain_normalizeFanout_bounds (baseCirc x.val.1) x.val.2.1
          (stepsOfComplexIntMod x.val.2.1 (P0Fam x.val.1) (wires x.val.1) (uvs x.val.1))
          (validIn x).b_blk (validIn x).hb
          (stepsOfComplexIntMod_wires _ _ _ _ (hWires x.val.1)) x.val.2.2 (validIn x).P_lin
        have hdegB := clog2_add_two_le_ceil_rpow (hSize x.val.1)
        have hdeg3 : 3 ≤ ⌈(size x.val.1 : ℝ) ^ (9 / 10 : ℝ)⌉₊ := by
          have hcp := Nat.clog_pos (by decide : 1 < 2) (by have := hSize2 x.val.1; omega : 1 < size x.val.1)
          omega
        exact le_trans hnb.2 (max_le hdeg3 (max_le (hDeg0 x.val.1) hdegB)))
      (fun x => by
        have hpl := mcPLin_le (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) hr (hRM x.val.1) (hK x.val.1).2
          (hP1 x.val.1).2 (hSizeQ x) x.property.2
        have hnat : (circFam x).P ≤ C_lin * sizeQ x := by
          have hC : C₁ + 9 * (Nat.clog 2 Aq + 5) + 1 ≤ C_lin := le_max_right _ _
          exact le_trans hpl (Nat.mul_le_mul_right _ hC)
        exact_mod_cast hnat)
  -- Step 3: Build residue-collection loops for `β = false` (`Z₀`) and `β = true` (`Z₁`).
  obtain ⟨M_loop0, Bt0, dbt0, Bs0, dbs0, hLoop0⟩ :=
    build_residue_loop_tm2 size PRecFam hSize2 inLenC inLenD hInLen (9 * A₀ + 8) 2 hPR_le
      M_ora c_t A_t0 d_t0 A_s0 d_s0 hc_pos hOra false
  obtain ⟨M_loop1, Bt1, dbt1, Bs1, dbs1, hLoop1⟩ :=
    build_residue_loop_tm2 size PRecFam hSize2 inLenC inLenD hInLen (9 * A₀ + 8) 2 hPR_le
      M_ora c_t A_t0 d_t0 A_s0 d_s0 hc_pos hOra true
  -- Step 4: Exactness & complex error proof for every `a : α`.
  have hExactErr : ∀ a : α,
      ArithSubroutines.signedCRTRecon ((ArithSubroutines.firstKPrimes (PRecFam a + 1),
        (ArithSubroutines.firstKPrimes (PRecFam a + 1)).attach.map (fun ⟨q, hq⟩ =>
          (circFam ⟨(a, (q, false)), ⟨(ArithSubroutines.firstKPrimes_prime _ hq).two_le,
            by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (PRecFam a + 1) hq⟩⟩).evalWireSum.val % q)),
        PRecFam a) = Z0Fam a ∧
      ArithSubroutines.signedCRTRecon ((ArithSubroutines.firstKPrimes (PRecFam a + 1),
        (ArithSubroutines.firstKPrimes (PRecFam a + 1)).attach.map (fun ⟨q, hq⟩ =>
          (circFam ⟨(a, (q, true)), ⟨(ArithSubroutines.firstKPrimes_prime _ hq).two_le,
            by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (PRecFam a + 1) hq⟩⟩).evalWireSum.val % q)),
        PRecFam a) = Z1Fam a ∧
      ‖((Z0Fam a : ℂ) + Complex.I * (Z1Fam a : ℂ)) * (2 : ℂ) ^ (-((wires a).length * P0Fam a : ℤ)) -
        ∑ w ∈ baseSupport (baseCirc a), ∏ t : Fin (wires a).length,
          if extendWire (baseCirc a) w ((wires a)[t.val]'t.isLt) then wTrue a t else 1‖ ≤
        (2 : ℝ) ^ (-(P1_param a : ℤ)) := fun a => by
    apply matrixChain_error_and_crt_eq (baseCirc a) hr (hM a) hC₁ hC₂ (wires a) (uvs a)
      (hWLen a) (hK a).1 (hCard a) (wTrue a) (hWProd a) (hRound a)
    · intro i hi
      set qs := ArithSubroutines.firstKPrimes (PRecFam a + 1)
      have hqmem : qs[i] ∈ qs := List.getElem_mem hi
      let qx : MCQuery α PRecFam := ⟨(a, (qs[i], false)),
        ⟨(ArithSubroutines.firstKPrimes_prime _ hqmem).two_le,
         by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (PRecFam a + 1) hqmem⟩⟩
      have hpl : C₁ * r * M_param a +
          (chunkSteps (validIn qx).b_blk (validIn qx).hb
            (stepsOfComplexIntMod qx.val.2.1 (P0Fam a) (wires a) (uvs a))).length *
            (1 + Nat.clog 2 qx.val.2.1) + 2 ≤ (validIn qx).P_lin := by
        have hcl := chunkSteps_length_le (validIn qx).b_blk (validIn qx).hb
          (stepsOfComplexIntMod qx.val.2.1 (P0Fam a) (wires a) (uvs a))
        rw [stepsOfComplexIntMod_length _ _ _ _ (hWLen a)] at hcl
        have hmul := Nat.mul_le_mul_right (1 + Nat.clog 2 qx.val.2.1) hcl
        dsimp only [validIn, mcPLin, qx] at hmul ⊢
        omega
      have hm := matrixChainZ_mod_q_eq (validIn qx) (hInd a) (hCov a) (hCard a) hpl
      simp only [validIn, qx, Bool.false_eq_true, ↓reduceIte] at hm
      rw [List.getElem_map, List.getElem_attach]
      exact hm
    · intro i hi
      set qs := ArithSubroutines.firstKPrimes (PRecFam a + 1)
      have hqmem : qs[i] ∈ qs := List.getElem_mem hi
      let qx : MCQuery α PRecFam := ⟨(a, (qs[i], true)),
        ⟨(ArithSubroutines.firstKPrimes_prime _ hqmem).two_le,
         by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (PRecFam a + 1) hqmem⟩⟩
      have hpl : C₁ * r * M_param a +
          (chunkSteps (validIn qx).b_blk (validIn qx).hb
            (stepsOfComplexIntMod qx.val.2.1 (P0Fam a) (wires a) (uvs a))).length *
            (1 + Nat.clog 2 qx.val.2.1) + 2 ≤ (validIn qx).P_lin := by
        have hcl := chunkSteps_length_le (validIn qx).b_blk (validIn qx).hb
          (stepsOfComplexIntMod qx.val.2.1 (P0Fam a) (wires a) (uvs a))
        rw [stepsOfComplexIntMod_length _ _ _ _ (hWLen a)] at hcl
        have hmul := Nat.mul_le_mul_right (1 + Nat.clog 2 qx.val.2.1) hcl
        dsimp only [validIn, mcPLin, qx] at hmul ⊢
        omega
      have hm := matrixChainZ_mod_q_eq (validIn qx) (hInd a) (hCov a) (hCard a) hpl
      simp only [validIn, qx, ↓reduceIte] at hm
      rw [List.getElem_map, List.getElem_attach]
      exact hm
    · simp only [List.length_map, List.length_attach, ArithSubroutines.firstKPrimes_length, PRecFam]
    · simp only [List.length_map, List.length_attach, ArithSubroutines.firstKPrimes_length, PRecFam]
  -- Step 5: Assemble `mPRec_a`, `mQs_a`, `mInit`, and apply `mc_assemble_pair_tm2`.
  let mM_a := TM2Spec.comp M_params (TM2Spec.fst natEnc nat2Enc)
  let mP1_a := TM2Spec.comp (TM2Spec.comp M_params (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mK_a := TM2Spec.comp (TM2Spec.comp M_weights (TM2Spec.fst natListBitEnc intPairListEnc))
    (tmListLength natEnc 0)
  let mPRec_a : TM2Spec eInst natEnc PRecFam :=
    TM2Spec.comp (TM2Spec.pair mM_a (TM2Spec.pair mK_a mP1_a)) (tmMcPRec r C₁ C₂)
  let mNcrt_a := TM2Spec.comp mPRec_a (tmAddConst 1)
  let mQs_a : TM2Spec eInst natListBitEnc (fun a => ArithSubroutines.firstKPrimes (PRecFam a + 1)) :=
    TM2Spec.comp mNcrt_a ArithSubroutines.tmFirstKPrimes
  let initSt : α → ResLoopSt α PRecFam := fun a =>
    ⟨(a, (ArithSubroutines.firstKPrimes (PRecFam a + 1), [])), fun q hq =>
      ⟨(ArithSubroutines.firstKPrimes_prime (PRecFam a + 1) hq).two_le,
       by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (PRecFam a + 1) hq⟩⟩
  let mInitRaw := TM2Spec.pair (TM2Spec.id eInst) (TM2Spec.pair mQs_a (tmListNil eInst natEnc))
  let mInit : TM2Spec eInst (resLoopEnc eInst PRecFam) initSt :=
    { tm := mInitRaw.tm, inputAlphabet := mInitRaw.inputAlphabet,
      outputAlphabet := mInitRaw.outputAlphabet,
      timeOf := mInitRaw.timeOf, spaceOf := mInitRaw.spaceOf, runs := mInitRaw.runs }
  have hpPRec : PolySize size mPRec_a :=
    polySize_comp_polyTM2 hSize2 hInLen
      (polySize_pair hSize2 hInLen
        (polySize_comp_polyTM2 hSize2 hInLen hParamsPoly (PolyTM2.fst _ _))
        (polySize_pair hSize2 hInLen
          (polySize_comp_polyTM2 hSize2 hInLen
            (polySize_comp_polyTM2 hSize2 hInLen hWeightsPoly (PolyTM2.fst _ _))
            (polyTM2_listLength natEnc 0))
          (polySize_comp_polyTM2 hSize2 hInLen
            (polySize_comp_polyTM2 hSize2 hInLen hParamsPoly (PolyTM2.snd _ _))
            (PolyTM2.fst _ _))))
      (polyTM2_mcPRec r C₁ C₂)
  have hpNcrt : PolySize size mNcrt_a := polySize_comp_polyTM2 hSize2 hInLen hpPRec (polyTM2_addConst 1)
  have hpQs : PolySize size mQs_a :=
    mc_firstKPrimes_polySize hSize2 hInLen (by omega : 1 ≤ 9 * A₀ + 8) hPR_le hpNcrt
  have hpInit : PolySize size mInit :=
    polySize_pair hSize2 hInLen
      (polySize_of_polyTM2 hSize2 (PolyTM2.id eInst) hInLen)
      (polySize_pair hSize2 hInLen hpQs (polySize_of_polyTM2 hSize2 (polyTM2_listNil eInst natEnc) hInLen))
  obtain ⟨M_fin, A_t, d_t, A_s, d_s, hIO, hCost⟩ :=
    mc_assemble_pair_tm2 hSize2 hInLen mInit hpInit mQs_a hpQs mPRec_a hpPRec
      M_loop0 M_loop1 hc_pos hLoop0 hLoop1 (fun a => by
        dsimp only [initSt]
        simp only [List.reverse_nil, List.nil_append]
        exact ⟨(hExactErr a).1, (hExactErr a).2.1⟩)
  exact ⟨M_fin, c_t, A_t, d_t, A_s, d_s, hc_pos, hIO, fun a => (hExactErr a).2.2, hCost⟩

end PrimeDirichletTM2.TM2.BTNEngine
