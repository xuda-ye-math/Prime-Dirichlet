import PrimeDirichletTM2.Model.MainStatements
import PrimeDirichletTM2.QuadratureMath.Remark1AndCorollaries
import PrimeDirichletTM2.AffineCounting.CoupledEvalCoreTM2

/-!
# Corollary 4 (`π(N; q, k)`) `FinTM2` Reduction from Theorem 3 (`Cor4PiAPTM2`)

Implements:
1. Shared Theorem-3 `TM2Spec` lift (`tmPiAffineFromThm3`) and `PTM2` raw-bit/ruler helpers
   (`ptmRawToBoolList`, `ptmBoolListToRaw`, `ptmPrependFalses`) reused by Corollary 5.
2. **Corollary 4 (`cor:pi-ap`)**, `corollary4_of_theorem3`: from `Model.Theorem3_AffineCounting 1`,
   builds the strict-IO `FinTM2` machine computing `piAPOfInput` on `encodePiAPInput` in sharp
   bit time `2^(O(M / √(log M)))` and working space `poly(M)`, handling:
   - `N < k` → `0`,
   - `g = gcd(q, k) > 1` via `ptmEuclidGcd` + `ptmAksIsPrime` (`tmAksIsPrimeUncond`), and
   - `gcd(q, k) = 1` via `piAPToAffineSpec x` (`N' = ⌊(N - k)/q⌋ + 1`, `a_1 = q`, `b_1 = k - q`,
     `M' = M + 2`).
-/

open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Shared `PTM2` Bit-List Helpers and Theorem-3 `TM2Spec` Lift -/

/-- `PTM2` wrapper for `tmRawBitsToBoolListBit`. -/
noncomputable def ptmRawToBoolList :
    PTM2 (fun l : List Bool => l) boolListBitEnc _root_.id :=
  ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩

/-- `PTM2` wrapper for `tmBoolListBitToRaw`. -/
noncomputable def ptmBoolListToRaw :
    PTM2 boolListBitEnc (fun l : List Bool => l) _root_.id :=
  ⟨tmBoolListBitToRaw, polyTM2_boolListBitToRaw⟩

/-- `PTM2` prepending `k` copies of `false` to a `boolListBitEnc` bit list. -/
noncomputable def ptmPrependFalses :
    (k : ℕ) → PTM2 boolListBitEnc boolListBitEnc (fun l => List.replicate k false ++ l)
  | 0 => (PTM2.id boolListBitEnc).weaken (fun _ => rfl)
  | k + 1 =>
    (((PTM2.const boolListBitEnc boolBitEnc false).pair (ptmPrependFalses k)).comp
      (PTM2.listCons boolBitEnc)).weaken (fun l => by simp [List.replicate_succ])

/-- Space-preserving `TM2Spec` lift of the `piAffine` machine from `Model.Theorem3_AffineCounting r hr`. -/
noncomputable def tmPiAffineFromThm3 {r : ℕ}
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm) :
    TM2Spec (encodeAffineSpec (r := r)) natEnc (piAffine (r := r)) :=
  TM2Spec.of_perInstanceOutputs M₁.toTM2ComputableAux hIO
    (fun x => M₁.time (encodeAffineSpec x).length)
    (fun x => M₁.space (encodeAffineSpec x).length)
    (fun x => ⟨M₁.outputsFun x⟩)

lemma tmPiAffineFromThm3_bounds {r : ℕ} (hr : 1 ≤ r)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (_hCt : 0 < C_t) (_hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    ∃ A_s d_s' : ℕ, 1 ≤ d_s' ∧ ∀ x : AffineSpec r,
      ((tmPiAffineFromThm3 M₁ hIO).timeOf x : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmPiAffineFromThm3 M₁ hIO).spaceOf x ≤ A_s * x.M ^ d_s' := by
  let D := max d_s 1
  let As := ⌈C_s⌉₊ + 4 * r + 10
  refine ⟨As, D, le_max_right d_s 1, fun x => ⟨(hB x).1, ?_⟩⟩
  change M₁.space (encodeAffineSpec x).length + (encodeAffineSpec x).length + (natEnc (piAffine x)).length ≤ _
  set M := x.M
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hMd : M ^ d_s ≤ M ^ D := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hM1D : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right d_s 1)
  have hSp : M₁.space (encodeAffineSpec x).length ≤ ⌈C_s⌉₊ * M ^ D := by
    have h1 : (M₁.space (encodeAffineSpec x).length : ℝ) ≤ (⌈C_s⌉₊ : ℝ) * (M : ℝ) ^ d_s :=
      le_trans (hB x).2 (mul_le_mul_of_nonneg_right (Nat.le_ceil C_s) (by positivity))
    have h2 : M₁.space (encodeAffineSpec x).length ≤ ⌈C_s⌉₊ * M ^ d_s := by exact_mod_cast h1
    exact le_trans h2 (Nat.mul_le_mul_left _ hMd)
  have hIn : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
    have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
  have hOut : (natEnc (piAffine x)).length ≤ M + 1 := by
    have hle : piAffine x ≤ x.N := by
      unfold piAffine
      calc (Finset.filter _ (Finset.Icc 1 x.N)).card ≤ (Finset.Icc 1 x.N).card := Finset.card_filter_le _ _
        _ = x.N := by simp
    exact natEnc_length_le_of_le_two_pow (le_trans hle (affineSpec_N_le_two_pow hr x))
  have hIO_le : (encodeAffineSpec x).length + (natEnc (piAffine x)).length ≤ (4 * r + 10) * M ^ D :=
    le_trans (by nlinarith only [hIn, hOut, hM3]) (Nat.mul_le_mul_left _ hM1D)
  have hring : As * M ^ D = ⌈C_s⌉₊ * M ^ D + (4 * r + 10) * M ^ D := by dsimp only [As]; ring
  omega

attribute [irreducible] tmPiAffineFromThm3

/-! ## Section 2: Corollary 4 (`piAP`) Decoding, Branching, and Reduction -/

private abbrev RawTriple := List Bool × (List Bool × List Bool)
private abbrev rawTripleEnc : RawTriple → List Bool :=
  pairBitEnc (fun l : List Bool => l) (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l))
private abbrev PiAPUnpacked := List Bool × (ℕ × (ℕ × ℕ))
private abbrev piAPUnpackedEnc : PiAPUnpacked → List Bool :=
  pairBitEnc boolListBitEnc (pairBitEnc natEnc nat2Enc)

private def piAPRawFn (x : PiAPInput) : RawTriple :=
  ((encodePiAPInput x).map Prod.fst,
    ((encodePiAPInput x).map (fun t => t.2.1), (encodePiAPInput x).map (fun t => t.2.2)))

private def piAPUnpackFn (t : RawTriple) : PiAPUnpacked :=
  (t.1, (bitsToNatList t.1, (bitsToNatList t.2.1, bitsToNatList t.2.2)))

private lemma piAPInput_lt_two_pow (x : PiAPInput) :
    x.N < 2 ^ x.M ∧ x.q < 2 ^ x.M ∧ x.k < 2 ^ x.M := by
  have hmax : max x.N x.q < 2 ^ x.M :=
    lt_of_lt_of_le (lt_two_pow_bitLen _)
      (Nat.pow_le_pow_right (by decide) (le_max_right 3 _))
  have hN : x.N < 2 ^ x.M := lt_of_le_of_lt (le_max_left _ _) hmax
  have hq : x.q < 2 ^ x.M := lt_of_le_of_lt (le_max_right _ _) hmax
  exact ⟨hN, hq, lt_of_le_of_lt x.hkq hq⟩

private lemma piAPUnpack_of_input (x : PiAPInput) :
    piAPUnpackFn (piAPRawFn x) = (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))) := by
  have h1 : (encodePiAPInput x).map Prod.fst = fixedWidthBits x.M x.N := by
    simp [encodePiAPInput, fixedWidthBits]
  have h2 : (encodePiAPInput x).map (fun t => t.2.1) = fixedWidthBits x.M x.q := by
    simp [encodePiAPInput, fixedWidthBits]
  have h3 : (encodePiAPInput x).map (fun t => t.2.2) = fixedWidthBits x.M x.k := by
    simp [encodePiAPInput, fixedWidthBits]
  obtain ⟨hN, hq, hk⟩ := piAPInput_lt_two_pow x
  simp only [piAPUnpackFn, piAPRawFn, h1, h2, h3,
    bitsToNatList_fixedWidthBits hN, bitsToNatList_fixedWidthBits hq,
    bitsToNatList_fixedWidthBits hk]

private lemma piAPUnpackedEnc_len (x : PiAPInput) :
    (piAPUnpackedEnc (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))).length ≤ 20 * x.M + 20 := by
  obtain ⟨hN, hq, hk⟩ := piAPInput_lt_two_pow x
  have hN1 := natEnc_length_le_of_le_two_pow (le_of_lt hN)
  have hq1 := natEnc_length_le_of_le_two_pow (le_of_lt hq)
  have hk1 := natEnc_length_le_of_le_two_pow (le_of_lt hk)
  have hfw : (fixedWidthBits x.M x.N).length = x.M := by simp [fixedWidthBits]
  simp only [piAPUnpackedEnc, pairBitEnc_length, boolListBitEnc_length_eq, hfw]
  omega

private noncomputable def ptmPiAPUnpack : PTM2 rawTripleEnc piAPUnpackedEnc piAPUnpackFn :=
  let m1 := (PTM2.fst (fun l : List Bool => l) (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l))).comp ptmRawToBoolList
  let m23 := PTM2.snd (fun l : List Bool => l) (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l))
  let m2 := (m23.comp (PTM2.fst (fun l : List Bool => l) (fun l : List Bool => l))).comp ptmRawToBoolList
  let m3 := (m23.comp (PTM2.snd (fun l : List Bool => l) (fun l : List Bool => l))).comp ptmRawToBoolList
  m1.pair ((m1.comp ptmBitsToNatList).pair ((m2.comp ptmBitsToNatList).pair (m3.comp ptmBitsToNatList)))

private noncomputable def tmPiAPUnpackRaw := ptmPiAPUnpack.spec
private lemma polyTM2_piAPUnpackRaw : PolyTM2 tmPiAPUnpackRaw := ptmPiAPUnpack.poly
attribute [irreducible] tmPiAPUnpackRaw

private noncomputable def tmPiAPUnpack :
    TM2Spec encodePiAPInput piAPUnpackedEnc (fun x : PiAPInput => (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))) :=
  let mDec : TM2Spec encodePiAPInput rawTripleEnc piAPRawFn :=
    tmDecodeBoolTripleRaw.pullback encodePiAPInput (fun _ => rfl) (fun _ => rfl)
  (TM2Spec.comp mDec tmPiAPUnpackRaw).weaken piAPUnpack_of_input _ _ (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiAPUnpack_poly :
    ∃ C d : ℕ, ∀ x : PiAPInput,
      tmPiAPUnpack.timeOf x ≤ C * x.M ^ d ∧ tmPiAPUnpack.spaceOf x ≤ C * x.M ^ d := by
  rcases polyTM2_piAPUnpackRaw with ⟨Cu, du, hCu⟩
  set D := max du 1
  set K := 100 * (Cu + 1) * 40 ^ D + 1000
  refine ⟨K, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have hM_D : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right du 1)
  have hInL : (encodePiAPInput x).length = x.M := by simp [encodePiAPInput]
  have hRawL : (rawTripleEnc (piAPRawFn x)).length ≤ 10 * x.M + 10 := by
    simp only [rawTripleEnc, piAPRawFn, pairBitEnc_length, List.length_map, hInL]; omega
  have hOutL : (piAPUnpackedEnc (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))).length ≤ 20 * x.M + 20 :=
    piAPUnpackedEnc_len x
  have hDec := tmDecodeBoolTripleRaw_cost (encodePiAPInput x)
  rw [hInL] at hDec
  have hUp := hCu (piAPRawFn x)
  have hUp_b : tmPiAPUnpackRaw.timeOf (piAPRawFn x) ≤ (Cu + 1) * 40 ^ D * M ^ D ∧
      tmPiAPUnpackRaw.spaceOf (piAPRawFn x) ≤ (Cu + 1) * 40 ^ D * M ^ D := by
    have h1 : (rawTripleEnc (piAPRawFn x)).length + 1 ≤ 40 * M := by omega
    have h2 : ((rawTripleEnc (piAPRawFn x)).length + 1) ^ du ≤ 40 ^ D * M ^ D := by
      calc _ ≤ (40 * M) ^ du := Nat.pow_le_pow_left h1 du
        _ ≤ (40 * M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        _ = 40 ^ D * M ^ D := Nat.mul_pow 40 M D
    have h3 : Cu * (40 ^ D * M ^ D) ≤ (Cu + 1) * 40 ^ D * M ^ D := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans hUp.1 (le_trans (Nat.mul_le_mul_left _ h2) h3),
           le_trans hUp.2 (le_trans (Nat.mul_le_mul_left _ h2) h3)⟩
  set U := (Cu + 1) * 40 ^ D * M ^ D
  have hMU : 100 * M + 100 ≤ 1000 * M ^ D := by nlinarith only [hM_D, h1D, hM3]
  have hKU : 100 * U + 1000 * M ^ D = K * M ^ D := by dsimp only [K, U]; ring
  let mDec : TM2Spec encodePiAPInput rawTripleEnc piAPRawFn :=
    tmDecodeBoolTripleRaw.pullback encodePiAPInput (fun _ => rfl) (fun _ => rfl)
  have hEqT : tmPiAPUnpack.timeOf x = (TM2Spec.comp mDec tmPiAPUnpackRaw).timeOf x := rfl
  have hEqS : tmPiAPUnpack.spaceOf x = (TM2Spec.comp mDec tmPiAPUnpackRaw).spaceOf x := rfl
  have hDecT : mDec.timeOf x = tmDecodeBoolTripleRaw.timeOf (encodePiAPInput x) := rfl
  have hDecS : mDec.spaceOf x = tmDecodeBoolTripleRaw.spaceOf (encodePiAPInput x) := rfl
  rw [hEqT, hEqS, tm2Spec_comp_timeOf, hDecT, piAPUnpack_of_input]
  have hSp := tm2Spec_comp_spaceOf_le mDec tmPiAPUnpackRaw x
  rw [hDecS, piAPUnpack_of_input] at hSp
  have hKU' : 100 * ((Cu + 1) * 40 ^ D * x.M ^ D) + 1000 * x.M ^ D = K * x.M ^ D := hKU
  have hMU' : 100 * x.M + 100 ≤ 1000 * x.M ^ D := hMU
  have hUp' : tmPiAPUnpackRaw.timeOf (piAPRawFn x) ≤ (Cu + 1) * 40 ^ D * x.M ^ D ∧
      tmPiAPUnpackRaw.spaceOf (piAPRawFn x) ≤ (Cu + 1) * 40 ^ D * x.M ^ D := hUp_b
  omega

attribute [irreducible] tmPiAPUnpack

private def piAPCondFn (u : PiAPUnpacked) : Bool :=
  decide (u.2.2.2 ≤ u.2.1) && decide (Nat.gcd u.2.2.1 u.2.2.2 = 1)

private noncomputable def ptmPiAPCond : PTM2 piAPUnpackedEnc boolBitEnc piAPCondFn :=
  let mNqk := PTM2.snd boolListBitEnc (pairBitEnc natEnc nat2Enc)
  let mN := mNqk.comp (PTM2.fst natEnc nat2Enc)
  let mQk := mNqk.comp (PTM2.snd natEnc nat2Enc)
  let mK := mQk.comp (PTM2.snd natEnc natEnc)
  let mLe := (mK.pair mN).comp PTM2.natLe
  let mG1 := ((mQk.comp ptmEuclidGcd).pair (PTM2.const piAPUnpackedEnc natEnc 1)).comp PTM2.natEq
  (mLe.pair mG1).comp PTM2.boolAnd

private def piAPDirectFn (u : PiAPUnpacked) : ℕ :=
  if decide (u.2.1 < u.2.2.2) then 0
  else
    let g := Nat.gcd u.2.2.1 u.2.2.2
    if decide (1 < g) then
      if decide g.Prime && (decide (g ≤ u.2.1) && decide (g % u.2.2.1 = u.2.2.2 % u.2.2.1)) then 1 else 0
    else 0

private noncomputable def ptmPiAPDirect : PTM2 piAPUnpackedEnc natEnc piAPDirectFn :=
  let mNqk := PTM2.snd boolListBitEnc (pairBitEnc natEnc nat2Enc)
  let mN := mNqk.comp (PTM2.fst natEnc nat2Enc)
  let mQk := mNqk.comp (PTM2.snd natEnc nat2Enc)
  let mQ := mQk.comp (PTM2.fst natEnc natEnc)
  let mK := mQk.comp (PTM2.snd natEnc natEnc)
  let mG := mQk.comp ptmEuclidGcd
  let mLt := (mN.pair mK).comp PTM2.natLt
  let mGt1 := ((PTM2.const piAPUnpackedEnc natEnc 1).pair mG).comp PTM2.natLt
  let mPr := mG.comp ptmAksIsPrime
  let mGLe := (mG.pair mN).comp PTM2.natLe
  let mModEq := (((mG.pair mQ).comp PTM2.natMod).pair ((mK.pair mQ).comp PTM2.natMod)).comp PTM2.natEq
  let mHit := (mPr.pair ((mGLe.pair mModEq).comp PTM2.boolAnd)).comp PTM2.boolAnd
  let m0 := PTM2.const piAPUnpackedEnc natEnc 0
  let m1 := PTM2.const piAPUnpackedEnc natEnc 1
  (mLt.cond m0 (mGt1.cond (mHit.cond m1 m0) m0)).weaken (fun _ => rfl)

private def piAPToAffBitsFn (u : PiAPUnpacked) : List Bool :=
  let w := (List.replicate 3 false ++ u.1).length
  fixedWidthBits w ((u.2.1 - u.2.2.2) / u.2.2.1 + 1) ++
    (fixedWidthBits w u.2.2.1 ++ ([decide (u.2.2.2 < u.2.2.1)] ++ fixedWidthBits w (u.2.2.1 - u.2.2.2)))

private noncomputable def ptmPiAPToAffBits :
    PTM2 piAPUnpackedEnc (fun l : List Bool => l) piAPToAffBitsFn :=
  let mR := (PTM2.fst boolListBitEnc (pairBitEnc natEnc nat2Enc)).comp (ptmPrependFalses 3)
  let mNqk := PTM2.snd boolListBitEnc (pairBitEnc natEnc nat2Enc)
  let mN := mNqk.comp (PTM2.fst natEnc nat2Enc)
  let mQk := mNqk.comp (PTM2.snd natEnc nat2Enc)
  let mQ := mQk.comp (PTM2.fst natEnc natEnc)
  let mK := mQk.comp (PTM2.snd natEnc natEnc)
  let mN' := (((mN.pair mK).comp PTM2.natSub).pair mQ).comp PTM2.natDiv |>.comp (PTM2.addConst 1)
  let mBneg := (mK.pair mQ).comp PTM2.natLt
  let mBabs := (mQ.pair mK).comp PTM2.natSub
  let mBitsN' := (mR.pair mN').comp ptmFixedWidthBitsLen
  let mBitsQ := (mR.pair mQ).comp ptmFixedWidthBitsLen
  let mBitsB := (mR.pair mBabs).comp ptmFixedWidthBitsLen
  let mTail1 := (mBneg.pair mBitsB).comp (PTM2.listCons boolBitEnc)
  let mTail2 := (mBitsQ.pair mTail1).comp (PTM2.listAppend boolBitEnc false)
  let mAll := (mBitsN'.pair mTail2).comp (PTM2.listAppend boolBitEnc false)
  (mAll.comp ptmBoolListToRaw).weaken (fun _ => rfl)

private lemma piAPToAffBits_eq (x : PiAPInput) :
    piAPToAffBitsFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))) =
      encodeAffineSpec (piAPToAffineSpec x) := by
  have hw : (List.replicate 3 false ++ fixedWidthBits x.M x.N).length = (piAPToAffineSpec x).M + 1 := by
    simp [fixedWidthBits, piAPToAffineSpec]
  have hkq := x.hkq
  have hneg : decide ((piAPToAffineSpec x).b 0 < 0) = decide (x.k < x.q) := by
    dsimp [piAPToAffineSpec]
    by_cases h : x.k < x.q
    · have h1 : (x.k : ℤ) - (x.q : ℤ) < 0 := by omega
      simp [h, h1]
    · have h1 : ¬ ((x.k : ℤ) - (x.q : ℤ) < 0) := by omega
      simp [h, h1]
  have habs : ((piAPToAffineSpec x).b 0).natAbs = x.q - x.k := by
    dsimp [piAPToAffineSpec]
    have h1 : (x.k : ℤ) - (x.q : ℤ) = -((x.q - x.k : ℕ) : ℤ) := by omega
    rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
  have hfr : List.finRange 1 = [0] := rfl
  unfold piAPToAffBitsFn encodeAffineSpec
  dsimp only
  rw [hw, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil, hneg, habs]
  simp only [piAPToAffineSpec, List.append_assoc]

private noncomputable def tmPiAPCondRaw := ptmPiAPCond.spec
private lemma polyTM2_piAPCondRaw : PolyTM2 tmPiAPCondRaw := ptmPiAPCond.poly
attribute [irreducible] tmPiAPCondRaw

private noncomputable def tmPiAPDirectRaw := ptmPiAPDirect.spec
private lemma polyTM2_piAPDirectRaw : PolyTM2 tmPiAPDirectRaw := ptmPiAPDirect.poly
attribute [irreducible] tmPiAPDirectRaw

private noncomputable def tmPiAPToAffBitsRaw := ptmPiAPToAffBits.spec
private lemma polyTM2_piAPToAffBitsRaw : PolyTM2 tmPiAPToAffBitsRaw := ptmPiAPToAffBits.poly
attribute [irreducible] tmPiAPToAffBitsRaw

private def piAPKeyEnc (x : PiAPInput) : List Bool :=
  piAPUnpackedEnc (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))

private noncomputable def tmPiAPUnpackKey :
    TM2Spec encodePiAPInput piAPKeyEnc _root_.id :=
  tmPiAPUnpack.pullback _root_.id (fun _ => rfl) (fun _ => rfl)

private lemma tmPiAPUnpackKey_poly :
    ∃ C d : ℕ, ∀ x : PiAPInput,
      tmPiAPUnpackKey.timeOf x ≤ C * x.M ^ d ∧ tmPiAPUnpackKey.spaceOf x ≤ C * x.M ^ d :=
  tmPiAPUnpack_poly
attribute [irreducible] tmPiAPUnpackKey

private lemma pullback_poly_on_piAP {β : Type} {eb : β → List Bool} {g : PiAPUnpacked → β}
    (M2 : TM2Spec piAPUnpackedEnc eb g) (hP : PolyTM2 M2) :
    ∃ C d : ℕ, ∀ x : PiAPInput,
      M2.timeOf (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))) ≤ C * x.M ^ d ∧
      M2.spaceOf (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))) ≤ C * x.M ^ d := by
  rcases hP with ⟨C2, d2, hC2⟩
  set D := max d2 1
  refine ⟨(C2 + 1) * 40 ^ D, D, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hL : (piAPUnpackedEnc (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))).length + 1 ≤ 40 * x.M := by
    have h := piAPUnpackedEnc_len x; omega
  have hp : ((piAPUnpackedEnc (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))).length + 1) ^ d2 ≤ 40 ^ D * x.M ^ D := by
    calc _ ≤ (40 * x.M) ^ d2 := Nat.pow_le_pow_left hL d2
      _ ≤ (40 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 40 ^ D * x.M ^ D := Nat.mul_pow 40 x.M D
  have hc : C2 * (40 ^ D * x.M ^ D) ≤ (C2 + 1) * 40 ^ D * x.M ^ D := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨le_trans (hC2 _).1 (le_trans (Nat.mul_le_mul_left _ hp) hc),
         le_trans (hC2 _).2 (le_trans (Nat.mul_le_mul_left _ hp) hc)⟩

private noncomputable def tmPiAPCond :
    TM2Spec piAPKeyEnc boolBitEnc (fun x : PiAPInput => decide (x.k ≤ x.N) && decide (Nat.gcd x.q x.k = 1)) :=
  tmPiAPCondRaw.pullback (fun x => (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))) (fun _ => rfl) (fun _ => rfl)

private lemma tmPiAPCond_poly :
    ∃ C d : ℕ, ∀ x : PiAPInput, tmPiAPCond.timeOf x ≤ C * x.M ^ d ∧ tmPiAPCond.spaceOf x ≤ C * x.M ^ d :=
  pullback_poly_on_piAP tmPiAPCondRaw polyTM2_piAPCondRaw
attribute [irreducible] tmPiAPCond

private noncomputable def tmPiAPDirect :
    TM2Spec piAPKeyEnc natEnc (fun x : PiAPInput => piAPDirectFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))) :=
  tmPiAPDirectRaw.pullback (fun x => (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))) (fun _ => rfl) (fun _ => rfl)

private lemma tmPiAPDirect_poly :
    ∃ C d : ℕ, ∀ x : PiAPInput, tmPiAPDirect.timeOf x ≤ C * x.M ^ d ∧ tmPiAPDirect.spaceOf x ≤ C * x.M ^ d :=
  pullback_poly_on_piAP tmPiAPDirectRaw polyTM2_piAPDirectRaw
attribute [irreducible] tmPiAPDirect

private noncomputable def tmPiAPToAffSpec :
    TM2Spec piAPKeyEnc (encodeAffineSpec (r := 1)) piAPToAffineSpec :=
  tmPiAPToAffBitsRaw.pullback (fun x => (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))))
    (fun _ => rfl) (fun x => (piAPToAffBits_eq x).symm)

private lemma tmPiAPToAffSpec_poly :
    ∃ C d : ℕ, ∀ x : PiAPInput,
      tmPiAPToAffSpec.timeOf x ≤ C * x.M ^ d ∧ tmPiAPToAffSpec.spaceOf x ≤ C * x.M ^ d :=
  pullback_poly_on_piAP tmPiAPToAffBitsRaw polyTM2_piAPToAffBitsRaw
attribute [irreducible] tmPiAPToAffSpec

private lemma piAP_branch_correct (x : PiAPInput) :
    (if (decide (x.k ≤ x.N) && decide (Nat.gcd x.q x.k = 1)) = true then
        piAffine (piAPToAffineSpec x)
      else piAPDirectFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k)))) = piAPOfInput x := by
  unfold piAPOfInput piAPDirectFn
  dsimp only
  by_cases hlt : x.N < x.k
  · have hcond : ¬ (x.k ≤ x.N) := by omega
    simp only [hcond, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlt, decide_true]
    exact (piAP_eq_zero_of_lt x.hq x.hk1 x.hkq hlt).symm
  · have hle : x.k ≤ x.N := by omega
    have hg_pos : 1 ≤ Nat.gcd x.q x.k := Nat.gcd_pos_of_pos_left x.k x.hq
    by_cases hg1 : Nat.gcd x.q x.k = 1
    · simp only [hle, hg1, decide_true, Bool.and_self, ↓reduceIte]
      exact (piAP_eq_piAffine x hle).symm
    · have hgt : 1 < Nat.gcd x.q x.k := by omega
      simp only [hle, hg1, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hlt, hgt]
      rw [piAP_of_gcd_gt_one hgt]
      by_cases hp : (Nat.gcd x.q x.k).Prime ∧ Nat.gcd x.q x.k ≤ x.N ∧ Nat.gcd x.q x.k ≡ x.k [MOD x.q]
      · rcases hp with ⟨h1, h2, h3⟩
        have h3' : Nat.gcd x.q x.k % x.q = x.k % x.q := h3
        simp [h1, h2, h3, h3']
      · have hnot : ¬ ((Nat.gcd x.q x.k).Prime ∧ Nat.gcd x.q x.k ≤ x.N ∧ Nat.gcd x.q x.k % x.q = x.k % x.q) := by
          intro ⟨h1, h2, h3⟩; exact hp ⟨h1, h2, h3⟩
        simp only [hp, ↓reduceIte]
        by_cases h1 : (Nat.gcd x.q x.k).Prime
        · by_cases h2 : Nat.gcd x.q x.k ≤ x.N
          · have h3 : ¬ (Nat.gcd x.q x.k % x.q = x.k % x.q) := fun h => hnot ⟨h1, h2, h⟩
            simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]

private noncomputable def tmPiAPBodyOfThm3
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := 1)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm) :
    TM2Spec piAPKeyEnc natEnc piAPOfInput :=
  let mAff := TM2Spec.comp tmPiAPToAffSpec (tmPiAffineFromThm3 M₁ hIO)
  let mAll := TM2Spec.cond tmPiAPCond mAff tmPiAPDirect
  mAll.weaken piAP_branch_correct mAll.timeOf mAll.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiAPBodyOfThm3_bounds
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := 1)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec 1,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    ∃ A_t d_t A_s d_s' : ℕ, ∀ x : PiAPInput,
      ((tmPiAPBodyOfThm3 M₁ hIO).timeOf x : ℝ) ≤ (A_t : ℝ) * (x.M : ℝ) ^ d_t *
        (2 : ℝ) ^ ((3 * C_t) * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmPiAPBodyOfThm3 M₁ hIO).spaceOf x ≤ A_s * x.M ^ d_s' := by
  obtain ⟨As1, ds1, hds1, hAffB⟩ := tmPiAffineFromThm3_bounds le_rfl M₁ hIO hCt hCs hB
  obtain ⟨Cc, dc, hCc⟩ := tmPiAPCond_poly
  obtain ⟨Cd, dd, hCd⟩ := tmPiAPDirect_poly
  obtain ⟨Ca, da, hCa⟩ := tmPiAPToAffSpec_poly
  set D := max (max (max dc dd) (max da ds1)) 1
  set KaffS := As1 * 2 ^ D
  set Ktot := 100 * (Cc + Cd + Ca + KaffS + 200)
  refine ⟨Ktot, D, Ktot, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMD : M ≤ M ^ D := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max (max dc dd) (max da ds1)) 1)
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have hKeyL : (piAPKeyEnc x).length ≤ 20 * M + 20 := piAPUnpackedEnc_len x
  have hAffL : (encodeAffineSpec (piAPToAffineSpec x)).length ≤ 10 * M := by
    rw [encodeAffineSpec_length]; simp [piAPToAffineSpec]; omega
  have hOutAffL : (natEnc (piAffine (piAPToAffineSpec x))).length ≤ M + 3 := by
    have hle : piAffine (piAPToAffineSpec x) ≤ (piAPToAffineSpec x).N := by
      unfold piAffine
      calc (Finset.filter _ (Finset.Icc 1 _)).card ≤ (Finset.Icc 1 _).card := Finset.card_filter_le _ _
        _ = _ := by simp
    exact natEnc_length_le_of_le_two_pow (le_trans hle (affineSpec_N_le_two_pow le_rfl _))
  have hOutDirL : (natEnc (piAPDirectFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))))).length ≤ 1 := by
    have h0 : (natEnc 0).length = 0 := rfl
    have h1 : (natEnc 1).length = 1 := rfl
    unfold piAPDirectFn; dsimp only; split_ifs <;> simp only [h0, h1] <;> omega
  have hCc' : tmPiAPCond.timeOf x ≤ Cc * M ^ D ∧ tmPiAPCond.spaceOf x ≤ Cc * M ^ D :=
    ⟨le_trans (hCc x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
     le_trans (hCc x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))⟩
  have hCd' : tmPiAPDirect.timeOf x ≤ Cd * M ^ D ∧ tmPiAPDirect.spaceOf x ≤ Cd * M ^ D :=
    ⟨le_trans (hCd x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
     le_trans (hCd x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))⟩
  have hCa' : tmPiAPToAffSpec.timeOf x ≤ Ca * M ^ D ∧ tmPiAPToAffSpec.spaceOf x ≤ Ca * M ^ D :=
    ⟨le_trans (hCa x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))),
     le_trans (hCa x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))))⟩
  have hAff1 := hAffB (piAPToAffineSpec x)
  have hAffT : ((tmPiAffineFromThm3 M₁ hIO).timeOf (piAPToAffineSpec x) : ℝ) ≤
      (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hs := subexp_shift_le hCt 2 hM2
    have heq : (((2 + 1 : ℕ) : ℝ) * C_t) = 3 * C_t := by norm_num
    rw [heq] at hs
    exact le_trans hAff1.1 hs
  have hAffS : (tmPiAffineFromThm3 M₁ hIO).spaceOf (piAPToAffineSpec x) ≤ KaffS * M ^ D := by
    have hM2_le : (piAPToAffineSpec x).M ≤ 2 * M := by dsimp [piAPToAffineSpec]; omega
    have hp : (piAPToAffineSpec x).M ^ ds1 ≤ 2 ^ D * M ^ D := by
      calc _ ≤ (2 * M) ^ ds1 := Nat.pow_le_pow_left hM2_le ds1
        _ ≤ (2 * M) ^ D := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        _ = 2 ^ D * M ^ D := Nat.mul_pow 2 M D
    calc _ ≤ As1 * (2 ^ D * M ^ D) := le_trans hAff1.2 (Nat.mul_le_mul_left _ hp)
      _ = KaffS * M ^ D := by dsimp only [KaffS]; ring
  let mAff := TM2Spec.comp tmPiAPToAffSpec (tmPiAffineFromThm3 M₁ hIO)
  have hEqT : (tmPiAPBodyOfThm3 M₁ hIO).timeOf x = (TM2Spec.cond tmPiAPCond mAff tmPiAPDirect).timeOf x := rfl
  have hEqS : (tmPiAPBodyOfThm3 M₁ hIO).spaceOf x = (TM2Spec.cond tmPiAPCond mAff tmPiAPDirect).spaceOf x := rfl
  rw [hEqT, hEqS]
  have h3Ct : 0 < 3 * C_t := by linarith
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp h3Ct hM2
  have h1Dr : (1 : ℝ) ≤ (M : ℝ) ^ D := by exact_mod_cast h1D
  constructor
  · rw [tm2Spec_cond_timeOf]
    have hmAffT : (mAff.timeOf x : ℝ) ≤ 2 * ((Ca : ℝ) * (M : ℝ) ^ D *
        (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) +
        200 * ((M : ℝ) ^ D * (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) := by
      change ((TM2Spec.comp tmPiAPToAffSpec (tmPiAffineFromThm3 M₁ hIO)).timeOf x : ℝ) ≤ _
      rw [tm2Spec_comp_timeOf]
      have h1 : (tmPiAPToAffSpec.timeOf x : ℝ) ≤ (Ca : ℝ) * (M : ℝ) ^ D := by exact_mod_cast hCa'.1
      have hlin : (4 * (piAPKeyEnc x).length + 4 * (encodeAffineSpec (piAPToAffineSpec x)).length +
          4 * (natEnc (piAffine (piAPToAffineSpec x))).length + 18 : ℝ) ≤ 180 * (M : ℝ) ^ D := by
        have hn : 4 * (piAPKeyEnc x).length + 4 * (encodeAffineSpec (piAPToAffineSpec x)).length +
            4 * (natEnc (piAffine (piAPToAffineSpec x))).length + 18 ≤ 180 * M ^ D := by
          have : 4 * (20 * M + 20) + 4 * (10 * M) + 4 * (M + 3) + 18 ≤ 180 * M := by omega
          exact le_trans (by omega) (Nat.mul_le_mul_left 180 hMD)
        exact_mod_cast hn
      set E := (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
      have hE_le : 2 * ((tmPiAffineFromThm3 M₁ hIO).timeOf (piAPToAffineSpec x) : ℝ) ≤ 2 * ((M : ℝ) ^ D * E) := by
        have h1' : E ≤ (M : ℝ) ^ D * E := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ E) h1Dr
        linarith only [hAffT, h1']
      have hLift1 : (Ca : ℝ) * (M : ℝ) ^ D ≤ (Ca : ℝ) * (M : ℝ) ^ D * E :=
        le_mul_of_one_le_right (by positivity) hE1
      have hLift2 : (M : ℝ) ^ D ≤ (M : ℝ) ^ D * E :=
        le_mul_of_one_le_right (by positivity) hE1
      have hPosM : (0 : ℝ) ≤ (M : ℝ) ^ D * E := by positivity
      push_cast; linarith only [h1, hlin, hE_le, hLift1, hLift2, hPosM]
    set E := (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hLift : ∀ (c v : ℕ), v ≤ c * M ^ D → (v : ℝ) ≤ (c : ℝ) * (M : ℝ) ^ D * E := fun c v hv =>
      le_trans (by exact_mod_cast hv) (le_mul_of_one_le_right (by positivity) hE1)
    have hCcR := hLift Cc _ hCc'.1
    have hCdR := hLift Cd _ hCd'.1
    have hKeyR : ((piAPKeyEnc x).length : ℝ) ≤ 30 * ((M : ℝ) ^ D * E) := by
      have h := hLift 30 _ (le_trans (by omega : (piAPKeyEnc x).length ≤ 30 * M) (Nat.mul_le_mul_left 30 hMD))
      push_cast at h; linarith only [h]
    have h1R : (1 : ℝ) ≤ (M : ℝ) ^ D * E := le_trans h1Dr (le_mul_of_one_le_right (by positivity) hE1)
    have hKeq : (Ktot : ℝ) * (M : ℝ) ^ D * E =
        100 * ((Cc : ℝ) * (M : ℝ) ^ D * E) + 100 * ((Cd : ℝ) * (M : ℝ) ^ D * E) +
        100 * ((Ca : ℝ) * (M : ℝ) ^ D * E) + 100 * ((KaffS : ℝ) * (M : ℝ) ^ D * E) +
        20000 * ((M : ℝ) ^ D * E) := by dsimp only [Ktot]; push_cast; ring
    have hP1 : (0 : ℝ) ≤ (Cc : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hP2 : (0 : ℝ) ≤ (Cd : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hP3 : (0 : ℝ) ≤ (Ca : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hP4 : (0 : ℝ) ≤ (KaffS : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ D * E := by positivity
    by_cases hb : (decide (x.k ≤ x.N) && decide (Nat.gcd x.q x.k = 1)) = true
    · simp only [hb, ↓reduceIte]
      have hOutR' : ((natEnc (piAffine (piAPToAffineSpec x))).length : ℝ) ≤ 2 * ((M : ℝ) ^ D * E) := by
        have h := hLift 2 _ (le_trans (by omega : (natEnc (piAffine (piAPToAffineSpec x))).length ≤ 2 * M) (Nat.mul_le_mul_left 2 hMD))
        push_cast at h; linarith only [h]
      push_cast; linarith only [hCcR, hmAffT, hKeyR, hOutR', h1R, hKeq, hP1, hP2, hP3, hP4, hPM]
    · simp only [hb]
      have hOutR' : ((natEnc (piAPDirectFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))))).length : ℝ) ≤ 2 * ((M : ℝ) ^ D * E) := by
        have h := hLift 2 (natEnc (piAPDirectFn (fixedWidthBits x.M x.N, (x.N, (x.q, x.k))))).length
          (le_trans (by omega) (Nat.mul_le_mul_left 2 hMD))
        push_cast at h; linarith only [h]
      push_cast; linarith only [hCcR, hCdR, hKeyR, hOutR', h1R, hKeq, hP1, hP2, hP3, hP4, hPM]
  · have hSpCond := tm2Spec_cond_spaceOf_le tmPiAPCond mAff tmPiAPDirect x
    have hSpAff : mAff.spaceOf x ≤ Ca * M ^ D + KaffS * M ^ D + 100 * M ^ D := by
      have h1 : mAff.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le tmPiAPToAffSpec (tmPiAffineFromThm3 M₁ hIO) x
      have hlin : 2 * (piAPKeyEnc x).length + (encodeAffineSpec (piAPToAffineSpec x)).length +
          2 * (natEnc (piAffine (piAPToAffineSpec x))).length + 1 ≤ 100 * M ^ D :=
        le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
      omega
    have hKeq : Ktot * M ^ D = 100 * (Cc * M ^ D) + 100 * (Cd * M ^ D) + 100 * (Ca * M ^ D) +
        100 * (KaffS * M ^ D) + 20000 * M ^ D := by dsimp only [Ktot]; ring
    have hKey30 : (piAPKeyEnc x).length ≤ 30 * M ^ D := le_trans (by omega) (Nat.mul_le_mul_left 30 hMD)
    have hOutA : (natEnc (piAffine (piAPToAffineSpec x))).length ≤ 2 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 2 hMD)
    by_cases hb : (decide (x.k ≤ x.N) && decide (Nat.gcd x.q x.k = 1)) = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hSpCond <;> omega

attribute [irreducible] tmPiAPBodyOfThm3

/-- Deterministic `FinTM2` (`TM2Spec`) computing `piAPOfInput` from `Theorem3_AffineCounting 1`. -/
noncomputable def tmPiAPOfThm3
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := 1)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm) :
    TM2Spec encodePiAPInput natEnc piAPOfInput :=
  TM2Spec.comp tmPiAPUnpackKey (tmPiAPBodyOfThm3 M₁ hIO)

private lemma tmPiAPOfThm3_bounds
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := 1)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec 1,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    ∃ A_t d_t A_s d_s' : ℕ, ∀ x : PiAPInput,
      ((tmPiAPOfThm3 M₁ hIO).timeOf x : ℝ) ≤ (A_t : ℝ) * (x.M : ℝ) ^ d_t *
        (2 : ℝ) ^ ((3 * C_t) * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmPiAPOfThm3 M₁ hIO).spaceOf x ≤ A_s * x.M ^ d_s' := by
  obtain ⟨Cu, du, hCu⟩ := tmPiAPUnpackKey_poly
  obtain ⟨Abt, dbt, Abs, dbs, hBody⟩ := tmPiAPBodyOfThm3_bounds M₁ hIO hCt hCs hB
  set Dt := max (max du dbt) 1
  set Ds := max (max du dbs) 1
  refine ⟨10 * (Cu + Abt + 100), Dt, 10 * (Cu + Abs + 100), Ds, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hInL : (encodePiAPInput x).length = M := by simp [encodePiAPInput, M]
  have hKeyL : (piAPKeyEnc x).length ≤ 20 * M + 20 := piAPUnpackedEnc_len x
  have hOutL : (natEnc (piAPOfInput x)).length ≤ M + 1 := by
    have hle : piAPOfInput x ≤ x.N := by
      unfold piAPOfInput piAP
      calc (Finset.filter _ (Finset.Icc 1 x.N)).card ≤ (Finset.Icc 1 x.N).card := Finset.card_filter_le _ _
        _ = x.N := by simp
    exact natEnc_length_le_of_le_two_pow (le_trans hle (le_of_lt (piAPInput_lt_two_pow x).1))
  have hEqT : (tmPiAPOfThm3 M₁ hIO).timeOf x = (TM2Spec.comp tmPiAPUnpackKey (tmPiAPBodyOfThm3 M₁ hIO)).timeOf x := rfl
  have hEqS : (tmPiAPOfThm3 M₁ hIO).spaceOf x = (TM2Spec.comp tmPiAPUnpackKey (tmPiAPBodyOfThm3 M₁ hIO)).spaceOf x := rfl
  rw [hEqT, hEqS]
  constructor
  · rw [tm2Spec_comp_timeOf, hInL]
    set E := (2 : ℝ) ^ ((3 * C_t) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp (by linarith) hM2
    have hMD : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max du dbt) 1)
    have h1D : 1 ≤ M ^ Dt := one_le_pow₀ hM1
    have hU : (tmPiAPUnpackKey.timeOf x : ℝ) ≤ (Cu : ℝ) * (M : ℝ) ^ Dt * E := by
      have h1 : tmPiAPUnpackKey.timeOf x ≤ Cu * M ^ Dt :=
        le_trans (hCu x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
      exact le_trans (by exact_mod_cast h1) (le_mul_of_one_le_right (by positivity) hE1)
    have hB' : ((tmPiAPBodyOfThm3 M₁ hIO).timeOf x : ℝ) ≤ (Abt : ℝ) * (M : ℝ) ^ Dt * E :=
      le_trans (hBody x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hM1) (le_trans (le_max_right _ _) (le_max_left _ _))) (by positivity))
        (by positivity))
    have hLin : (4 * M + 4 * (piAPKeyEnc x).length + 4 * (natEnc (piAPOfInput x)).length + 18 : ℝ) ≤ 200 * (M : ℝ) ^ Dt * E := by
      have hn : 4 * M + 4 * (piAPKeyEnc x).length + 4 * (natEnc (piAPOfInput x)).length + 18 ≤ 200 * M ^ Dt :=
        le_trans (by omega) (Nat.mul_le_mul_left 200 hMD)
      exact le_trans (by exact_mod_cast hn) (le_mul_of_one_le_right (by positivity) hE1)
    have hKeq : ((10 * (Cu + Abt + 100) : ℕ) : ℝ) * (M : ℝ) ^ Dt * E =
        10 * ((Cu : ℝ) * (M : ℝ) ^ Dt * E) + 10 * ((Abt : ℝ) * (M : ℝ) ^ Dt * E) + 1000 * ((M : ℝ) ^ Dt * E) := by
      push_cast; ring
    have hP1 : (0 : ℝ) ≤ (Cu : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hP2 : (0 : ℝ) ≤ (Abt : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := by positivity
    simp only [id_eq]
    rw [hKeq]; push_cast; linarith only [hU, hB', hLin, hP1, hP2, hPM]
  · have hSp := tm2Spec_comp_spaceOf_le tmPiAPUnpackKey (tmPiAPBodyOfThm3 M₁ hIO) x
    rw [hInL] at hSp
    simp only [id_eq] at hSp
    have hMD : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max du dbs) 1)
    have hU : tmPiAPUnpackKey.spaceOf x ≤ Cu * M ^ Ds :=
      le_trans (hCu x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hB' : (tmPiAPBodyOfThm3 M₁ hIO).spaceOf x ≤ Abs * M ^ Ds :=
      le_trans (hBody x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hLin : 2 * M + (piAPKeyEnc x).length + 2 * (natEnc (piAPOfInput x)).length + 1 ≤ 100 * M ^ Ds :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    have hKeq : 10 * (Cu + Abs + 100) * M ^ Ds = 10 * (Cu * M ^ Ds) + 10 * (Abs * M ^ Ds) + 1000 * M ^ Ds := by ring
    omega

attribute [irreducible] tmPiAPOfThm3

/-- **Corollary 4 (`cor:pi-ap`) reduction**: `Model.Theorem3_AffineCounting 1` directly implies
`Model.Corollary4_PiAP`. -/
theorem corollary4_of_theorem3 (hThm3 : Model.Theorem3_AffineCounting 1 le_rfl) :
    Model.Corollary4_PiAP := by
  intro hBTN hLin hTW
  obtain ⟨⟨M₁, hIO, C_t, C_s, d_s, hCt, hCs, hB⟩, _⟩ := hThm3 hBTN hLin hTW
  obtain ⟨At, dt, As, ds, hM⟩ := tmPiAPOfThm3_bounds M₁ hIO hCt hCs hB
  exact strictIO_of_tm2Spec_subexp (tmPiAPOfThm3 M₁ hIO) (fun x => x.M)
    (fun x => by change 2 ≤ max 3 _; omega)
    _root_.id (fun x => by simp [encodePiAPInput]) 1
    (fun x => by simp [encodePiAPInput]) (by linarith : 0 < 3 * C_t) At dt As ds
    (fun x => (hM x).1) (fun x => (hM x).2)

end PrimeDirichletTM2.TM2.AffineCounting
