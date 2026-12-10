import PrimeDirichletTM2.AffineCounting.Cor5BinSearchLoopTM2

/-!
# Corollaries 4 and 5 `FinTM2` Reductions from Theorem 3 (`Corollaries45TM2`)

Re-exports `corollary4_of_theorem3` (from `Cor4PiAPTM2`) and `corollary5_count_of_theorem3`
(from `Cor5FixedCountTM2`), and completes **Corollary 5 (`cor:twin`)**:
- `corollary5_search_of_theorem3`: builds the strict-IO `FinTM2` machine computing
  `leastAffineTupleInDyadic a b x.N` (`Option ℕ`) via `O(M)` binary search on `[N, 2N]`
  (`tmCor5Loop`) piped through `tmOptionNatToEnc`.
- `corollary5_of_theorem3`: combines both conjuncts into `Model.Corollary5_TwinTuples r hr a ha b`.
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Endpoint Query Builders & Initializer for Corollary 5 Search -/

private noncomputable def ptmToLoQuery :
    PTM2 boolListBitEnc (pairBitEnc boolListBitEnc natEnc) (fun l => (l, bitsToNatList l - 1)) :=
  (PTM2.id boolListBitEnc).pair ((ptmBitsToNatList.pair (PTM2.const boolListBitEnc natEnc 1)).comp PTM2.natSub)

private noncomputable def ptmToHiQuery :
    PTM2 boolListBitEnc (pairBitEnc boolListBitEnc natEnc) (fun l => (l, 2 * bitsToNatList l)) :=
  (PTM2.id boolListBitEnc).pair (((PTM2.const boolListBitEnc natEnc 2).pair ptmBitsToNatList).comp PTM2.natMul)

private noncomputable def tmToLoQueryRaw := ptmToLoQuery.spec
private lemma polyTM2_toLoQueryRaw : PolyTM2 tmToLoQueryRaw := ptmToLoQuery.poly
attribute [irreducible] tmToLoQueryRaw

private noncomputable def tmToHiQueryRaw := ptmToHiQuery.spec
private lemma polyTM2_toHiQueryRaw : PolyTM2 tmToHiQueryRaw := ptmToHiQuery.poly
attribute [irreducible] tmToHiQueryRaw

private def natGe2LoQuery (x : NatGe2) : FixedQuery :=
  ⟨(x, x.N - 1), by dsimp only; have := x.hN; omega, by dsimp only; omega⟩

private def natGe2HiQuery (x : NatGe2) : FixedQuery :=
  ⟨(x, 2 * x.N), by dsimp only; have := x.hN; omega, le_rfl⟩

private noncomputable def tmKeyToLoQuery : TM2Spec natGe2KeyEnc fixedQueryEnc natGe2LoQuery :=
  tmToLoQueryRaw.pullback encodeNatGe2 (fun _ => rfl) (fun x => by
    unfold fixedQueryEnc natGe2LoQuery encodeNatGe2
    rw [bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)])

private noncomputable def tmKeyToHiQuery : TM2Spec natGe2KeyEnc fixedQueryEnc natGe2HiQuery :=
  tmToHiQueryRaw.pullback encodeNatGe2 (fun _ => rfl) (fun x => by
    unfold fixedQueryEnc natGe2HiQuery encodeNatGe2
    rw [bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)])

private lemma tmKeyToLoHi_poly :
    ∃ C d : ℕ, ∀ x : NatGe2,
      tmKeyToLoQuery.timeOf x ≤ C * x.M ^ d ∧ tmKeyToLoQuery.spaceOf x ≤ C * x.M ^ d ∧
      tmKeyToHiQuery.timeOf x ≤ C * x.M ^ d ∧ tmKeyToHiQuery.spaceOf x ≤ C * x.M ^ d := by
  rcases polyTM2_toLoQueryRaw with ⟨C1, d1, hC1⟩
  rcases polyTM2_toHiQueryRaw with ⟨C2, d2, hC2⟩
  set D := max (max d1 d2) 1
  set K := (C1 + C2 + 1) * 10 ^ D
  refine ⟨K, D, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hL : (boolListBitEnc (encodeNatGe2 x)).length + 1 ≤ 10 * x.M := by
    rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits]; omega
  have hp1 : ((boolListBitEnc (encodeNatGe2 x)).length + 1) ^ d1 ≤ 10 ^ D * x.M ^ D := by
    calc _ ≤ (10 * x.M) ^ d1 := Nat.pow_le_pow_left hL d1
      _ ≤ (10 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
      _ = 10 ^ D * x.M ^ D := Nat.mul_pow 10 _ D
  have hp2 : ((boolListBitEnc (encodeNatGe2 x)).length + 1) ^ d2 ≤ 10 ^ D * x.M ^ D := by
    calc _ ≤ (10 * x.M) ^ d2 := Nat.pow_le_pow_left hL d2
      _ ≤ (10 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
      _ = 10 ^ D * x.M ^ D := Nat.mul_pow 10 _ D
  have hk1 : C1 * (10 ^ D * x.M ^ D) ≤ K * x.M ^ D := by
    dsimp only [K]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hk2 : C2 * (10 ^ D * x.M ^ D) ≤ K * x.M ^ D := by
    dsimp only [K]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨le_trans (hC1 _).1 (le_trans (Nat.mul_le_mul_left _ hp1) hk1),
         le_trans (hC1 _).2 (le_trans (Nat.mul_le_mul_left _ hp1) hk1),
         le_trans (hC2 _).1 (le_trans (Nat.mul_le_mul_left _ hp2) hk2),
         le_trans (hC2 _).2 (le_trans (Nat.mul_le_mul_left _ hp2) hk2)⟩

attribute [irreducible] tmKeyToLoQuery tmKeyToHiQuery

private noncomputable def ptmCor5InitRaw :
    PTM2 (pairBitEnc boolListBitEnc natEnc) cor5RawEnc
      (fun p => (p, (bitsToNatList p.1, 2 * bitsToNatList p.1))) :=
  let mN := (PTM2.fst boolListBitEnc natEnc).comp ptmBitsToNatList
  let m2N := ((PTM2.const (pairBitEnc boolListBitEnc natEnc) natEnc 2).pair mN).comp PTM2.natMul
  (PTM2.id (pairBitEnc boolListBitEnc natEnc)).pair (mN.pair m2N)

private noncomputable def tmCor5InitRaw := ptmCor5InitRaw.spec
private lemma polyTM2_cor5InitRaw : PolyTM2 tmCor5InitRaw := ptmCor5InitRaw.poly
attribute [irreducible] tmCor5InitRaw

private noncomputable def cor5InitState {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (x : NatGe2) : Cor5State :=
  ⟨((x, piAffineFixed a b (x.N - 1)), (x.N, 2 * x.N)),
    le_trans (piAffineFixed_le_n a b (x.N - 1)) (Nat.sub_le _ _),
    le_rfl, by dsimp only; omega, le_rfl⟩

private lemma cor5_answer_eq_least {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (x : NatGe2) :
    (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
        some (cor5Final a b (cor5InitState a b x))
      else none) = leastAffineTupleInDyadic a b x.N := by
  let P : ℕ → Prop := fun n => ∀ i : Fin r,
    0 < (a i : ℤ) * (n : ℤ) + b i ∧ ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime
  have hiff := leastAffineTupleInDyadic_isSome_iff a b (show 1 ≤ x.N by have := x.hN; omega)
  by_cases hlt : piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)
  · simp only [hlt, decide_true, ↓reduceIte]
    have hsome : (leastAffineTupleInDyadic a b x.N).isSome := hiff.mpr hlt
    unfold leastAffineTupleInDyadic at hsome ⊢
    by_cases hex : ∃ n ∈ Finset.Icc x.N (2 * x.N),
        ∀ i : Fin r, 0 < (a i : ℤ) * (n : ℤ) + b i ∧ ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime
    · simp only [hex, ↓reduceDIte]
      congr 1
      have hspec := cor5Final_spec a b _ (cor5InitState a b x) rfl rfl rfl hlt
      exact binSearch_natFind_eq P (lo0 := 1) (A := x.N) (B := 2 * x.N)
        (by have := x.hN; omega) (by have := x.hN; omega) hspec.1 hspec.2.1
        hspec.2.2.1.symm (by change piAffineFixed a b _ < piAffineFixed a b _; rw [hspec.2.2.1]; exact hspec.2.2.2) _
    · exfalso
      simp only [Finset.mem_Icc] at hex
      rw [Option.isSome_iff_exists] at hsome
      split_ifs at hsome with h'
      · exact hex (by simpa [Finset.mem_Icc] using h')
      · rcases hsome with ⟨_, hcontra⟩; cases hcontra
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnone : ¬ (leastAffineTupleInDyadic a b x.N).isSome := fun h => hlt (hiff.mp h)
    cases h : leastAffineTupleInDyadic a b x.N with
    | none => rfl
    | some _ => simp [h] at hnone

/-! ## Section 2: Straight-Line `TM2Spec` Search Body & Bounds -/

private noncomputable def tmCor5Body {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    TM2Spec natGe2KeyEnc optionNatBitEnc (fun x : NatGe2 => leastAffineTupleInDyadic a b x.N) :=
  let mCLo := TM2Spec.comp tmKeyToLoQuery (tmFixedCount a ha b M₁ hIO)
  let mCHi := TM2Spec.comp tmKeyToHiQuery (tmFixedCount a ha b M₁ hIO)
  let mHas := TM2Spec.comp (TM2Spec.pair mCLo mCHi) PTM2.natLt.spec
  let mCLoPair : TM2Spec natGe2KeyEnc (pairBitEnc boolListBitEnc natEnc)
      (fun x : NatGe2 => (encodeNatGe2 x, piAffineFixed a b (x.N - 1))) :=
    (TM2Spec.pair (TM2Spec.id natGe2KeyEnc) mCLo).pullback _root_.id (fun _ => rfl) (fun _ => rfl)
  let mInitState : TM2Spec natGe2KeyEnc cor5StateEnc (cor5InitState a b) :=
    (TM2Spec.comp mCLoPair tmCor5InitRaw).pullback _root_.id (fun _ => rfl) (fun x => by
      change cor5StateEnc (cor5InitState a b x) =
        cor5RawEnc ((encodeNatGe2 x, piAffineFixed a b (x.N - 1)),
          (bitsToNatList (encodeNatGe2 x), 2 * bitsToNatList (encodeNatGe2 x)))
      unfold cor5StateEnc cor5InitState encodeNatGe2
      rw [bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)])
  let mAns := TM2Spec.comp mInitState (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB)
  let mOpt := TM2Spec.comp (TM2Spec.pair mHas mAns) tmOptionNatToEnc
  mOpt.weaken (cor5_answer_eq_least a b) _ _ (fun _ => le_rfl) (fun _ => le_rfl)

private lemma cor5_out_len_le {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (x : NatGe2) :
    (natEnc (cor5Final a b (cor5InitState a b x))).length ≤ x.M + 2 ∧
    (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length ≤ x.M + 3 := by
  have hN := natGe2_N_lt_two_pow x
  have h2N : 2 * x.N ≤ 2 ^ (x.M + 1) := by rw [pow_succ']; omega
  have h1 : (natEnc (cor5Final a b (cor5InitState a b x))).length ≤ x.M + 2 :=
    natEnc_length_le_of_le_two_pow (le_trans (cor5Final_le_two_mul a b _ (cor5InitState a b x) rfl) h2N)
  refine ⟨h1, ?_⟩
  rw [← cor5_answer_eq_least a b x]
  split_ifs
  · simp only [optionNatBitEnc, List.length_cons]; exact Nat.succ_le_succ h1
  · simp [optionNatBitEnc]

private lemma tmCor5Body_space {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)
    {Ck dk Af Asf dsf Al Asl dsl Clt dlt Ci di Co dopt D : ℕ}
    (hCk : ∀ x : NatGe2, tmKeyToLoQuery.spaceOf x ≤ Ck * x.M ^ dk ∧ tmKeyToHiQuery.spaceOf x ≤ Ck * x.M ^ dk)
    (hFs : ∀ q : FixedQuery, (tmFixedCount a ha b M₁ hIO).spaceOf q ≤ Asf * q.val.1.M ^ dsf)
    (hLs : ∀ s : Cor5State, (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).spaceOf s ≤ Asl * s.val.1.1.M ^ dsl)
    (hClt : ∀ p, PTM2.natLt.spec.spaceOf p ≤ Clt * ((nat2Enc p).length + 1) ^ dlt)
    (hCi : ∀ p, tmCor5InitRaw.spaceOf p ≤ Ci * ((pairBitEnc boolListBitEnc natEnc p).length + 1) ^ di)
    (hCo : ∀ p, tmOptionNatToEnc.spaceOf p ≤ Co * ((pairBitEnc boolBitEnc natEnc p).length + 1) ^ dopt)
    (hdk : dk ≤ D) (hdsf : dsf ≤ D) (hdsl : dsl ≤ D) (hdlt : dlt ≤ D) (hdi : di ≤ D) (hdopt : dopt ≤ D) (h1D_le : 1 ≤ D)
    (x : NatGe2) :
    let Klt := (Clt + 1) * 10 ^ D
    let Ki := (Ci + 1) * 20 ^ D
    let Ko := (Co + 1) * 10 ^ D
    let K := 1000 * (Ck + Af + Asf + Al + Asl + Klt + Ki + Ko + 200)
    (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).spaceOf x ≤ K * x.M ^ D := by
  intro Klt Ki Ko K
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
  have hKeyL : (natGe2KeyEnc x).length = 4 * M := by
    unfold natGe2KeyEnc; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]
  have hLoQL : (fixedQueryEnc (natGe2LoQuery x)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hHiQL : (fixedQueryEnc (natGe2HiQuery x)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hNlt : x.N < 2 ^ M := natGe2_N_lt_two_pow x
  have h2N : 2 * x.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
  have hcLoL : (natEnc (piAffineFixed a b (x.N - 1))).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) (le_trans (Nat.sub_le _ _) (le_of_lt hNlt)))
  have hcHiL : (natEnc (piAffineFixed a b (2 * x.N))).length ≤ M + 2 :=
    natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) h2N)
  have hSt0L : (cor5StateEnc (cor5InitState a b x)).length ≤ 25 * M + 30 := cor5StateEnc_length_le _
  obtain ⟨hAnsL, hOptL'⟩ := cor5_out_len_le a b x
  have hOptL : (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
      some (cor5Final a b (cor5InitState a b x)) else none)).length ≤ M + 3 := by
    rw [cor5_answer_eq_least]; exact hOptL'
  set pCLoHi : ℕ × ℕ := (piAffineFixed a b (x.N - 1), piAffineFixed a b (2 * x.N))
  set pInitIn : List Bool × ℕ := (encodeNatGe2 x, piAffineFixed a b (x.N - 1))
  set pHasAns : Bool × ℕ := (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)),
      cor5Final a b (cor5InitState a b x))
  have hPairCL : (pairBitEnc natEnc natEnc pCLoHi).length ≤ 4 * M + 8 := by
    rw [pairBitEnc_length]; dsimp only [pCLoHi]; omega
  have hInitInL : (pairBitEnc boolListBitEnc natEnc pInitIn).length ≤ 10 * M + 5 := by
    rw [pairBitEnc_length]; dsimp only [pInitIn]; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]; omega
  have hHasAnsL : (pairBitEnc boolBitEnc natEnc pHasAns).length ≤ M + 7 := by
    rw [pairBitEnc_length]; dsimp only [pHasAns]; simp [boolBitEnc]; omega
  have hCkLo : tmKeyToLoQuery.spaceOf x ≤ Ck * M ^ D := le_trans (hCk x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdk))
  have hCkHi : tmKeyToHiQuery.spaceOf x ≤ Ck * M ^ D := le_trans (hCk x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdk))
  have hFLoS : (tmFixedCount a ha b M₁ hIO).spaceOf (natGe2LoQuery x) ≤ Asf * M ^ D :=
    le_trans (hFs _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdsf))
  have hFHiS : (tmFixedCount a ha b M₁ hIO).spaceOf (natGe2HiQuery x) ≤ Asf * M ^ D :=
    le_trans (hFs _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdsf))
  have hLoopS : (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).spaceOf (cor5InitState a b x) ≤ Asl * M ^ D :=
    le_trans (hLs _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdsl))
  have hLtS : PTM2.natLt.spec.spaceOf pCLoHi ≤ Klt * M ^ D := by
    have h1 : (nat2Enc pCLoHi).length + 1 ≤ 10 * M := by change (pairBitEnc natEnc natEnc pCLoHi).length + 1 ≤ _; omega
    have h2 : ((nat2Enc pCLoHi).length + 1) ^ dlt ≤ 10 ^ D * M ^ D := by
      calc _ ≤ (10 * M) ^ dlt := Nat.pow_le_pow_left h1 dlt
        _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) hdlt
        _ = 10 ^ D * M ^ D := Nat.mul_pow 10 M D
    exact le_trans (hClt pCLoHi) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Klt]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have hInitS_raw : tmCor5InitRaw.spaceOf pInitIn ≤ Ki * M ^ D := by
    have h1 : (pairBitEnc boolListBitEnc natEnc pInitIn).length + 1 ≤ 20 * M := by omega
    have h2 : ((pairBitEnc boolListBitEnc natEnc pInitIn).length + 1) ^ di ≤ 20 ^ D * M ^ D := by
      calc _ ≤ (20 * M) ^ di := Nat.pow_le_pow_left h1 di
        _ ≤ (20 * M) ^ D := Nat.pow_le_pow_right (by omega) hdi
        _ = 20 ^ D * M ^ D := Nat.mul_pow 20 M D
    exact le_trans (hCi pInitIn) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Ki]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have hOptS_raw : tmOptionNatToEnc.spaceOf pHasAns ≤ Ko * M ^ D := by
    have h1 : (pairBitEnc boolBitEnc natEnc pHasAns).length + 1 ≤ 10 * M := by omega
    have h2 : ((pairBitEnc boolBitEnc natEnc pHasAns).length + 1) ^ dopt ≤ 10 ^ D * M ^ D := by
      calc _ ≤ (10 * M) ^ dopt := Nat.pow_le_pow_left h1 dopt
        _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) hdopt
        _ = 10 ^ D * M ^ D := Nat.mul_pow 10 M D
    exact le_trans (hCo pHasAns) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Ko]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  let mCLo := TM2Spec.comp tmKeyToLoQuery (tmFixedCount a ha b M₁ hIO)
  let mCHi := TM2Spec.comp tmKeyToHiQuery (tmFixedCount a ha b M₁ hIO)
  let mHas := TM2Spec.comp (TM2Spec.pair mCLo mCHi) PTM2.natLt.spec
  let mCLoPair : TM2Spec natGe2KeyEnc (pairBitEnc boolListBitEnc natEnc)
      (fun x : NatGe2 => (encodeNatGe2 x, piAffineFixed a b (x.N - 1))) :=
    (TM2Spec.pair (TM2Spec.id natGe2KeyEnc) mCLo).pullback _root_.id (fun _ => rfl) (fun _ => rfl)
  let mInitState : TM2Spec natGe2KeyEnc cor5StateEnc (cor5InitState a b) :=
    (TM2Spec.comp mCLoPair tmCor5InitRaw).pullback _root_.id (fun _ => rfl) (fun x => by
      change cor5StateEnc (cor5InitState a b x) =
        cor5RawEnc ((encodeNatGe2 x, piAffineFixed a b (x.N - 1)),
          (bitsToNatList (encodeNatGe2 x), 2 * bitsToNatList (encodeNatGe2 x)))
      unfold cor5StateEnc cor5InitState encodeNatGe2
      rw [bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)])
  let mAns := TM2Spec.comp mInitState (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB)
  let mOpt := TM2Spec.comp (TM2Spec.pair mHas mAns) tmOptionNatToEnc
  have hEqS : (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).spaceOf x = mOpt.spaceOf x := rfl
  rw [hEqS]
  have hIdS : (TM2Spec.id natGe2KeyEnc).spaceOf x = 3 * (4 * M) + 1 := by rw [tm2Spec_id_spaceOf, hKeyL]
  have hEqLo : (natGe2LoQuery x).val.2 = x.N - 1 := rfl
  have hEqHi : (natGe2HiQuery x).val.2 = 2 * x.N := rfl
  have hCLoS : mCLo.spaceOf x ≤ Ck * M ^ D + Asf * M ^ D + 100 * M ^ D := by
    have h : mCLo.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le tmKeyToLoQuery (tmFixedCount a ha b M₁ hIO) x
    rw [hKeyL, hEqLo] at h
    have h1 : 2 * (4 * M) + (fixedQueryEnc (natGe2LoQuery x)).length +
        2 * (natEnc (piAffineFixed a b (x.N - 1))).length + 1 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [h, hCkLo, hFLoS, h1]
  have hCHiS : mCHi.spaceOf x ≤ Ck * M ^ D + Asf * M ^ D + 100 * M ^ D := by
    have h : mCHi.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le tmKeyToHiQuery (tmFixedCount a ha b M₁ hIO) x
    rw [hKeyL, hEqHi] at h
    have h1 : 2 * (4 * M) + (fixedQueryEnc (natGe2HiQuery x)).length +
        2 * (natEnc (piAffineFixed a b (2 * x.N))).length + 1 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [h, hCkHi, hFHiS, h1]
  have hHasS : mHas.spaceOf x ≤ mCLo.spaceOf x + mCHi.spaceOf x + Klt * M ^ D + 100 * M ^ D := by
    have h1 : mHas.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le (TM2Spec.pair mCLo mCHi) PTM2.natLt.spec x
    have h2 := tm2Spec_pair_spaceOf_le mCLo mCHi x
    dsimp only at h1 h2; rw [hKeyL, hEqLo, hEqHi] at h1 h2
    change mHas.spaceOf x ≤ (TM2Spec.pair mCLo mCHi).spaceOf x + PTM2.natLt.spec.spaceOf pCLoHi +
      2 * (4 * M) + (pairBitEnc natEnc natEnc pCLoHi).length +
      2 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length + 1 at h1
    have h3 : 4 * (4 * M) + 3 * (natEnc (piAffineFixed a b (x.N - 1))).length +
        2 * (natEnc (piAffineFixed a b (2 * x.N))).length + 10 +
        (2 * (4 * M) + (pairBitEnc natEnc natEnc pCLoHi).length +
        2 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length + 1) ≤ 100 * M ^ D :=
      le_trans (by simp [boolBitEnc]; omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [h1, h2, hLtS, h3]
  have hInitS : mInitState.spaceOf x ≤ mCLo.spaceOf x + Ki * M ^ D + 200 * M ^ D := by
    have h1 : mInitState.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le mCLoPair tmCor5InitRaw x
    have h2 : mCLoPair.spaceOf x ≤ _ := tm2Spec_pair_spaceOf_le (TM2Spec.id natGe2KeyEnc) mCLo x
    dsimp only at h1 h2; rw [hKeyL] at h1; rw [hKeyL, hEqLo] at h2
    have hOutEq : (cor5RawEnc ((encodeNatGe2 x, piAffineFixed a b (x.N - 1)),
        (bitsToNatList (encodeNatGe2 x), 2 * bitsToNatList (encodeNatGe2 x)))).length =
        (cor5StateEnc (cor5InitState a b x)).length := by
      unfold cor5StateEnc cor5InitState encodeNatGe2; rw [bitsToNatList_fixedWidthBits hNlt]
    rw [hOutEq] at h1
    change mInitState.spaceOf x ≤ mCLoPair.spaceOf x + tmCor5InitRaw.spaceOf pInitIn +
      2 * (4 * M) + (pairBitEnc boolListBitEnc natEnc pInitIn).length +
      2 * (cor5StateEnc (cor5InitState a b x)).length + 1 at h1
    have h3 : (3 * (4 * M) + 1) + 4 * (4 * M) + 3 * (4 * M) + 2 * (natEnc (piAffineFixed a b (x.N - 1))).length + 10 +
        (2 * (4 * M) + (pairBitEnc boolListBitEnc natEnc pInitIn).length +
        2 * (cor5StateEnc (cor5InitState a b x)).length + 1) ≤ 200 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 200 hMD)
    linarith only [h1, h2, hIdS, hInitS_raw, h3]
  have hAnsS : mAns.spaceOf x ≤ mInitState.spaceOf x + Asl * M ^ D + 100 * M ^ D := by
    have h1 : mAns.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le mInitState (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB) x
    rw [hKeyL] at h1
    have h2 : 2 * (4 * M) + (cor5StateEnc (cor5InitState a b x)).length +
        2 * (natEnc (cor5Final a b (cor5InitState a b x))).length + 1 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [h1, hLoopS, h2]
  have hOptS1 : mOpt.spaceOf x ≤ _ := tm2Spec_comp_spaceOf_le (TM2Spec.pair mHas mAns) tmOptionNatToEnc x
  have hOptS2 := tm2Spec_pair_spaceOf_le mHas mAns x
  dsimp only at hOptS1 hOptS2; rw [hKeyL, hEqLo, hEqHi] at hOptS1 hOptS2
  change mOpt.spaceOf x ≤ (TM2Spec.pair mHas mAns).spaceOf x + tmOptionNatToEnc.spaceOf pHasAns +
    2 * (4 * M) + (pairBitEnc boolBitEnc natEnc pHasAns).length +
    2 * (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
      some (cor5Final a b (cor5InitState a b x)) else none)).length + 1 at hOptS1
  have hLinOpt : 4 * (4 * M) + 3 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length +
      2 * (natEnc (cor5Final a b (cor5InitState a b x))).length + 10 +
      (2 * (4 * M) + (pairBitEnc boolBitEnc natEnc pHasAns).length +
      2 * (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
        some (cor5Final a b (cor5InitState a b x)) else none)).length + 1) ≤ 100 * M ^ D :=
    le_trans (by simp only [boolBitEnc, List.length_singleton]; omega) (Nat.mul_le_mul_left 100 hMD)
  have hKeq : K * M ^ D = 1000 * (Ck * M ^ D) + 1000 * (Af * M ^ D) + 1000 * (Asf * M ^ D) +
      1000 * (Al * M ^ D) + 1000 * (Asl * M ^ D) + 1000 * (Klt * M ^ D) + 1000 * (Ki * M ^ D) +
      1000 * (Ko * M ^ D) + 200000 * M ^ D := by dsimp only [K]; ring
  change mOpt.spaceOf x ≤ K * M ^ D
  linarith only [hCLoS, hCHiS, hHasS, hInitS, hAnsS, hOptS1, hOptS2, hOptS_raw, hLinOpt, hKeq,
    Nat.zero_le (Ck * M ^ D), Nat.zero_le (Af * M ^ D), Nat.zero_le (Asf * M ^ D),
    Nat.zero_le (Al * M ^ D), Nat.zero_le (Asl * M ^ D), Nat.zero_le (Klt * M ^ D),
    Nat.zero_le (Ki * M ^ D), Nat.zero_le (Ko * M ^ D), Nat.zero_le (M ^ D)]

private lemma tmCor5Body_time_nat {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)
    {Ck dk Clt dlt Ci di Co dopt D : ℕ}
    (hCk : ∀ x : NatGe2, tmKeyToLoQuery.timeOf x ≤ Ck * x.M ^ dk ∧ tmKeyToHiQuery.timeOf x ≤ Ck * x.M ^ dk)
    (hClt : ∀ p, PTM2.natLt.spec.timeOf p ≤ Clt * ((nat2Enc p).length + 1) ^ dlt)
    (hCi : ∀ p, tmCor5InitRaw.timeOf p ≤ Ci * ((pairBitEnc boolListBitEnc natEnc p).length + 1) ^ di)
    (hCo : ∀ p, tmOptionNatToEnc.timeOf p ≤ Co * ((pairBitEnc boolBitEnc natEnc p).length + 1) ^ dopt)
    (hdk : dk ≤ D) (hdlt : dlt ≤ D) (hdi : di ≤ D) (hdopt : dopt ≤ D) (h1D_le : 1 ≤ D)
    (x : NatGe2) :
    let Klt := (Clt + 1) * 10 ^ D
    let Ki := (Ci + 1) * 20 ^ D
    let Ko := (Co + 1) * 10 ^ D
    (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x ≤
      128 * (Ck * x.M ^ D) + 96 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2LoQuery x) +
      32 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2HiQuery x) +
      8 * (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf (cor5InitState a b x) +
      8 * (Klt * x.M ^ D) + 16 * (Ki * x.M ^ D) + 2 * (Ko * x.M ^ D) + 15000 * x.M ^ D := by
  intro Klt Ki Ko
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
  have hKeyL : (natGe2KeyEnc x).length = 4 * M := by
    unfold natGe2KeyEnc; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]
  have hLoQL : (fixedQueryEnc (natGe2LoQuery x)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hHiQL : (fixedQueryEnc (natGe2HiQuery x)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hNlt : x.N < 2 ^ M := natGe2_N_lt_two_pow x
  have h2N : 2 * x.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
  have hcLoL : (natEnc (piAffineFixed a b (x.N - 1))).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) (le_trans (Nat.sub_le _ _) (le_of_lt hNlt)))
  have hcHiL : (natEnc (piAffineFixed a b (2 * x.N))).length ≤ M + 2 :=
    natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) h2N)
  have hSt0L : (cor5StateEnc (cor5InitState a b x)).length ≤ 25 * M + 30 := cor5StateEnc_length_le _
  obtain ⟨hAnsL, hOptL'⟩ := cor5_out_len_le a b x
  have hOptL : (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
      some (cor5Final a b (cor5InitState a b x)) else none)).length ≤ M + 3 := by
    rw [cor5_answer_eq_least]; exact hOptL'
  set pCLoHi : ℕ × ℕ := (piAffineFixed a b (x.N - 1), piAffineFixed a b (2 * x.N))
  set pInitIn : List Bool × ℕ := (encodeNatGe2 x, piAffineFixed a b (x.N - 1))
  set pHasAns : Bool × ℕ := (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)),
      cor5Final a b (cor5InitState a b x))
  have hPairCL : (pairBitEnc natEnc natEnc pCLoHi).length ≤ 4 * M + 8 := by
    rw [pairBitEnc_length]; dsimp only [pCLoHi]; omega
  have hInitInL : (pairBitEnc boolListBitEnc natEnc pInitIn).length ≤ 10 * M + 5 := by
    rw [pairBitEnc_length]; dsimp only [pInitIn]; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]; omega
  have hHasAnsL : (pairBitEnc boolBitEnc natEnc pHasAns).length ≤ M + 7 := by
    rw [pairBitEnc_length]; dsimp only [pHasAns]; simp [boolBitEnc]; omega
  have hCkLo : tmKeyToLoQuery.timeOf x ≤ Ck * M ^ D := le_trans (hCk x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdk))
  have hCkHi : tmKeyToHiQuery.timeOf x ≤ Ck * M ^ D := le_trans (hCk x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdk))
  have hLtT : PTM2.natLt.spec.timeOf pCLoHi ≤ Klt * M ^ D := by
    have h1 : (nat2Enc pCLoHi).length + 1 ≤ 10 * M := by change (pairBitEnc natEnc natEnc pCLoHi).length + 1 ≤ _; omega
    have h2 : ((nat2Enc pCLoHi).length + 1) ^ dlt ≤ 10 ^ D * M ^ D := by
      calc _ ≤ (10 * M) ^ dlt := Nat.pow_le_pow_left h1 dlt
        _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) hdlt
        _ = 10 ^ D * M ^ D := Nat.mul_pow 10 M D
    exact le_trans (hClt pCLoHi) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Klt]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have hInitT_raw : tmCor5InitRaw.timeOf pInitIn ≤ Ki * M ^ D := by
    have h1 : (pairBitEnc boolListBitEnc natEnc pInitIn).length + 1 ≤ 20 * M := by omega
    have h2 : ((pairBitEnc boolListBitEnc natEnc pInitIn).length + 1) ^ di ≤ 20 ^ D * M ^ D := by
      calc _ ≤ (20 * M) ^ di := Nat.pow_le_pow_left h1 di
        _ ≤ (20 * M) ^ D := Nat.pow_le_pow_right (by omega) hdi
        _ = 20 ^ D * M ^ D := Nat.mul_pow 20 M D
    exact le_trans (hCi pInitIn) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Ki]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have hOptT_raw : tmOptionNatToEnc.timeOf pHasAns ≤ Ko * M ^ D := by
    have h1 : (pairBitEnc boolBitEnc natEnc pHasAns).length + 1 ≤ 10 * M := by omega
    have h2 : ((pairBitEnc boolBitEnc natEnc pHasAns).length + 1) ^ dopt ≤ 10 ^ D * M ^ D := by
      calc _ ≤ (10 * M) ^ dopt := Nat.pow_le_pow_left h1 dopt
        _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) hdopt
        _ = 10 ^ D * M ^ D := Nat.mul_pow 10 M D
    exact le_trans (hCo pHasAns) (le_trans (Nat.mul_le_mul_left _ h2) (by dsimp only [Ko]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  let mCLo := TM2Spec.comp tmKeyToLoQuery (tmFixedCount a ha b M₁ hIO)
  let mCHi := TM2Spec.comp tmKeyToHiQuery (tmFixedCount a ha b M₁ hIO)
  let mHas := TM2Spec.comp (TM2Spec.pair mCLo mCHi) PTM2.natLt.spec
  let mCLoPair : TM2Spec natGe2KeyEnc (pairBitEnc boolListBitEnc natEnc)
      (fun x : NatGe2 => (encodeNatGe2 x, piAffineFixed a b (x.N - 1))) :=
    (TM2Spec.pair (TM2Spec.id natGe2KeyEnc) mCLo).pullback _root_.id (fun _ => rfl) (fun _ => rfl)
  let mInitState : TM2Spec natGe2KeyEnc cor5StateEnc (cor5InitState a b) :=
    (TM2Spec.comp mCLoPair tmCor5InitRaw).pullback _root_.id (fun _ => rfl) (fun x => by
      change cor5StateEnc (cor5InitState a b x) =
        cor5RawEnc ((encodeNatGe2 x, piAffineFixed a b (x.N - 1)),
          (bitsToNatList (encodeNatGe2 x), 2 * bitsToNatList (encodeNatGe2 x)))
      unfold cor5StateEnc cor5InitState encodeNatGe2
      rw [bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)])
  let mAns := TM2Spec.comp mInitState (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB)
  let mOpt := TM2Spec.comp (TM2Spec.pair mHas mAns) tmOptionNatToEnc
  have hEqT : (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x = mOpt.timeOf x := rfl
  rw [hEqT]
  have hIdT : (TM2Spec.id natGe2KeyEnc).timeOf x ≤ 16 * M + 8 := by rw [tm2Spec_id_timeOf, hKeyL]; omega
  have hEqLo : (natGe2LoQuery x).val.2 = x.N - 1 := rfl
  have hEqHi : (natGe2HiQuery x).val.2 = 2 * x.N := rfl
  have hCLoT : mCLo.timeOf x ≤ 2 * (Ck * M ^ D) + 2 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2LoQuery x) + 100 * M ^ D := by
    dsimp only [mCLo]; rw [tm2Spec_comp_timeOf, hKeyL, hEqLo]
    have h1 : 4 * (4 * M) + 4 * (fixedQueryEnc (natGe2LoQuery x)).length +
        4 * (natEnc (piAffineFixed a b (x.N - 1))).length + 18 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [hCkLo, h1]
  have hCHiT : mCHi.timeOf x ≤ 2 * (Ck * M ^ D) + 2 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2HiQuery x) + 100 * M ^ D := by
    dsimp only [mCHi]; rw [tm2Spec_comp_timeOf, hKeyL, hEqHi]
    have h1 : 4 * (4 * M) + 4 * (fixedQueryEnc (natGe2HiQuery x)).length +
        4 * (natEnc (piAffineFixed a b (2 * x.N))).length + 18 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    linarith only [hCkHi, h1]
  have hHasT : mHas.timeOf x ≤ 4 * mCLo.timeOf x + 4 * mCHi.timeOf x + 2 * (Klt * M ^ D) + 200 * M ^ D := by
    dsimp only [mHas]; rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]; dsimp only; rw [hKeyL, hEqLo, hEqHi]
    change 2 * (2 * mCLo.timeOf x + 2 * mCHi.timeOf x + 6 * (4 * M) +
      4 * (natEnc (piAffineFixed a b (x.N - 1))).length + 4 * (natEnc (piAffineFixed a b (2 * x.N))).length + 22) +
      2 * PTM2.natLt.spec.timeOf pCLoHi + 4 * (4 * M) + 4 * (pairBitEnc natEnc natEnc pCLoHi).length +
      4 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length + 18 ≤ _
    have h1 : 2 * (6 * (4 * M) + 4 * (natEnc (piAffineFixed a b (x.N - 1))).length +
        4 * (natEnc (piAffineFixed a b (2 * x.N))).length + 22) +
        4 * (4 * M) + 4 * (pairBitEnc natEnc natEnc pCLoHi).length +
        4 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length + 18 ≤ 200 * M ^ D :=
      le_trans (by simp [boolBitEnc]; omega) (Nat.mul_le_mul_left 200 hMD)
    linarith only [hLtT, h1]
  have hInitT : mInitState.timeOf x ≤ 4 * mCLo.timeOf x + 2 * (Ki * M ^ D) + 500 * M ^ D := by
    change (TM2Spec.comp mCLoPair tmCor5InitRaw).timeOf x ≤ _
    rw [tm2Spec_comp_timeOf]
    have hpT : mCLoPair.timeOf x = (TM2Spec.pair (TM2Spec.id natGe2KeyEnc) mCLo).timeOf x := rfl
    rw [hpT, tm2Spec_pair_timeOf]; dsimp only; rw [hKeyL, hEqLo]
    have hOutEq : (cor5RawEnc ((encodeNatGe2 x, piAffineFixed a b (x.N - 1)),
        (bitsToNatList (encodeNatGe2 x), 2 * bitsToNatList (encodeNatGe2 x)))).length =
        (cor5StateEnc (cor5InitState a b x)).length := by
      unfold cor5StateEnc cor5InitState encodeNatGe2; rw [bitsToNatList_fixedWidthBits hNlt]
    rw [hOutEq]
    change 2 * (2 * (TM2Spec.id natGe2KeyEnc).timeOf x + 2 * mCLo.timeOf x + 6 * (4 * M) + 4 * (4 * M) +
      4 * (natEnc (piAffineFixed a b (x.N - 1))).length + 22) + 2 * tmCor5InitRaw.timeOf pInitIn +
      4 * (4 * M) + 4 * (pairBitEnc boolListBitEnc natEnc pInitIn).length +
      4 * (cor5StateEnc (cor5InitState a b x)).length + 18 ≤ _
    have h1 : 2 * (2 * (16 * M + 8) + 6 * (4 * M) + 4 * (4 * M) +
        4 * (natEnc (piAffineFixed a b (x.N - 1))).length + 22) + 4 * (4 * M) +
        4 * (pairBitEnc boolListBitEnc natEnc pInitIn).length +
        4 * (cor5StateEnc (cor5InitState a b x)).length + 18 ≤ 500 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 500 hMD)
    linarith only [hIdT, hInitT_raw, h1]
  have hAnsT : mAns.timeOf x ≤ 2 * mInitState.timeOf x +
      2 * (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf (cor5InitState a b x) + 200 * M ^ D := by
    dsimp only [mAns]; rw [tm2Spec_comp_timeOf, hKeyL]
    have h1 : 4 * (4 * M) + 4 * (cor5StateEnc (cor5InitState a b x)).length +
        4 * (natEnc (cor5Final a b (cor5InitState a b x))).length + 18 ≤ 200 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 200 hMD)
    linarith only [h1]
  have hOptT : mOpt.timeOf x ≤ 4 * mHas.timeOf x + 4 * mAns.timeOf x + 2 * (Ko * M ^ D) + 200 * M ^ D := by
    dsimp only [mOpt]; rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]; dsimp only; rw [hKeyL, hEqLo, hEqHi]
    change 2 * (2 * mHas.timeOf x + 2 * mAns.timeOf x + 6 * (4 * M) +
      4 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length +
      4 * (natEnc (cor5Final a b (cor5InitState a b x))).length + 22) + 2 * tmOptionNatToEnc.timeOf pHasAns +
      4 * (4 * M) + 4 * (pairBitEnc boolBitEnc natEnc pHasAns).length +
      4 * (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
        some (cor5Final a b (cor5InitState a b x)) else none)).length + 18 ≤ _
    have h1 : 2 * (6 * (4 * M) + 4 * (boolBitEnc (decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)))).length +
        4 * (natEnc (cor5Final a b (cor5InitState a b x))).length + 22) +
        4 * (4 * M) + 4 * (pairBitEnc boolBitEnc natEnc pHasAns).length +
        4 * (optionNatBitEnc (if decide (piAffineFixed a b (x.N - 1) < piAffineFixed a b (2 * x.N)) then
          some (cor5Final a b (cor5InitState a b x)) else none)).length + 18 ≤ 200 * M ^ D :=
      le_trans (by simp only [boolBitEnc, List.length_singleton]; omega) (Nat.mul_le_mul_left 200 hMD)
    linarith only [hOptT_raw, h1]
  change mOpt.timeOf x ≤ 128 * (Ck * M ^ D) + 96 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2LoQuery x) +
      32 * (tmFixedCount a ha b M₁ hIO).timeOf (natGe2HiQuery x) +
      8 * (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf (cor5InitState a b x) +
      8 * (Klt * M ^ D) + 16 * (Ki * M ^ D) + 2 * (Ko * M ^ D) + 15000 * M ^ D
  linarith only [hCLoT, hCHiT, hHasT, hInitT, hAnsT, hOptT, Nat.zero_le (M ^ D)]

private lemma tmCor5Body_bounds {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
    ∃ A_t d_t A_s d_s' : ℕ, ∀ x : NatGe2,
      ((tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x : ℝ) ≤ (A_t : ℝ) * (x.M : ℝ) ^ d_t *
        (2 : ℝ) ^ (c' * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).spaceOf x ≤ A_s * x.M ^ d_s' := by
  intro c'
  obtain ⟨Ck, dk, hCk⟩ := tmKeyToLoHi_poly
  obtain ⟨Af, df, Asf, dsf, hF⟩ := tmFixedCount_bounds hr a ha b M₁ hIO hCt hCs hB
  obtain ⟨Al, dl, Asl, dsl, hL⟩ := tmCor5Loop_bounds hr a ha b M₁ hIO hCt hCs hB
  rcases PTM2.natLt.poly with ⟨Clt, dlt, hClt⟩
  rcases polyTM2_cor5InitRaw with ⟨Ci, di, hCi⟩
  rcases polyTM2_optionNatToEnc with ⟨Co, dopt, hCo⟩
  set D := max (max (max dk df) (max dsf dl)) (max (max dsl dlt) (max di (max dopt 1)))
  set Klt := (Clt + 1) * 10 ^ D
  set Ki := (Ci + 1) * 20 ^ D
  set Ko := (Co + 1) * 10 ^ D
  set K := 1000 * (Ck + Af + Asf + Al + Asl + Klt + Ki + Ko + 200)
  have hdk : dk ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdf : df ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdsf : dsf ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdl : dl ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdsl : dsl ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdlt : dlt ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdi : di ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdopt : dopt ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right di _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h1D_le : 1 ≤ D := le_trans (le_max_right dopt 1) (le_trans (le_max_right di _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨K, D, K, D, fun x => ⟨?_,
    tmCor5Body_space hr a ha b M₁ hIO hCt hCs hB
      (fun y => ⟨(hCk y).2.1, (hCk y).2.2.2⟩) (fun q => (hF q).2) (fun s => (hL s).2)
      (fun p => (hClt p).2) (fun p => (hCi p).2) (fun p => (hCo p).2)
      hdk hdsf hdsl hdlt hdi hdopt h1D_le x⟩⟩
  set M := x.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hCombN := tmCor5Body_time_nat hr a ha b M₁ hIO hCt hCs hB
    (fun y => ⟨(hCk y).1, (hCk y).2.2.1⟩) (fun p => (hClt p).1) (fun p => (hCi p).1) (fun p => (hCo p).1)
    hdk hdlt hdi hdopt h1D_le x
  set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
  have hc'pos : 0 < c' := mul_pos (by positivity) hCt
  have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hFLoR : ((tmFixedCount a ha b M₁ hIO).timeOf (natGe2LoQuery x) : ℝ) ≤ (Af : ℝ) * (M : ℝ) ^ D * E :=
    le_trans (hF _).1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1r hdf) (by positivity)) (by positivity))
  have hFHiR : ((tmFixedCount a ha b M₁ hIO).timeOf (natGe2HiQuery x) : ℝ) ≤ (Af : ℝ) * (M : ℝ) ^ D * E :=
    le_trans (hF _).1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1r hdf) (by positivity)) (by positivity))
  have hLoopR : ((tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf (cor5InitState a b x) : ℝ) ≤ (Al : ℝ) * (M : ℝ) ^ D * E :=
    le_trans (hL _).1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1r hdl) (by positivity)) (by positivity))
  have hLift : ∀ (c : ℕ), (c : ℝ) * (M : ℝ) ^ D ≤ (c : ℝ) * (M : ℝ) ^ D * E := fun c =>
    le_mul_of_one_le_right (by positivity) hE1
  have hCombR : ((tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x : ℝ) ≤
      128 * ((Ck : ℝ) * (M : ℝ) ^ D * E) + 96 * ((Af : ℝ) * (M : ℝ) ^ D * E) +
      32 * ((Af : ℝ) * (M : ℝ) ^ D * E) + 8 * ((Al : ℝ) * (M : ℝ) ^ D * E) +
      8 * ((Klt : ℝ) * (M : ℝ) ^ D * E) + 16 * ((Ki : ℝ) * (M : ℝ) ^ D * E) +
      2 * ((Ko : ℝ) * (M : ℝ) ^ D * E) + 15000 * ((M : ℝ) ^ D * E) := by
    have h1 : ((tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x : ℝ) ≤
        128 * ((Ck : ℝ) * (M : ℝ) ^ D) + 96 * ((tmFixedCount a ha b M₁ hIO).timeOf (natGe2LoQuery x) : ℝ) +
        32 * ((tmFixedCount a ha b M₁ hIO).timeOf (natGe2HiQuery x) : ℝ) +
        8 * ((tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf (cor5InitState a b x) : ℝ) +
        8 * ((Klt : ℝ) * (M : ℝ) ^ D) + 16 * ((Ki : ℝ) * (M : ℝ) ^ D) +
        2 * ((Ko : ℝ) * (M : ℝ) ^ D) + 15000 * ((M : ℝ) ^ D) := by exact_mod_cast hCombN
    have hL1 := hLift Ck; have hL2 := hLift Klt; have hL3 := hLift Ki; have hL4 := hLift Ko
    have hL5 : (M : ℝ) ^ D ≤ (M : ℝ) ^ D * E := le_mul_of_one_le_right (by positivity) hE1
    linarith only [h1, hFLoR, hFHiR, hLoopR, hL1, hL2, hL3, hL4, hL5]
  have hKeq : (K : ℝ) * (M : ℝ) ^ D * E =
      1000 * ((Ck : ℝ) * (M : ℝ) ^ D * E) + 1000 * ((Af : ℝ) * (M : ℝ) ^ D * E) +
      1000 * ((Asf : ℝ) * (M : ℝ) ^ D * E) + 1000 * ((Al : ℝ) * (M : ℝ) ^ D * E) +
      1000 * ((Asl : ℝ) * (M : ℝ) ^ D * E) + 1000 * ((Klt : ℝ) * (M : ℝ) ^ D * E) +
      1000 * ((Ki : ℝ) * (M : ℝ) ^ D * E) + 1000 * ((Ko : ℝ) * (M : ℝ) ^ D * E) +
      200000 * ((M : ℝ) ^ D * E) := by dsimp only [K]; push_cast; ring
  have hP1 : (0 : ℝ) ≤ (Ck : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP2 : (0 : ℝ) ≤ (Af : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP3 : (0 : ℝ) ≤ (Asf : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP4 : (0 : ℝ) ≤ (Al : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP5 : (0 : ℝ) ≤ (Asl : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP6 : (0 : ℝ) ≤ (Klt : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP7 : (0 : ℝ) ≤ (Ki : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP8 : (0 : ℝ) ≤ (Ko : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hPM : (0 : ℝ) ≤ (M : ℝ) ^ D * E := by positivity
  rw [hKeq]; linarith only [hCombR, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hPM]

attribute [irreducible] tmCor5Body

/-! ## Section 3: Main Exported Corollary 5 Reduction (`corollary5_of_theorem3`) -/

theorem corollary5_search_of_theorem3 {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    ∃ M₂ : TM2ComputableInTimeSpace encodeNatGe2 optionNatBitEnc
        (fun x => leastAffineTupleInDyadic a b x.N),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t' C_s' : ℝ, ∃ d_s' : ℕ, 0 < C_t' ∧ 0 < C_s' ∧
        ∀ x : NatGe2,
          (M₂.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t' * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeNatGe2 x).length : ℝ) ≤ C_s' * (x.M : ℝ) ^ d_s' := by
  let mAll := TM2Spec.comp tmNatGe2ToKey (tmCor5Body hr a ha b M₁ hIO hCt hCs hB)
  obtain ⟨Ck0, dk0, hCk0⟩ := tmNatGe2ToKey_poly
  obtain ⟨Abt, dbt, Abs, dbs, hBody⟩ := tmCor5Body_bounds hr a ha b M₁ hIO hCt hCs hB
  set c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
  have hc'pos : 0 < c' := mul_pos (by positivity) hCt
  set Dt := max (max dk0 dbt) 1
  set Ds := max (max dk0 dbs) 1
  refine strictIO_of_tm2Spec_subexp mAll (fun x => x.M)
    (fun x => by change 2 ≤ max 3 _; omega)
    _root_.id (fun x => by simp [encodeNatGe2, fixedWidthBits]) 1
    (fun x => by simp [encodeNatGe2, fixedWidthBits])
    hc'pos (10 * (Ck0 + Abt + 200)) Dt (10 * (Ck0 + Abs + 200)) Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := le_max_left 3 _
    have hM1 : 1 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hMD : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max dk0 dbt) 1)
    set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
    have hInL : (encodeNatGe2 x).length = M := by simp [encodeNatGe2, fixedWidthBits, M]
    have hKeyL : (natGe2KeyEnc x).length = 4 * M := by
      unfold natGe2KeyEnc; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]
    have hOutL : (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length ≤ M + 3 := (cor5_out_len_le a b x).2
    change ((TM2Spec.comp tmNatGe2ToKey (tmCor5Body hr a ha b M₁ hIO hCt hCs hB)).timeOf x : ℝ) ≤ _
    rw [tm2Spec_comp_timeOf, hInL]; simp only [id_eq]; rw [hKeyL]
    have hK0 : (tmNatGe2ToKey.timeOf x : ℝ) ≤ (Ck0 : ℝ) * (M : ℝ) ^ Dt * E := by
      have h1 : tmNatGe2ToKey.timeOf x ≤ Ck0 * M ^ Dt :=
        le_trans (hCk0 x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
      exact le_trans (by exact_mod_cast h1) (le_mul_of_one_le_right (by positivity) hE1)
    have hB' : ((tmCor5Body hr a ha b M₁ hIO hCt hCs hB).timeOf x : ℝ) ≤ (Abt : ℝ) * (M : ℝ) ^ Dt * E :=
      le_trans (hBody x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hM1) (le_trans (le_max_right _ _) (le_max_left _ _))) (by positivity))
        (by positivity))
    have hLin : (4 * M + 4 * (4 * M) +
        4 * (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length + 18 : ℝ) ≤ 200 * ((M : ℝ) ^ Dt * E) := by
      have hn : 4 * M + 4 * (4 * M) +
          4 * (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length + 18 ≤ 200 * M ^ Dt :=
        le_trans (by omega) (Nat.mul_le_mul_left 200 hMD)
      have hr : (4 * M + 4 * (4 * M) +
          4 * (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length + 18 : ℝ) ≤ 200 * (M : ℝ) ^ Dt := by
        exact_mod_cast hn
      have h2 : 200 * (M : ℝ) ^ Dt ≤ 200 * ((M : ℝ) ^ Dt * E) := by
        rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1
      linarith only [hr, h2]
    have hKeq : ((10 * (Ck0 + Abt + 200) : ℕ) : ℝ) * (M : ℝ) ^ Dt * E =
        10 * ((Ck0 : ℝ) * (M : ℝ) ^ Dt * E) + 10 * ((Abt : ℝ) * (M : ℝ) ^ Dt * E) + 2000 * ((M : ℝ) ^ Dt * E) := by
      push_cast; ring
    have hP0 : (0 : ℝ) ≤ (Ck0 : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hP1 : (0 : ℝ) ≤ (Abt : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := by positivity
    rw [hKeq]; push_cast; linarith only [hK0, hB', hLin, hP0, hP1, hPM]
  · set M := x.M
    have hM3 : 3 ≤ M := le_max_left 3 _
    have hM1 : 1 ≤ M := by omega
    have hMD : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max dk0 dbs) 1)
    have hInL : (encodeNatGe2 x).length = M := by simp [encodeNatGe2, fixedWidthBits, M]
    have hKeyL : (natGe2KeyEnc x).length = 4 * M := by
      unfold natGe2KeyEnc; rw [boolListBitEnc_length_eq]; simp [encodeNatGe2, fixedWidthBits, M]
    have hOutL : (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length ≤ M + 3 := (cor5_out_len_le a b x).2
    have hSp := tm2Spec_comp_spaceOf_le tmNatGe2ToKey (tmCor5Body hr a ha b M₁ hIO hCt hCs hB) x
    rw [hInL] at hSp; simp only [id_eq] at hSp; rw [hKeyL] at hSp
    have hK0 : tmNatGe2ToKey.spaceOf x ≤ Ck0 * M ^ Ds :=
      le_trans (hCk0 x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hB' : (tmCor5Body hr a ha b M₁ hIO hCt hCs hB).spaceOf x ≤ Abs * M ^ Ds :=
      le_trans (hBody x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hLin : 2 * M + 4 * M +
        2 * (optionNatBitEnc (leastAffineTupleInDyadic a b x.N)).length + 1 ≤ 200 * M ^ Ds :=
      le_trans (by omega) (Nat.mul_le_mul_left 200 hMD)
    have hKeq : 10 * (Ck0 + Abs + 200) * M ^ Ds =
        10 * (Ck0 * M ^ Ds) + 10 * (Abs * M ^ Ds) + 2000 * M ^ Ds := by ring
    change (TM2Spec.comp tmNatGe2ToKey (tmCor5Body hr a ha b M₁ hIO hCt hCs hB)).spaceOf x ≤ _
    omega

/-- **Corollary 5 (`cor:twin`) reduction**: for fixed `r ≥ 1`, `a` (`a_i ≥ 1`), and `b`,
`Model.Theorem3_AffineCounting r hr` directly implies both conjuncts of
`Model.Corollary5_TwinTuples r hr a ha b`. -/
theorem corollary5_of_theorem3 (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ) (hThm3 : Model.Theorem3_AffineCounting r hr) :
    Model.Corollary5_TwinTuples r hr a ha b := by
  intro hBTN hLin hTW
  obtain ⟨⟨M₁, hIO, C_t, C_s, d_s, hCt, hCs, hB⟩, _⟩ := hThm3 hBTN hLin hTW
  exact ⟨corollary5_count_of_theorem3 hr a ha b M₁ hIO hCt hCs hB,
         corollary5_search_of_theorem3 hr a ha b M₁ hIO hCt hCs hB⟩

end PrimeDirichletTM2.TM2.AffineCounting
