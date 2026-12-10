import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxBijection
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersModPowTM2
import PrimeDirichletTM2.BTNEngine.FFTPrimeMachine
import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts

/-!
# Concrete `Σ`-Box BTN Circuit Builder (`SigmaBoxCircuitTM2`, Paper Lemma 9 Step 3)

Completes Paper Lemma 9, Step 3 by pairing the verified circuit specification and exact witness
bijection of `SigmaBoxSpec` / `SigmaBoxBijection` with a constructive polynomial-time,
polynomial-space `FinTM2` circuit builder:

1. `ptmTwoPowCapped`: exact `2 ^ k` capped at `wBus.length` via `PTM2.loop`.
2. Three-stage raw mirror (`rawSigmaBoxStage1`, `rawSigmaBoxStage2`, `rawSigmaBoxStage3`) and
   irreducible `PTM2` builders (`ptmSigmaBoxStage1`, `ptmSigmaBoxStage2`, `ptmSigmaBoxStage3`,
   `ptmSigmaBoxCircuitRaw`) emitting `(sigmaBoxCircuitDesc a, sigmaBoxDesignatedWires a)`.
3. `tmBuildSigmaBoxCircuit` (`attribute [irreducible]`): calls `tmFindFFTPrime` once on `a.M'`
   and runs `ptmSigmaBoxCircuitRaw`, with polynomial time & space bound `tmBuildSigmaBoxCircuit_poly`
   under `Model.UnconditionalLinnik5`.
4. `sigmaBoxCircuit_summary`: unified Paper Lemma 9, Step 3 theorem combining `AllWiresUsed`,
   edge/degree bounds, exact witness bijection, support cardinality `|D| ≤ 2^(3 * M')`, exact
   contraction, and polynomial-time/space `FinTM2` construction.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Capped Power of Two (`ptmTwoPowCapped`) & Bus Concatenation Helpers -/

/-- Exact `2 ^ k` when `k ≤ wBus.length`, and `1` otherwise. -/
def twoPowCapped (k : ℕ) (wBus : List Bool) : ℕ :=
  if k ≤ wBus.length then 2 ^ k else 1

private abbrev tpCapSt := (ℕ × ℕ) × List Bool
private abbrev tpCapStEnc : tpCapSt → List Bool := pairBitEnc nat2Enc boolListBitEnc

private noncomputable def ptmTwoPowCappedLoop :
    PTM2 tpCapStEnc natEnc
      (fun p => if p.1.1 ≤ p.2.length then p.1.2 * 2 ^ p.1.1 else p.1.2) := by
  let mKA := PTM2.fst nat2Enc boolListBitEnc
  let mRef := PTM2.snd nat2Enc boolListBitEnc
  let mK := mKA.comp (PTM2.fst natEnc natEnc)
  let mAcc := mKA.comp (PTM2.snd natEnc natEnc)
  let mLim := mRef.comp (PTM2.listLength boolBitEnc false)
  let mDone := ((mK.comp PTM2.isZero).pair ((mLim.pair mK).comp PTM2.natLt)).comp PTM2.boolOr
  let mNext := (((mK.comp (PTM2.subConst 1)).pair (mAcc.comp PTM2.natShiftL1)).pair mRef).comp
    (PTM2.inl tpCapStEnc natEnc)
  let mStep := mDone.cond (mAcc.comp (PTM2.inr tpCapStEnc natEnc)) mNext
  exact PTM2.loop
    (fun p : tpCapSt => if p.1.1 ≤ p.2.length then p.1.2 * 2 ^ p.1.1 else p.1.2)
    mStep
    (fun p0 q => q.2 = p0.2 ∧
      (if q.1.1 ≤ q.2.length then q.1.2 * 2 ^ q.1.1 else q.1.2) =
        (if p0.1.1 ≤ p0.2.length then p0.1.2 * 2 ^ p0.1.1 else p0.1.2) ∧
      q.1.1 ≤ p0.1.1 ∧
      ((q.1.1 ≤ p0.2.length ∧
        (natEnc q.1.2).length + q.1.1 ≤ (natEnc p0.1.2).length + p0.2.length) ∨
        q = p0))
    (fun _ q => if q.1.1 ≤ q.2.length then q.1.1 else 0)
    (fun _ => ⟨rfl, rfl, le_rfl, Or.inr rfl⟩)
    (fun p0 q ⟨href, hinv, hkle, hcap⟩ => by
      by_cases h0 : q.1.1 = 0 ∨ q.2.length < q.1.1
      · have hdone : (decide (q.1.1 = 0) || decide (q.2.length < q.1.1)) = true := by
          rcases h0 with h | h <;> simp [h]
        simp only [hdone, ↓reduceIte]
        rcases h0 with h | h
        · rw [h] at hinv; simpa using hinv
        · have hnot : ¬ (q.1.1 ≤ q.2.length) := by omega
          rw [ite_eq_right hnot] at hinv; exact hinv
      · have hpos : 1 ≤ q.1.1 := by omega
        have hle : q.1.1 ≤ q.2.length := by omega
        have hdone : (decide (q.1.1 = 0) || decide (q.2.length < q.1.1)) = false := by
          simp [show q.1.1 ≠ 0 by omega, show ¬ (q.2.length < q.1.1) by omega]
        simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        have hle' : q.1.1 - 1 ≤ q.2.length := by omega
        have hmul : 2 * q.1.2 * 2 ^ (q.1.1 - 1) = q.1.2 * 2 ^ q.1.1 := by
          calc 2 * q.1.2 * 2 ^ (q.1.1 - 1) = q.1.2 * (2 ^ (q.1.1 - 1) * 2) := by ring
            _ = q.1.2 * 2 ^ (q.1.1 - 1 + 1) := by rw [← pow_succ]
            _ = q.1.2 * 2 ^ q.1.1 := by rw [Nat.sub_add_cancel hpos]
        have h2a : (natEnc (2 * q.1.2)).length ≤ (natEnc q.1.2).length + 1 := by
          have h := natEnc_length_add_le q.1.2 q.1.2
          have : 2 * q.1.2 = q.1.2 + q.1.2 := by ring
          rw [this]; omega
        have hcap' : (natEnc (2 * q.1.2)).length + (q.1.1 - 1) ≤
            (natEnc p0.1.2).length + p0.2.length := by
          rcases hcap with ⟨_, ha⟩ | rfl
          · omega
          · omega
        refine ⟨⟨href, ?_, by omega, Or.inl ⟨by rw [← href]; omega, hcap'⟩⟩, ?_⟩
        · rw [ite_eq_left hle', hmul]; rwa [ite_eq_left hle] at hinv
        · rw [ite_eq_left hle', ite_eq_left hle]; omega)
    ⟨1, 1, fun p0 => by
      have hlen : 2 * p0.2.length ≤ (boolListBitEnc p0.2).length :=
        listBitEnc_length_ge_two_mul boolBitEnc p0.2
      simp only [tpCapStEnc, pairBitEnc_length, pow_one, one_mul]
      split_ifs <;> omega⟩
    ⟨10, 1, fun p0 q ⟨href, _, hkle, hcap⟩ => by
      have hlen : 2 * p0.2.length ≤ (boolListBitEnc p0.2).length :=
        listBitEnc_length_ge_two_mul boolBitEnc p0.2
      have hkl : (natEnc q.1.1).length ≤ (natEnc p0.1.1).length := natEnc_length_mono hkle
      have hal : (natEnc q.1.2).length ≤ (natEnc p0.1.2).length + p0.2.length := by
        rcases hcap with ⟨_, ha⟩ | rfl <;> omega
      simp only [tpCapStEnc, nat2Enc, pairBitEnc_length, href, pow_one]
      omega⟩
attribute [irreducible] ptmTwoPowCappedLoop

noncomputable def ptmTwoPowCapped :
    PTM2 (pairBitEnc natEnc boolListBitEnc) natEnc (fun p => twoPowCapped p.1 p.2) :=
  (((PTM2.fst natEnc boolListBitEnc).pair
    (PTM2.const (pairBitEnc natEnc boolListBitEnc) natEnc 1)).pair
    (PTM2.snd natEnc boolListBitEnc)).comp ptmTwoPowCappedLoop
  |>.weaken (fun p => by unfold twoPowCapped; split_ifs <;> simp)
attribute [irreducible] ptmTwoPowCapped

private lemma rangeFrom_append (s a b : ℕ) :
    rangeFrom s (a + b) = rangeFrom s a ++ rangeFrom (s + a) b := by
  unfold rangeFrom
  rw [List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro i _; dsimp only [Function.comp_def]; omega

private lemma rangeFrom_four_eq (M' : ℕ) :
    ((rangeFrom 0 M' ++ rangeFrom M' M') ++ (rangeFrom (2 * M') M' ++ rangeFrom (3 * M') M')) =
      List.range (4 * M') := by
  have h01 : rangeFrom 0 M' ++ rangeFrom M' M' = rangeFrom 0 (2 * M') := by
    have := rangeFrom_append 0 M' M'; simpa [two_mul] using this.symm
  have h23 : rangeFrom (2 * M') M' ++ rangeFrom (3 * M') M' = rangeFrom (2 * M') (2 * M') := by
    have h1 := rangeFrom_append (2 * M') M' M'
    have h2 : 2 * M' + M' = 3 * M' := by omega
    rw [h2] at h1; simpa [two_mul] using h1.symm
  have h03 : rangeFrom 0 (2 * M') ++ rangeFrom (2 * M') (2 * M') = rangeFrom 0 (4 * M') := by
    have h1 := rangeFrom_append 0 (2 * M') (2 * M')
    have h2 : 2 * M' + 2 * M' = 4 * M' := by omega
    simpa [h2] using h1.symm
  rw [h01, h23, h03]
  simp [rangeFrom]

/-! ## Section 2: Raw Circuit Mirror & `PTM2` Builder for `sigmaBoxCircuitDesc` -/

private abbrev sigmaBoxHdr := ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))
private abbrev sigmaBoxRawInst := sigmaBoxHdr × List Bool
private abbrev sigmaBoxRawIn := sigmaBoxRawInst × (ℕ × (ℕ × ℕ))

private abbrev sigmaBoxHdrEnc : sigmaBoxHdr → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc)
private abbrev sigmaBoxRawInstEnc : sigmaBoxRawInst → List Bool :=
  pairBitEnc sigmaBoxHdrEnc boolListBitEnc
private abbrev sigmaBoxRawInEnc : sigmaBoxRawIn → List Bool :=
  pairBitEnc sigmaBoxRawInstEnc fftTripleEnc

private def sigmaBoxToRawInst {M₀ : ℕ} (a : SigmaBoxInstance M₀) : sigmaBoxRawInst :=
  (((((a.j, a.U), (a.N, (a.k, a.M'))), (a.ℓ_d, (a.ℓ_m, a.ℓ_n)))), List.replicate a.M' false)

private def rawSigmaBoxStage1 (q : sigmaBoxRawIn) : RawState :=
  let j := q.1.1.1.1.1; let U := q.1.1.1.1.2
  let N := q.1.1.1.2.1; let k := q.1.1.1.2.2.1
  let ℓ_d := q.1.1.2.1; let ℓ_m := q.1.1.2.2.1; let ℓ_n := q.1.1.2.2.2
  let wBus := q.1.2; let M' := wBus.length
  let dBus := rangeFrom 0 M'
  let mBus := rangeFrom (2 * M') M'
  let nBus := rangeFrom (3 * M') M'
  let zeroPad := rangeFrom (6 * M') M'
  let s1 : RawState := (7 * M', [])
  let s2 := rawClampConst s1 zeroPad 0
  let s3 := rawRange s2 nBus 4 U
  let s4 := rawPowerMod s3 j N k nBus q.2
  let s5 := rawRange s4 dBus (twoPowCapped ℓ_d wBus) (twoPowCapped (ℓ_d + 1) wBus - 1)
  let s6 := rawRange s5 mBus (twoPowCapped ℓ_m wBus) (twoPowCapped (ℓ_m + 1) wBus - 1)
  let s7 := rawRange s6 nBus (twoPowCapped ℓ_n wBus) (twoPowCapped (ℓ_n + 1) wBus - 1)
  fftMulFn ((s7, (dBus, (mBus, nBus ++ zeroPad))), q.2)

private def rawSigmaBoxStage2 (q : sigmaBoxRawIn) (s8 : RawState) : RawState :=
  let U := q.1.1.1.1.2
  let wBus := q.1.2; let M' := wBus.length
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let uBus := rangeFrom (4 * M') M'; let vBus := rangeFrom (5 * M') M'
  let s9 := rawRange s8 hBus 1 U
  let s10 := rawOrder true s9 hBus dBus
  let s11 := rawRange s10 uBus 1 U
  let s12 := rawOrder true s11 uBus dBus
  rawOrder true s12 vBus hBus

private def rawSigmaBoxStage3 (q : sigmaBoxRawIn) (s13 : RawState) : RawState :=
  let wBus := q.1.2; let M' := wBus.length
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let uBus := rangeFrom (4 * M') M'; let vBus := rangeFrom (5 * M') M'
  let uhBus := rangeFrom s13.1 (2 * M')
  let s14n := s13.1 + 2 * M'
  let vdBus := rangeFrom s14n (2 * M')
  let s15 : RawState := (s14n + 2 * M', s13.2)
  let s16 := fftMulFn ((s15, (uBus, (hBus, uhBus))), q.2)
  let s17 := fftMulFn ((s16, (vBus, (dBus, vdBus))), q.2)
  rawAffineShiftPos s17 vdBus uhBus 1

private def rawSigmaBoxCircuit (q : sigmaBoxRawIn) : RawCircuit × List ℕ :=
  let wBus := q.1.2; let M' := wBus.length
  let s8 := rawSigmaBoxStage1 q
  let s13 := rawSigmaBoxStage2 q s8
  let s18 := rawSigmaBoxStage3 q s13
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let mBus := rangeFrom (2 * M') M'; let nBus := rangeFrom (3 * M') M'
  (((4 * M', s18.1), s18.2), (dBus ++ hBus) ++ (mBus ++ nBus))

private lemma leastFFTPrimeData_triple_congr {W₁ W₂ : ℕ} (hEq : W₁ = W₂) (h1 : 16 ≤ W₁) (h2 : 16 ≤ W₂) :
    ((leastFFTPrimeData h1).p, ((leastFFTPrimeData h1).ρ.val, (leastFFTPrimeData h1).D_inv.val)) =
      ((leastFFTPrimeData h2).p, ((leastFFTPrimeData h2).ρ.val, (leastFFTPrimeData h2).D_inv.val)) := by
  subst hEq; rfl

private lemma sigmaBoxBus_eq_rangeFrom (M' b : ℕ) :
    sigmaBoxBus M' b = rangeFrom (b * M') M' := rfl

private lemma rawSigmaBoxStage1_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawSigmaBoxStage1 (sigmaBoxToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      stateToRaw (sigmaBoxStage1 a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawSigmaBoxStage1 sigmaBoxStage1; dsimp only [sigmaBoxToRawInst]
  rw [List.length_replicate]
  set M' := a.M'; set s0 := sigmaBoxInitState M'
  have hbd : rangeFrom 0 M' = sigmaBoxBus M' 0 := by simp [sigmaBoxBus, rangeFrom]
  have hbm : rangeFrom (2 * M') M' = sigmaBoxBus M' 2 := rfl
  have hbn : rangeFrom (3 * M') M' = sigmaBoxBus M' 3 := rfl
  have hbz : rangeFrom (6 * M') M' = (s0.allocBus M').1 := rfl
  have hs1r : ((7 * M', []) : RawState) = stateToRaw (s0.allocBus M').2 := by
    change (7 * M', []) = (6 * M' + M', [])
    congr 1; omega
  have htp : ∀ ℓ, ℓ < M' →
      twoPowCapped ℓ (List.replicate M' false) = 2 ^ ℓ ∧
      twoPowCapped (ℓ + 1) (List.replicate M' false) = 2 ^ (ℓ + 1) := fun ℓ hℓ => by
    unfold twoPowCapped; simp [show ℓ ≤ M' by omega, show ℓ + 1 ≤ M' by omega]
  have htd := htp a.ℓ_d a.hℓd_hi
  have htm := htp a.ℓ_m a.hℓm_hi
  have htn := htp a.ℓ_n a.hℓn_hi
  rw [hbd, hbm, hbn, hbz, hs1r, htd.1, htd.2, htm.1, htm.2, htn.1, htn.2]
  set zeroPad := (s0.allocBus M').1; set s1 := (s0.allocBus M').2
  have hz1 : ∀ w ∈ zeroPad, w < s1.nWires := fun w hw => (allocBus_bounds M' s0 w hw).2
  rw [rawClampConst_eq s1 zeroPad hz1 0]
  set s2 := clampConstGadget s1 zeroPad hz1 0
  have hs02 : s0.nWires ≤ s2.nWires := le_trans (Nat.le_add_right _ _) (clampConstGadget_spec s1 zeroPad hz1 0).1.1
  have hn2 : ∀ w ∈ sigmaBoxBus M' 3, w < s2.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) hs02
  rw [rawRange_eq s2 (sigmaBoxBus M' 3) hn2 4 a.U]
  set s3 := rangeGadget s2 (sigmaBoxBus M' 3) hn2 4 a.U
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 _ hn2 4 a.U).1.1
  have hn3 : ∀ w ∈ sigmaBoxBus M' 3, w < s3.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) hs23
  have hpm := rawPowerMod_eq a.j a.hj1 (by have := a.hj30; omega) a.N a.k s3 (sigmaBoxBus M' 3)
    (by rw [sigmaBoxBus_length]; exact hM16) hn3
  dsimp only at hpm
  rw [leastFFTPrimeData_triple_congr (sigmaBoxBus_length M' 3) _ hM16] at hpm
  rw [hpm]
  set s4 := powerModGadget a.j a.hj1 a.N a.k s3 (sigmaBoxBus M' 3) hn3
  have hs04 : s0.nWires ≤ s4.nWires := le_trans hs02 (le_trans hs23 (powerModGadget_nWires_le a.j a.hj1 a.N a.k s3 _ hn3))
  have hd4 : ∀ w ∈ sigmaBoxBus M' 0, w < s4.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs04
  rw [rawRange_eq s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)]
  set s5 := rangeGadget s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs45 : s4.nWires ≤ s5.nWires := (rangeGadget_spec s4 _ hd4 _ _).1.1
  have hm5 : ∀ w ∈ sigmaBoxBus M' 2, w < s5.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) (le_trans hs04 hs45)
  rw [rawRange_eq s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)]
  set s6 := rangeGadget s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hs56 : s5.nWires ≤ s6.nWires := (rangeGadget_spec s5 _ hm5 _ _).1.1
  have hn6 : ∀ w ∈ sigmaBoxBus M' 3, w < s6.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) (le_trans hs04 (le_trans hs45 hs56))
  rw [rawRange_eq s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)]
  set s7 := rangeGadget s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have hs67 : s6.nWires ≤ s7.nWires := (rangeGadget_spec s6 _ hn6 _ _).1.1
  have hs07 : s0.nWires ≤ s7.nWires := le_trans hs04 (le_trans hs45 (le_trans hs56 hs67))
  have hs17 : s1.nWires ≤ s7.nWires := le_trans (clampConstGadget_spec s1 zeroPad hz1 0).1.1
    (le_trans hs23 (le_trans (powerModGadget_nWires_le a.j a.hj1 a.N a.k s3 _ hn3) (le_trans hs45 (le_trans hs56 hs67))))
  have hmul := fftMulFn_eq_mulGadget s7 (sigmaBoxBus M' 0) (sigmaBoxBus M' 2) (sigmaBoxBus M' 3 ++ zeroPad)
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length])
    (by simp [zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs07)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) hs07)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w h1) hs07
      · exact lt_of_lt_of_le (hz1 w h2) hs17)
  dsimp only at hmul
  rw [leastFFTPrimeData_triple_congr (sigmaBoxBus_length M' 0) _ hM16] at hmul
  exact hmul

private lemma rawSigmaBoxStage2_eq {M₀ : ℕ} (a : SigmaBoxInstance M₀) (fft : ℕ × (ℕ × ℕ)) :
    rawSigmaBoxStage2 (sigmaBoxToRawInst a, fft) (stateToRaw (sigmaBoxStage1 a)) =
      stateToRaw (sigmaBoxStage2 a) := by
  unfold rawSigmaBoxStage2 sigmaBoxStage2; dsimp only [sigmaBoxToRawInst]
  rw [List.length_replicate]
  set M' := a.M'; set s8 := sigmaBoxStage1 a
  have hs08 : (sigmaBoxInitState M').nWires ≤ s8.nWires := sigmaBoxStage1_nWires_le a
  have hbd : rangeFrom 0 M' = sigmaBoxBus M' 0 := by simp [sigmaBoxBus, rangeFrom]
  have hbh : rangeFrom M' M' = sigmaBoxBus M' 1 := by simp [sigmaBoxBus, rangeFrom]
  have hbu : rangeFrom (4 * M') M' = sigmaBoxBus M' 4 := rfl
  have hbv : rangeFrom (5 * M') M' = sigmaBoxBus M' 5 := rfl
  rw [hbd, hbh, hbu, hbv]
  have hh8 : ∀ w ∈ sigmaBoxBus M' 1, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs08
  rw [rawRange_eq s8 (sigmaBoxBus M' 1) hh8 1 a.U]
  set s9 := rangeGadget s8 (sigmaBoxBus M' 1) hh8 1 a.U
  have hs89 : s8.nWires ≤ s9.nWires := (rangeGadget_spec s8 _ hh8 1 a.U).1.1
  have hh9 : ∀ w ∈ sigmaBoxBus M' 1, w < s9.nWires := fun w hw => lt_of_lt_of_le (hh8 w hw) hs89
  have hd9 : ∀ w ∈ sigmaBoxBus M' 0, w < s9.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs08 hs89)
  rw [rawOrder_eq true s9 (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9]
  set s10 := ltGadget s9 (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9
  have hs910 : s9.nWires ≤ s10.nWires := (orderGadget_spec true s9 _ _ _ hh9 hd9).1.1
  have hu10 : ∀ w ∈ sigmaBoxBus M' 4, w < s10.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) (le_trans hs08 (le_trans hs89 hs910))
  rw [rawRange_eq s10 (sigmaBoxBus M' 4) hu10 1 a.U]
  set s11 := rangeGadget s10 (sigmaBoxBus M' 4) hu10 1 a.U
  have hs1011 : s10.nWires ≤ s11.nWires := (rangeGadget_spec s10 _ hu10 1 a.U).1.1
  have hu11 : ∀ w ∈ sigmaBoxBus M' 4, w < s11.nWires := fun w hw => lt_of_lt_of_le (hu10 w hw) hs1011
  have hd11 : ∀ w ∈ sigmaBoxBus M' 0, w < s11.nWires := fun w hw => lt_of_lt_of_le (hd9 w hw) (le_trans hs910 hs1011)
  rw [rawOrder_eq true s11 (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11]
  set s12 := ltGadget s11 (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11
  have hs1112 : s11.nWires ≤ s12.nWires := (orderGadget_spec true s11 _ _ _ hu11 hd11).1.1
  have hv12 : ∀ w ∈ sigmaBoxBus M' 5, w < s12.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs08 (le_trans hs89 (le_trans hs910 (le_trans hs1011 hs1112))))
  have hh12 : ∀ w ∈ sigmaBoxBus M' 1, w < s12.nWires := fun w hw => lt_of_lt_of_le (hh9 w hw) (le_trans hs910 (le_trans hs1011 hs1112))
  exact rawOrder_eq true s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12

private lemma rawSigmaBoxStage3_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawSigmaBoxStage3 (sigmaBoxToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) (stateToRaw (sigmaBoxStage2 a)) =
      stateToRaw (sigmaBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawSigmaBoxStage3 sigmaBoxCircuitState; dsimp only [sigmaBoxToRawInst]
  rw [List.length_replicate]
  set M' := a.M'; set s13 := sigmaBoxStage2 a
  have hs013 : (sigmaBoxInitState M').nWires ≤ s13.nWires := le_trans (sigmaBoxStage1_nWires_le a) (sigmaBoxStage2_nWires_le a)
  have hbd : rangeFrom 0 M' = sigmaBoxBus M' 0 := by simp [sigmaBoxBus, rangeFrom]
  have hbh : rangeFrom M' M' = sigmaBoxBus M' 1 := by simp [sigmaBoxBus, rangeFrom]
  have hbu : rangeFrom (4 * M') M' = sigmaBoxBus M' 4 := rfl
  have hbv : rangeFrom (5 * M') M' = sigmaBoxBus M' 5 := rfl
  set uhBus := (s13.allocBus (2 * M')).1; set s14 := (s13.allocBus (2 * M')).2
  set vdBus := (s14.allocBus (2 * M')).1; set s15 := (s14.allocBus (2 * M')).2
  have huh_eq : rangeFrom (stateToRaw s13).1 (2 * M') = uhBus := rfl
  have hvd_eq : rangeFrom ((stateToRaw s13).1 + 2 * M') (2 * M') = vdBus := rfl
  have hs15r : (((stateToRaw s13).1 + 2 * M' + 2 * M', (stateToRaw s13).2) : RawState) = stateToRaw s15 := rfl
  rw [hbd, hbh, hbu, hbv, huh_eq, hvd_eq, hs15r]
  have hs015 : (sigmaBoxInitState M').nWires ≤ s15.nWires := le_trans hs013 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh15 : ∀ w ∈ uhBus, w < s15.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s13 w hw).2 (Nat.le_add_right _ _)
  have hvd15 : ∀ w ∈ vdBus, w < s15.nWires := fun w hw => (allocBus_bounds (2 * M') s14 w hw).2
  have hm1 := fftMulFn_eq_mulGadget s15 (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length]) (by simp [uhBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) hs015)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs015) huh15
  dsimp only at hm1
  rw [leastFFTPrimeData_triple_congr (sigmaBoxBus_length M' 4) _ hM16] at hm1
  rw [hm1]
  set s16 := mulGadget s15 (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus _ _ _ _ _
  have hs1516 : s15.nWires ≤ s16.nWires := mulGadget_nWires_le s15 _ _ uhBus _ _ _ _ _
  have hm2 := fftMulFn_eq_mulGadget s16 (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length]) (by simp [vdBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs015 hs1516))
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs015 hs1516))
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) hs1516)
  dsimp only at hm2
  rw [leastFFTPrimeData_triple_congr (sigmaBoxBus_length M' 5) _ hM16] at hm2
  rw [hm2]
  set s17 := mulGadget s16 (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus _ _ _ _ _
  have hs1617 : s16.nWires ≤ s17.nWires := mulGadget_nWires_le s16 _ _ vdBus _ _ _ _ _
  exact rawAffineShiftPos_eq s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans hs1516 hs1617))
    (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans hs1516 hs1617)) 1

private lemma rawSigmaBoxCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawSigmaBoxCircuit (sigmaBoxToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      (circuitDescToRaw (sigmaBoxCircuitDesc a), sigmaBoxDesignatedWires a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawSigmaBoxCircuit; dsimp only
  rw [rawSigmaBoxStage1_eq hM₀ a, rawSigmaBoxStage2_eq a _, rawSigmaBoxStage3_eq hM₀ a]
  dsimp only [sigmaBoxToRawInst]
  rw [List.length_replicate, rangeFrom_four_eq a.M']
  rfl

/-! ### Stage-by-Stage `PTM2` Builders -/

private noncomputable def ptmSigmaBoxStage1 : PTM2 sigmaBoxRawInEnc rawStateEnc rawSigmaBoxStage1 := by
  let mInst := PTM2.fst sigmaBoxRawInstEnc fftTripleEnc
  let mFft := PTM2.snd sigmaBoxRawInstEnc fftTripleEnc
  let mHdr := mInst.comp (PTM2.fst sigmaBoxHdrEnc boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd sigmaBoxHdrEnc boolListBitEnc)
  let mMain := mHdr.comp (PTM2.fst (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))
  let mEll := mHdr.comp (PTM2.snd (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))
  let mJU := mMain.comp (PTM2.fst nat2Enc (pairBitEnc natEnc nat2Enc))
  let mNKM := mMain.comp (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))
  let mJ := mJU.comp (PTM2.fst natEnc natEnc)
  let mU := mJU.comp (PTM2.snd natEnc natEnc)
  let mN := mNKM.comp (PTM2.fst natEnc nat2Enc)
  let mK := (mNKM.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLd := mEll.comp (PTM2.fst natEnc nat2Enc)
  let mLm := (mEll.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLn := (mEll.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m3M := (m2M.pair mM).comp PTM2.natAdd
  let m6M := m3M.comp PTM2.natShiftL1
  let m7M := (m6M.pair mM).comp PTM2.natAdd
  let mDBus := ((PTM2.const sigmaBoxRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mMBus := (m2M.pair mWBus).comp ptmRangeFromBool
  let mNBus := (m3M.pair mWBus).comp ptmRangeFromBool
  let mZeroPad := (m6M.pair mWBus).comp ptmRangeFromBool
  let mS1 := m7M.pair (PTM2.listNil sigmaBoxRawInEnc rawGateEnc)
  let mS2 := (mS1.pair (mZeroPad.pair (PTM2.const sigmaBoxRawInEnc natEnc 0))).comp ptmClampConst
  let mS3 := (mS2.pair (mNBus.pair ((PTM2.const sigmaBoxRawInEnc natEnc 4).pair mU))).comp ptmRange
  let mS4 := ((mS3.pair ((mJ.pair (mN.pair mK)).pair mNBus)).pair mFft).comp ptmPowerMod
  let mLoD := (mLd.pair mWBus).comp ptmTwoPowCapped
  let mHiD := (((mLd.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS5 := (mS4.pair (mDBus.pair (mLoD.pair mHiD))).comp ptmRange
  let mLoM := (mLm.pair mWBus).comp ptmTwoPowCapped
  let mHiM := (((mLm.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS6 := (mS5.pair (mMBus.pair (mLoM.pair mHiM))).comp ptmRange
  let mLoN := (mLn.pair mWBus).comp ptmTwoPowCapped
  let mHiN := (((mLn.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS7 := (mS6.pair (mNBus.pair (mLoN.pair mHiN))).comp ptmRange
  let mNZ := (mNBus.pair mZeroPad).comp (PTM2.listAppend natEnc 0)
  let mS8 := ((mS7.pair (mDBus.pair (mMBus.pair mNZ))).pair mFft).comp ptmFftMul
  exact mS8.weaken (fun q => by
    unfold rawSigmaBoxStage1; dsimp only
    have h3 : 3 * q.1.2.length = 2 * q.1.2.length + q.1.2.length := by ring
    have h6 : 6 * q.1.2.length = 2 * (2 * q.1.2.length + q.1.2.length) := by ring
    have h7 : 7 * q.1.2.length = 2 * (2 * q.1.2.length + q.1.2.length) + q.1.2.length := by ring
    simp only [rangeFrom, h3, h6, h7])
attribute [irreducible] ptmSigmaBoxStage1

private noncomputable def ptmSigmaBoxStage2 :
    PTM2 (pairBitEnc sigmaBoxRawInEnc rawStateEnc) rawStateEnc
      (fun p => rawSigmaBoxStage2 p.1 p.2) := by
  let inE := pairBitEnc sigmaBoxRawInEnc rawStateEnc
  let mQ := PTM2.fst sigmaBoxRawInEnc rawStateEnc
  let mS8 := PTM2.snd sigmaBoxRawInEnc rawStateEnc
  let mInst := mQ.comp (PTM2.fst sigmaBoxRawInstEnc fftTripleEnc)
  let mHdr := mInst.comp (PTM2.fst sigmaBoxHdrEnc boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd sigmaBoxHdrEnc boolListBitEnc)
  let mU := ((mHdr.comp (PTM2.fst (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))).comp
    (PTM2.fst nat2Enc (pairBitEnc natEnc nat2Enc))).comp (PTM2.snd natEnc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m4M := (mM.comp PTM2.natShiftL1).comp PTM2.natShiftL1
  let m5M := (m4M.pair mM).comp PTM2.natAdd
  let mDBus := ((PTM2.const inE natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mUBus := (m4M.pair mWBus).comp ptmRangeFromBool
  let mVBus := (m5M.pair mWBus).comp ptmRangeFromBool
  let mS9 := (mS8.pair (mHBus.pair ((PTM2.const inE natEnc 1).pair mU))).comp ptmRange
  let mS10 := ((PTM2.const inE boolBitEnc true).pair (mS9.pair (mHBus.pair mDBus))).comp ptmOrder
  let mS11 := (mS10.pair (mUBus.pair ((PTM2.const inE natEnc 1).pair mU))).comp ptmRange
  let mS12 := ((PTM2.const inE boolBitEnc true).pair (mS11.pair (mUBus.pair mDBus))).comp ptmOrder
  let mS13 := ((PTM2.const inE boolBitEnc true).pair (mS12.pair (mVBus.pair mHBus))).comp ptmOrder
  exact mS13.weaken (fun p => by
    unfold rawSigmaBoxStage2; dsimp only
    have h4 : 4 * p.1.1.2.length = 2 * (2 * p.1.1.2.length) := by ring
    have h5 : 5 * p.1.1.2.length = 2 * (2 * p.1.1.2.length) + p.1.1.2.length := by ring
    simp only [rangeFrom, h4, h5])
attribute [irreducible] ptmSigmaBoxStage2

private noncomputable def ptmSigmaBoxStage3 :
    PTM2 (pairBitEnc sigmaBoxRawInEnc rawStateEnc) rawStateEnc
      (fun p => rawSigmaBoxStage3 p.1 p.2) := by
  let inE := pairBitEnc sigmaBoxRawInEnc rawStateEnc
  let mQ := PTM2.fst sigmaBoxRawInEnc rawStateEnc
  let mS13 := PTM2.snd sigmaBoxRawInEnc rawStateEnc
  let mInst := mQ.comp (PTM2.fst sigmaBoxRawInstEnc fftTripleEnc)
  let mFft := mQ.comp (PTM2.snd sigmaBoxRawInstEnc fftTripleEnc)
  let mWBus := mInst.comp (PTM2.snd sigmaBoxHdrEnc boolListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m4M := m2M.comp PTM2.natShiftL1
  let m5M := (m4M.pair mM).comp PTM2.natAdd
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mDBus := ((PTM2.const inE natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mUBus := (m4M.pair mWBus).comp ptmRangeFromBool
  let mVBus := (m5M.pair mWBus).comp ptmRangeFromBool
  let mNW13 := mS13.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs13 := mS13.comp (PTM2.snd natEnc rawGateListEnc)
  let mUhBus := (mNW13.pair mWBus2).comp ptmRangeFromBool
  let mNW14 := (mNW13.pair m2M).comp PTM2.natAdd
  let mVdBus := (mNW14.pair mWBus2).comp ptmRangeFromBool
  let mNW15 := (mNW14.pair m2M).comp PTM2.natAdd
  let mS15 := mNW15.pair mGs13
  let mS16 := ((mS15.pair (mUBus.pair (mHBus.pair mUhBus))).pair mFft).comp ptmFftMul
  let mS17 := ((mS16.pair (mVBus.pair (mDBus.pair mVdBus))).pair mFft).comp ptmFftMul
  let mS18 := (mS17.pair ((mVdBus.pair mUhBus).pair (PTM2.const inE natEnc 1))).comp ptmAffineShiftPos
  exact mS18.weaken (fun p => by
    unfold rawSigmaBoxStage3; dsimp only
    have h4 : 4 * p.1.1.2.length = 2 * (2 * p.1.1.2.length) := by ring
    have h5 : 5 * p.1.1.2.length = 2 * (2 * p.1.1.2.length) + p.1.1.2.length := by ring
    have hlen2 : (p.1.1.2 ++ p.1.1.2).length = 2 * p.1.1.2.length := by rw [List.length_append]; ring
    simp only [rangeFrom, h4, h5, hlen2])
attribute [irreducible] ptmSigmaBoxStage3

private noncomputable def ptmSigmaBoxCircuitRaw :
    PTM2 sigmaBoxRawInEnc (pairBitEnc rawCircuitEnc natListBitEnc) rawSigmaBoxCircuit := by
  let mInst := PTM2.fst sigmaBoxRawInstEnc fftTripleEnc
  let mWBus := mInst.comp (PTM2.snd sigmaBoxHdrEnc boolListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m3M := (m2M.pair mM).comp PTM2.natAdd
  let m4M := m2M.comp PTM2.natShiftL1
  let mS8 := ptmSigmaBoxStage1
  let mS13 := ((PTM2.id sigmaBoxRawInEnc).pair mS8).comp ptmSigmaBoxStage2
  let mS18 := ((PTM2.id sigmaBoxRawInEnc).pair mS13).comp ptmSigmaBoxStage3
  let mCirc := ((m4M.pair (mS18.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS18.comp (PTM2.snd natEnc rawGateListEnc)))
  let mDBus := ((PTM2.const sigmaBoxRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mMBus := (m2M.pair mWBus).comp ptmRangeFromBool
  let mNBus := (m3M.pair mWBus).comp ptmRangeFromBool
  let mDH := (mDBus.pair mHBus).comp (PTM2.listAppend natEnc 0)
  let mMN := (mMBus.pair mNBus).comp (PTM2.listAppend natEnc 0)
  let mDes := (mDH.pair mMN).comp (PTM2.listAppend natEnc 0)
  exact (mCirc.pair mDes).weaken (fun q => by
    unfold rawSigmaBoxCircuit; dsimp only
    have h3 : 3 * q.1.2.length = 2 * q.1.2.length + q.1.2.length := by ring
    have h4 : 4 * q.1.2.length = 2 * (2 * q.1.2.length) := by ring
    simp only [rangeFrom, id_eq, h3, h4])
attribute [irreducible] ptmSigmaBoxCircuitRaw

/-! ## Section 3: Full `FinTM2` Builder (`tmBuildSigmaBoxCircuit`) & Lemma 9 Step 3 Summary -/

private noncomputable def ptmSigmaGetM : PTM2 sigmaBoxRawInstEnc natEnc (fun p => p.1.1.2.2.2) :=
  ((((PTM2.fst sigmaBoxHdrEnc boolListBitEnc).comp
    (PTM2.fst (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))).comp
    (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))).comp
    (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
attribute [irreducible] ptmSigmaGetM

private abbrev nat4BitEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

private noncomputable def ptmSigmaDropOmega :
    PTM2 nat4BitEnc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmSigmaDropOmega

private noncomputable def tmSigmaAttachFFT :
    TM2Spec sigmaBoxRawInstEnc sigmaBoxRawInEnc
      (fun p => let t := findFFTPrimeTuple p.1.1.2.2.2; (p, (t.1.1, (t.1.2, t.2.1)))) :=
  TM2Spec.pair (TM2Spec.id sigmaBoxRawInstEnc)
    (TM2Spec.comp (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime) ptmSigmaDropOmega.spec)
attribute [irreducible] tmSigmaAttachFFT

private lemma rawSigmaBoxCircuit_enc_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    pairBitEnc rawCircuitEnc natListBitEnc
      (rawSigmaBoxCircuit (let t := findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2;
        (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1))))) =
    pairBitEnc circuitDescEnc natListBitEnc (sigmaBoxCircuitDesc a, sigmaBoxDesignatedWires a) := by
  have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
  have hraw : rawSigmaBoxCircuit (let t := findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2;
      (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))) =
      (circuitDescToRaw (sigmaBoxCircuitDesc a), sigmaBoxDesignatedWires a) := by
    dsimp only [sigmaBoxToRawInst]
    rw [hspec.1, hspec.2.1, hspec.2.2.1]
    exact rawSigmaBoxCircuit_eq hM₀ a
  rw [hraw]; rfl

/-- Constructive `FinTM2` circuit builder for Paper Lemma 9, Step 3 (`sigmaBoxCircuitDesc`):
computes the Lemma 3 FFT prime triple via `tmFindFFTPrime` and emits
`(sigmaBoxCircuitDesc a, sigmaBoxDesignatedWires a)`. -/
noncomputable def tmBuildSigmaBoxCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eSigmaBoxInst (M₀ := M₀)) (pairBitEnc circuitDescEnc natListBitEnc)
      (fun a => (sigmaBoxCircuitDesc a, sigmaBoxDesignatedWires a)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmSigmaAttachFFT sigmaBoxToRawInst (fun _ => rfl)) ptmSigmaBoxCircuitRaw.spec)
    (fun a => (sigmaBoxCircuitDesc a, sigmaBoxDesignatedWires a))
    (rawSigmaBoxCircuit_enc_eq hM₀)
attribute [irreducible] tmBuildSigmaBoxCircuit

/-- Polynomial time & space bound for `tmBuildSigmaBoxCircuit` under `UnconditionalLinnik5`. -/
theorem tmBuildSigmaBoxCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : SigmaBoxInstance M₀,
      (tmBuildSigmaBoxCircuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildSigmaBoxCircuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨Cg, dg, hGet⟩ := ptmSigmaGetM.poly
  obtain ⟨Cd, dd, hDrp⟩ := ptmSigmaDropOmega.poly
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cr, dr, hRaw⟩ := ptmSigmaBoxCircuitRaw.poly
  let D0 := max (max dg dd) (max df dr) + 1
  let B0 := 400 * (Cf + 100)
  let D := (df + 1) * (D0 + 1) + D0 + 2
  let K0 := 10000 * (Cg + Cd + Cf + Cr + 100)
  refine ⟨K0 * B0 ^ (D0 + 1), D, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ a.M' := by omega
  have hIn := eSigmaBoxInst_len_bounds hM₀ a
  have hFt := hFft a.M' hM16
  set t := findFFTPrimeTuple a.M'
  set B := B0 ^ (D0 + 1) * a.M' ^ D
  have hB0_1 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hMpow : ∀ k, k ≤ D → a.M' ^ k ≤ a.M' ^ D := fun k hk => Nat.pow_le_pow_right hM1 hk
  have hScale : ∀ x k, x ≤ B0 * a.M' ^ (df + 1) → k ≤ D0 → x ^ k ≤ B := fun x k hx hk => by
    have h1 := Nat.pow_le_pow_left hx k
    rw [mul_pow, ← pow_mul] at h1
    have h2 : B0 ^ k ≤ B0 ^ (D0 + 1) := Nat.pow_le_pow_right hB0_1 (by omega)
    have h3 : a.M' ^ ((df + 1) * k) ≤ a.M' ^ D :=
      hMpow _ (by
        have : (df + 1) * k ≤ (df + 1) * (D0 + 1) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [D]; omega)
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  have hM_le_B : a.M' ≤ B := by
    have h1 : a.M' ≤ B0 * a.M' ^ (df + 1) := by
      have : a.M' ≤ a.M' ^ (df + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
      exact le_trans this (Nat.le_mul_of_pos_left _ hB0_1)
    simpa [pow_one] using hScale a.M' 1 h1 (by dsimp only [D0]; omega)
  have h1B : 1 ≤ B := le_trans hM1 hM_le_B
  have hIn_le : (eSigmaBoxInst a).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    dsimp only [B0]; nlinarith only [hIn.2, h1, h2]
  have hInB : (eSigmaBoxInst a).length ≤ B := by
    have := hScale ((eSigmaBoxInst a).length + 1) 1 hIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hFftOut : (nat4BitEnc t).length ≤ Cf * a.M' ^ df :=
    le_trans (tm2Spec_output_length_le_spaceOf tmFindFFTPrime a.M') hFt.2
  have hFftOut_le : (nat4BitEnc t).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h3 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h1
    dsimp only [B0]; nlinarith only [hFftOut, h2, h3]
  have hFftOutB : (nat4BitEnc t).length ≤ B := by
    have := hScale ((nat4BitEnc t).length + 1) 1 hFftOut_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hDropLen : (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length ≤ 2 * (nat4BitEnc t).length + 10 := by
    simp only [fftTripleEnc, nat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hRawIn_le : (sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1 ≤
      B0 * a.M' ^ (df + 1) := by
    have hL : (sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length =
        2 * (eSigmaBoxInst a).length + 2 + (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length :=
      pairBitEnc_length sigmaBoxRawInstEnc fftTripleEnc _
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h3 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h4 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h2
    dsimp only [B0]; nlinarith only [hL, hIn.2, hDropLen, hFftOut, h1, h3, h4]
  have hRawInB : (sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length ≤ B := by
    have := hScale ((sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) 1 hRawIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hGetTS : ptmSigmaGetM.spec.timeOf (sigmaBoxToRawInst a) ≤ Cg * B ∧
      ptmSigmaGetM.spec.spaceOf (sigmaBoxToRawInst a) ≤ Cg * B := by
    have hc := hGet (sigmaBoxToRawInst a)
    have hp := hScale ((sigmaBoxRawInstEnc (sigmaBoxToRawInst a)).length + 1) dg hIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cg hp), le_trans hc.2 (Nat.mul_le_mul_left Cg hp)⟩
  have hFtTS : tmFindFFTPrime.timeOf a.M' ≤ Cf * B ∧ tmFindFFTPrime.spaceOf a.M' ≤ Cf * B := by
    have hp : a.M' ^ df ≤ B :=
      le_trans (hMpow df (by dsimp only [D, D0]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB0_1))
    exact ⟨le_trans hFt.1 (Nat.mul_le_mul_left Cf hp), le_trans hFt.2 (Nat.mul_le_mul_left Cf hp)⟩
  have hDrpTS : ptmSigmaDropOmega.spec.timeOf t ≤ Cd * B ∧ ptmSigmaDropOmega.spec.spaceOf t ≤ Cd * B := by
    have hc := hDrp t
    have hp := hScale ((nat4BitEnc t).length + 1) dd hFftOut_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cd hp), le_trans hc.2 (Nat.mul_le_mul_left Cd hp)⟩
  have hRawTS : ptmSigmaBoxCircuitRaw.spec.timeOf (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B ∧
      ptmSigmaBoxCircuitRaw.spec.spaceOf (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B := by
    have hc := hRaw (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))
    have hp := hScale ((sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) dr hRawIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cr hp), le_trans hc.2 (Nat.mul_le_mul_left Cr hp)⟩
  have hRawOutB : (pairBitEnc rawCircuitEnc natListBitEnc
      (rawSigmaBoxCircuit (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length ≤ Cr * B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmSigmaBoxCircuitRaw.spec _) hRawTS.2
  have hM'_L : (natEnc a.M').length ≤ B := le_trans (natEnc_length_le_self a.M') hM_le_B
  have hInstLen : (sigmaBoxRawInstEnc (sigmaBoxToRawInst a)).length = (eSigmaBoxInst a).length := rfl
  have hK0B : K0 * B0 ^ (D0 + 1) * a.M' ^ D =
      10000 * (Cg * B) + 10000 * (Cd * B) + 10000 * (Cf * B) + 10000 * (Cr * B) + 1000000 * B := by
    dsimp only [K0, B]; ring
  unfold tmBuildSigmaBoxCircuit; dsimp only
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, hK0B]
  have hStep1 : (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime).timeOf (sigmaBoxToRawInst a) ≤
      4 * (Cg * B) + 4 * (Cf * B) + 200 * B ∧
      (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime).spaceOf (sigmaBoxToRawInst a) ≤
      Cg * B + Cf * B + 100 * B := by
    have hc := ArithSubroutines.comp_ts ptmSigmaGetM.spec tmFindFFTPrime (sigmaBoxToRawInst a) hGetTS hFtTS
    have hftEq : (BTNEngine.nat4Enc (findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2)).length = (nat4BitEnc t).length := rfl
    have hmEq : (natEnc (sigmaBoxToRawInst a).1.1.2.2.2).length = (natEnc a.M').length := rfl
    rw [hInstLen, hftEq, hmEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hStep2 : (TM2Spec.comp (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime) ptmSigmaDropOmega.spec).timeOf (sigmaBoxToRawInst a) ≤
      16 * (Cg * B) + 16 * (Cf * B) + 4 * (Cd * B) + 1000 * B ∧
      (TM2Spec.comp (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime) ptmSigmaDropOmega.spec).spaceOf (sigmaBoxToRawInst a) ≤
      Cg * B + Cf * B + Cd * B + 400 * B := by
    have hc := ArithSubroutines.comp_ts (TM2Spec.comp ptmSigmaGetM.spec tmFindFFTPrime) ptmSigmaDropOmega.spec (sigmaBoxToRawInst a) hStep1 hDrpTS
    rw [hInstLen] at hc
    have hftEq : (nat4BitEnc (findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2)).length = (nat4BitEnc t).length := rfl
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).1.1,
        ((findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).1.2, (findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    rw [hftEq, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hAttach : (tmComap tmSigmaAttachFFT sigmaBoxToRawInst (fun _ => rfl)).timeOf a ≤
      64 * (Cg * B) + 64 * (Cf * B) + 16 * (Cd * B) + 5000 * B ∧
      (tmComap tmSigmaAttachFFT sigmaBoxToRawInst (fun _ => rfl)).spaceOf a ≤
      Cg * B + Cf * B + Cd * B + 1000 * B := by
    rw [tmComap_timeOf, tmComap_spaceOf]
    unfold tmSigmaAttachFFT
    have hc := ArithSubroutines.pair_ts (TM2Spec.id sigmaBoxRawInstEnc) _ (sigmaBoxToRawInst a) ⟨le_rfl, le_rfl⟩ hStep2
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).1.1,
        ((findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).1.2, (findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, hInstLen, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hFinal := ArithSubroutines.comp_ts (tmComap tmSigmaAttachFFT sigmaBoxToRawInst (fun _ => rfl)) ptmSigmaBoxCircuitRaw.spec a hAttach hRawTS
  have hRawInEq : (sigmaBoxRawInEnc (let t' := findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2; (sigmaBoxToRawInst a, (t'.1.1, (t'.1.2, t'.2.1))))).length =
      (sigmaBoxRawInEnc (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length := rfl
  have hRawOutEq : (pairBitEnc rawCircuitEnc natListBitEnc (rawSigmaBoxCircuit (let t' := findFFTPrimeTuple (sigmaBoxToRawInst a).1.1.2.2.2; (sigmaBoxToRawInst a, (t'.1.1, (t'.1.2, t'.2.1)))))).length =
      (pairBitEnc rawCircuitEnc natListBitEnc (rawSigmaBoxCircuit (sigmaBoxToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length := rfl
  rw [hRawInEq, hRawOutEq] at hFinal
  exact ⟨hFinal.1.trans (by omega), hFinal.2.trans (by omega)⟩

/-- **Paper Lemma 9, Step 3 (`lem:btn-pi` for dyadic `Σ`-boxes)**:
Under `Model.UnconditionalLinnik5`, there exist `M₀ ≥ 16`, `C_edge ≥ 1`, and a polynomial-time,
polynomial-space `FinTM2` builder `tmBuildSigmaBoxCircuit` emitting `(sigmaBoxCircuitDesc a,
sigmaBoxDesignatedWires a)` such that for every `a : SigmaBoxInstance M₀`:
- every wire is used (`AllWiresUsed`);
- `edgeCount ≤ C_edge * M'`, `normalizeFanout.edgeCount ≤ 3 * C_edge * M'`, and
  `normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈(M')^(9/10)⌉₊`;
- the satisfying assignments and designated-wire support `D ⊆ {0,1}^{4M'}` are in exact bijection
  with `sigmaBoxWitnesses a`, with `|D| ≤ 2^(3 * M')` and exact contraction
  `evalWireSum.val = |sigmaBoxWitnesses a|`. -/
theorem sigmaBoxCircuit_summary (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge C_b d_b : ℕ) (hM₀ : 16 ≤ M₀), 1 ≤ C_edge ∧
      ∀ a : SigmaBoxInstance M₀,
        (sigmaBoxCircuitDesc a).AllWiresUsed ∧
        (sigmaBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (sigmaBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (sigmaBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          Nat.ceil ((a.M' : ℝ) ^ ((9 : ℝ) / 10)) ∧
        (sigmaBoxCircuitDesc a).P = 4 * a.M' ∧
        (sigmaBoxSatisfying a).card = (sigmaBoxWitnesses a).card ∧
        (sigmaBoxDesignSupport hL a).card = (sigmaBoxWitnesses a).card ∧
        (sigmaBoxDesignSupport hL a).card ≤ 2 ^ (3 * a.M') ∧
        (sigmaBoxCircuitDesc a).evalWireSum.val = (sigmaBoxWitnesses a).card ∧
        (tmBuildSigmaBoxCircuit hM₀).timeOf a ≤ C_b * a.M' ^ d_b ∧
        (tmBuildSigmaBoxCircuit hM₀).spaceOf a ≤ C_b * a.M' ^ d_b := by
  obtain ⟨M₀, C_edge, hM₀, hCe, hBnd⟩ := sigmaBoxCircuitDesc_bounds hL
  obtain ⟨C_b, d_b, hPoly⟩ := tmBuildSigmaBoxCircuit_poly hL hM₀
  refine ⟨M₀, C_edge, C_b, d_b, hM₀, hCe, fun a => ?_⟩
  have hb := hBnd a
  have hbij := sigmaBox_bijection_and_support_card hL hM₀ a
  have hp := hPoly a
  exact ⟨sigmaBoxCircuitDesc_allWiresUsed hM₀ a, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2, hp.1, hp.2⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
