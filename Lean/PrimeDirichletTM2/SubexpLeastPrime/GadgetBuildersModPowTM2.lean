import PrimeDirichletTM2.BTNMath.ModPowerGadget
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftTM2
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersModPowGood

/-!
# Modular Powering `PTM2` Gadget Builders (`GadgetBuildersModPowTM2`)

Exact `PTM2` raw-circuit mirrors for Paper Lemma 4(b):
- `rawModReduce` / `ptmModReduce`
- `rawMulMod` / `ptmMulMod`
- `rawPowerModDepth` / `ptmPowerModDepth` (unrolled 6 levels, exact for `1 ≤ j < 64`)
- `rawPowerMod` / `ptmPowerMod` and `rawPowerMod_eq`
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

abbrev fftTripleEnc : ℕ × (ℕ × ℕ) → List Bool := pairBitEnc natEnc nat2Enc

private lemma leastFFTPrimeData_triple_eq {W₁ W₂ : ℕ} (h1 : 16 ≤ W₁) (h2 : 16 ≤ W₂) (heq : W₁ = W₂) :
    ((leastFFTPrimeData h1).p, ((leastFFTPrimeData h1).ρ.val, (leastFFTPrimeData h1).D_inv.val)) =
    ((leastFFTPrimeData h2).p, ((leastFFTPrimeData h2).ρ.val, (leastFFTPrimeData h2).D_inv.val)) := by
  cases heq; rfl

/-! ## Section 1: `rawModReduce` & `ptmModReduce` -/

def rawModReduce (s : RawState) (N : ℕ) (ys rs : List ℕ) (fft : ℕ × (ℕ × ℕ)) : RawState :=
  let W := ys.length
  let nBus := (List.range W).map (fun i => s.1 + i)
  let s1 : RawState := (s.1 + W, s.2)
  let s2 := rawClampConst s1 nBus N
  let qBus := (List.range W).map (fun i => s2.1 + i)
  let s3 : RawState := (s2.1 + W, s2.2)
  let qnBus := (List.range (ys ++ ys).length).map (fun i => s3.1 + i)
  let s4 : RawState := (s3.1 + (ys ++ ys).length, s3.2)
  let z1 := (List.range W).map (fun i => s4.1 + i)
  let s5 : RawState := (s4.1 + W, s4.2)
  let s6 := rawClampConst s5 z1 0
  let z2 := (List.range W).map (fun i => s6.1 + i)
  let s7 : RawState := (s6.1 + W, s6.2)
  let s8 := rawClampConst s7 z2 0
  let s9 := fftMulFn ((s8, (qBus, (nBus, qnBus))), fft)
  let s10 := rawAdd s9 qnBus (rs ++ z1) (ys ++ z2)
  rawOrder true s10 rs nBus

lemma rawModReduce_eq (N : ℕ) (s : CircuitState) (ys rs : List ℕ)
    (hW : 16 ≤ ys.length) (hlen : ys.length = rs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hrs : ∀ w ∈ rs, w < s.nWires) :
    let F := leastFFTPrimeData hW
    rawModReduce (stateToRaw s) N ys rs (F.p, (F.ρ.val, F.D_inv.val)) =
      stateToRaw (modReduceGadget N s ys rs hlen hys hrs) := by
  dsimp only
  unfold rawModReduce modReduceGadget; dsimp only
  let W := ys.length
  have h2W : (ys ++ ys).length = 2 * W := by simp [W, two_mul]
  set s1 := (s.allocBus W).2; set nBus := (s.allocBus W).1
  have hn_len : nBus.length = W := allocBus_length W s
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have hr1 : (((stateToRaw s).1 + W, (stateToRaw s).2) : RawState) = stateToRaw s1 := rfl
  have hn_eq : (List.range W).map (fun i => (stateToRaw s).1 + i) = nBus := rfl
  rw [hn_eq, hr1, rawClampConst_eq s1 nBus hn_lt1 N]
  set s2 := clampConstGadget s1 nBus hn_lt1 N
  have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 nBus hn_lt1 N).1.1
  set s3 := (s2.allocBus W).2; set qBus := (s2.allocBus W).1
  have hq_len : qBus.length = W := allocBus_length W s2
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set s4 := (s3.allocBus (2 * W)).2; set qnBus := (s3.allocBus (2 * W)).1
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s3
  have hqn_lt4 : ∀ u ∈ qnBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set s5 := (s4.allocBus W).2; set z1 := (s4.allocBus W).1
  have hz1_len : z1.length = W := allocBus_length W s4
  have hz1_lt5 : ∀ u ∈ z1, u < s5.nWires := fun u hu => (allocBus_bounds W s4 u hu).2
  have hq_eq : (List.range W).map (fun i => (stateToRaw s2).1 + i) = qBus := rfl
  have hqn_eq : (List.range (2 * W)).map (fun i => (stateToRaw s2).1 + W + i) = qnBus := rfl
  have hz1_eq : (List.range W).map (fun i => (stateToRaw s2).1 + W + 2 * W + i) = z1 := rfl
  have hr5 : (((stateToRaw s2).1 + W + 2 * W + W, (stateToRaw s2).2) : RawState) = stateToRaw s5 := rfl
  rw [h2W, hq_eq, hqn_eq, hz1_eq, hr5, rawClampConst_eq s5 z1 hz1_lt5 0]
  set s6 := clampConstGadget s5 z1 hz1_lt5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 z1 hz1_lt5 0).1.1
  set s7 := (s6.allocBus W).2; set z2 := (s6.allocBus W).1
  have hz2_len : z2.length = W := allocBus_length W s6
  have hz2_lt7 : ∀ u ∈ z2, u < s7.nWires := fun u hu => (allocBus_bounds W s6 u hu).2
  have hz2_eq : (List.range W).map (fun i => (stateToRaw s6).1 + i) = z2 := rfl
  have hr7 : (((stateToRaw s6).1 + W, (stateToRaw s6).2) : RawState) = stateToRaw s7 := rfl
  rw [hz2_eq, hr7, rawClampConst_eq s7 z2 hz2_lt7 0]
  set s8 := clampConstGadget s7 z2 hz2_lt7 0
  have hs78 : s7.nWires ≤ s8.nWires := (clampConstGadget_spec s7 z2 hz2_lt7 0).1.1
  have hq8 : ∀ u ∈ qBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hq_lt3 u hu) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans hs56 (le_trans (Nat.le_add_right _ _) hs78))))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs56 (le_trans (Nat.le_add_right _ _) hs78))))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hqn_lt4 u hu) (le_trans (Nat.le_add_right _ _) (le_trans hs56 (le_trans (Nat.le_add_right _ _) hs78)))
  have hqW : 16 ≤ qBus.length := by rw [hq_len]; exact hW
  rw [leastFFTPrimeData_triple_eq hW hqW hq_len.symm]
  rw [fftMulFn_eq_mulGadget s8 qBus nBus qnBus hqW (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8]
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 qBus nBus qnBus _ _ hq8 hn8 hqn8
  have hs09 : s.nWires ≤ s9.nWires := le_trans (Nat.le_add_right _ _) (le_trans hs12 (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs56 (le_trans (Nat.le_add_right _ _) (le_trans hs78 hs89)))))))
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) hs89
  have hrz9 : ∀ u ∈ rs ++ z1, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hrs u h) hs09
    · exact lt_of_lt_of_le (hz1_lt5 u h) (le_trans hs56 (le_trans (Nat.le_add_right _ _) (le_trans hs78 hs89)))
  have hyz9 : ∀ u ∈ ys ++ z2, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hys u h) hs09
    · exact lt_of_lt_of_le (hz2_lt7 u h) (le_trans hs78 hs89)
  rw [rawAdd_eq s9 qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn9 hrz9 hyz9]
  exact rawOrder_eq true _ rs nBus (by rw [← hlen, hn_len]) _ _

abbrev modRedIn := (RawState × (ℕ × (List ℕ × List ℕ))) × (ℕ × (ℕ × ℕ))
abbrev modRedInEnc : modRedIn → List Bool :=
  pairBitEnc (pairBitEnc rawStateEnc (pairBitEnc natEnc (pairBitEnc natListBitEnc natListBitEnc))) fftTripleEnc

private abbrev modRedMid :=
  ((RawState × (List ℕ × (List ℕ × List ℕ))) × (List ℕ × List ℕ)) ×
  ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ)))
private abbrev modRedMidEnc : modRedMid → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)))
      (pairBitEnc natListBitEnc natListBitEnc))
    (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) fftTripleEnc)

private def modRedPrepFn (p : modRedIn) : modRedMid :=
  let s := p.1.1; let N := p.1.2.1; let ys := p.1.2.2.1; let rs := p.1.2.2.2; let fft := p.2
  let W := ys.length
  let nBus := (List.range W).map (fun i => s.1 + i)
  let s1 : RawState := (s.1 + W, s.2)
  let s2 := rawClampConst s1 nBus N
  let qBus := (List.range W).map (fun i => s2.1 + i)
  let s3 : RawState := (s2.1 + W, s2.2)
  let qnBus := (List.range (ys ++ ys).length).map (fun i => s3.1 + i)
  let s4 : RawState := (s3.1 + (ys ++ ys).length, s3.2)
  let z1 := (List.range W).map (fun i => s4.1 + i)
  let s5 : RawState := (s4.1 + W, s4.2)
  let s6 := rawClampConst s5 z1 0
  let z2 := (List.range W).map (fun i => s6.1 + i)
  let s7 : RawState := (s6.1 + W, s6.2)
  let s8 := rawClampConst s7 z2 0
  (((s8, (qBus, (nBus, qnBus))), (z1, z2)), ((ys, rs), fft))

private noncomputable def ptmModRedPrep : PTM2 modRedInEnc modRedMidEnc modRedPrepFn := by
  let yrE := pairBitEnc natListBitEnc natListBitEnc
  let aE := pairBitEnc rawStateEnc (pairBitEnc natEnc yrE)
  let mA := PTM2.fst aE fftTripleEnc
  let mFft := PTM2.snd aE fftTripleEnc
  let mS := mA.comp (PTM2.fst rawStateEnc (pairBitEnc natEnc yrE))
  let mNYR := mA.comp (PTM2.snd rawStateEnc (pairBitEnc natEnc yrE))
  let mN := mNYR.comp (PTM2.fst natEnc yrE)
  let mYR := mNYR.comp (PTM2.snd natEnc yrE)
  let mYs := mYR.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mYs.comp (PTM2.listLength natEnc 0)
  let mNBus := (mNW.pair mYs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 : PTM2 modRedInEnc rawStateEnc (fun p =>
      rawClampConst (p.1.1.1 + p.1.2.2.1.length, p.1.1.2)
        ((List.range p.1.2.2.1.length).map (fun i => p.1.1.1 + i)) p.1.2.1) :=
    (mS1.pair (mNBus.pair mN)).comp ptmClampConst
  let mS2NW := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mS2Gs := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mQBus := (mS2NW.pair mYs).comp ptmRangeFromLike
  let mS3NW := (mS2NW.pair mW).comp PTM2.natAdd
  let mYs2 := (mYs.pair mYs).comp (PTM2.listAppend natEnc 0)
  let m2W := mYs2.comp (PTM2.listLength natEnc 0)
  let mQNBus := (mS3NW.pair mYs2).comp ptmRangeFromLike
  let mS4NW := (mS3NW.pair m2W).comp PTM2.natAdd
  let mZ1 := (mS4NW.pair mYs).comp ptmRangeFromLike
  let mS5 := ((mS4NW.pair mW).comp PTM2.natAdd).pair mS2Gs
  let mZero := PTM2.const modRedInEnc natEnc 0
  let mS6 := (mS5.pair (mZ1.pair mZero)).comp ptmClampConst
  let mS6NW := mS6.comp (PTM2.fst natEnc rawGateListEnc)
  let mS6Gs := mS6.comp (PTM2.snd natEnc rawGateListEnc)
  let mZ2 := (mS6NW.pair mYs).comp ptmRangeFromLike
  let mS7 := ((mS6NW.pair mW).comp PTM2.natAdd).pair mS6Gs
  let mS8 := (mS7.pair (mZ2.pair mZero)).comp ptmClampConst
  exact (((mS8.pair (mQBus.pair (mNBus.pair mQNBus))).pair (mZ1.pair mZ2)).pair (mYR.pair mFft)).weaken
    (fun _ => rfl)
attribute [irreducible] ptmModRedPrep

private noncomputable def ptmModRedFinish : PTM2 modRedMidEnc rawStateEnc
    (fun q =>
      let s9 := fftMulFn (q.1.1, q.2.2)
      let s10 := rawAdd s9 q.1.1.2.2.2 (q.2.1.2 ++ q.1.2.1) (q.2.1.1 ++ q.1.2.2)
      rawOrder true s10 q.2.1.2 q.1.1.2.2.1) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let s8E := pairBitEnc rawStateEnc b3E
  let zE := pairBitEnc natListBitEnc natListBitEnc
  let lE := pairBitEnc s8E zE
  let rE := pairBitEnc zE fftTripleEnc
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mS8B := mL.comp (PTM2.fst s8E zE)
  let mZ := mL.comp (PTM2.snd s8E zE)
  let mZ1 := mZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZ2 := mZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mYR := mR.comp (PTM2.fst zE fftTripleEnc)
  let mFft := mR.comp (PTM2.snd zE fftTripleEnc)
  let mYs := mYR.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mRs := mYR.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNQn := (mS8B.comp (PTM2.snd rawStateEnc b3E)).comp
    (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mNBus := mNQn.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mQNBus := mNQn.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mS9 := (mS8B.pair mFft).comp ptmFftMul
  let mRZ1 := (mRs.pair mZ1).comp (PTM2.listAppend natEnc 0)
  let mYZ2 := (mYs.pair mZ2).comp (PTM2.listAppend natEnc 0)
  let mS10 := (mS9.pair (mQNBus.pair (mRZ1.pair mYZ2))).comp ptmAdd
  exact (((PTM2.const modRedMidEnc boolBitEnc true).pair (mS10.pair (mRs.pair mNBus))).comp ptmOrder).weaken
    (fun _ => rfl)
attribute [irreducible] ptmModRedFinish

noncomputable def ptmModReduce :
    PTM2 modRedInEnc rawStateEnc (fun p => rawModReduce p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) :=
  (ptmModRedPrep.comp ptmModRedFinish).weaken (fun _ => rfl)
attribute [irreducible] ptmModReduce

/-! ## Section 2: `rawMulMod` & `ptmMulMod` -/

def rawMulMod (s : RawState) (N : ℕ) (as bs cs : List ℕ) (fft : ℕ × (ℕ × ℕ)) : RawState :=
  let W := as.length
  let nBus := (List.range W).map (fun i => s.1 + i)
  let s1 : RawState := (s.1 + W, s.2)
  let s2 := rawClampConst s1 nBus N
  let qBus := (List.range W).map (fun i => s2.1 + i)
  let s3 : RawState := (s2.1 + W, s2.2)
  let abBus := (List.range (as ++ as).length).map (fun i => s3.1 + i)
  let s4 : RawState := (s3.1 + (as ++ as).length, s3.2)
  let qnBus := (List.range (as ++ as).length).map (fun i => s4.1 + i)
  let s5 : RawState := (s4.1 + (as ++ as).length, s4.2)
  let z1 := (List.range W).map (fun i => s5.1 + i)
  let s6 : RawState := (s5.1 + W, s5.2)
  let s7 := rawClampConst s6 z1 0
  let s8 := fftMulFn ((s7, (as, (bs, abBus))), fft)
  let s9 := fftMulFn ((s8, (qBus, (nBus, qnBus))), fft)
  let s10 := rawAdd s9 qnBus (cs ++ z1) abBus
  rawOrder true s10 cs nBus

lemma rawMulMod_eq (N : ℕ) (s : CircuitState) (as bs cs : List ℕ)
    (hW : 16 ≤ as.length) (hab : as.length = bs.length) (hac : as.length = cs.length)
    (has : ∀ w ∈ as, w < s.nWires) (hbs : ∀ w ∈ bs, w < s.nWires) (hcs : ∀ w ∈ cs, w < s.nWires) :
    let F := leastFFTPrimeData hW
    rawMulMod (stateToRaw s) N as bs cs (F.p, (F.ρ.val, F.D_inv.val)) =
      stateToRaw (mulModGadget N s as bs cs hab hac has hbs hcs) := by
  dsimp only
  unfold rawMulMod mulModGadget; dsimp only
  let W := as.length
  have h2W : (as ++ as).length = 2 * W := by simp [W, two_mul]
  set s1 := (s.allocBus W).2; set nBus := (s.allocBus W).1
  have hn_len : nBus.length = W := allocBus_length W s
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have hr1 : (((stateToRaw s).1 + W, (stateToRaw s).2) : RawState) = stateToRaw s1 := rfl
  have hn_eq : (List.range W).map (fun i => (stateToRaw s).1 + i) = nBus := rfl
  rw [hn_eq, hr1, rawClampConst_eq s1 nBus hn_lt1 N]
  set s2 := clampConstGadget s1 nBus hn_lt1 N
  have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 nBus hn_lt1 N).1.1
  set s3 := (s2.allocBus W).2; set qBus := (s2.allocBus W).1
  have hq_len : qBus.length = W := allocBus_length W s2
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set s4 := (s3.allocBus (2 * W)).2; set abBus := (s3.allocBus (2 * W)).1
  have hab_len : abBus.length = 2 * W := allocBus_length (2 * W) s3
  have hab_lt4 : ∀ u ∈ abBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set s5 := (s4.allocBus (2 * W)).2; set qnBus := (s4.allocBus (2 * W)).1
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s4
  have hqn_lt5 : ∀ u ∈ qnBus, u < s5.nWires := fun u hu => (allocBus_bounds (2 * W) s4 u hu).2
  set s6 := (s5.allocBus W).2; set z1 := (s5.allocBus W).1
  have hz1_len : z1.length = W := allocBus_length W s5
  have hz1_lt6 : ∀ u ∈ z1, u < s6.nWires := fun u hu => (allocBus_bounds W s5 u hu).2
  have hq_eq : (List.range W).map (fun i => (stateToRaw s2).1 + i) = qBus := rfl
  have hab_eq : (List.range (2 * W)).map (fun i => (stateToRaw s2).1 + W + i) = abBus := rfl
  have hqn_eq : (List.range (2 * W)).map (fun i => (stateToRaw s2).1 + W + 2 * W + i) = qnBus := rfl
  have hz1_eq : (List.range W).map (fun i => (stateToRaw s2).1 + W + 2 * W + 2 * W + i) = z1 := rfl
  have hr6 : (((stateToRaw s2).1 + W + 2 * W + 2 * W + W, (stateToRaw s2).2) : RawState) = stateToRaw s6 := rfl
  rw [h2W, hq_eq, hab_eq, hqn_eq, hz1_eq, hr6, rawClampConst_eq s6 z1 hz1_lt6 0]
  set s7 := clampConstGadget s6 z1 hz1_lt6 0
  have hs67 : s6.nWires ≤ s7.nWires := (clampConstGadget_spec s6 z1 hz1_lt6 0).1.1
  have hs07 : s.nWires ≤ s7.nWires := le_trans (Nat.le_add_right _ _) (le_trans hs12 (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hs67)))))
  have has7 : ∀ u ∈ as, u < s7.nWires := fun u hu => lt_of_lt_of_le (has u hu) hs07
  have hbs7 : ∀ u ∈ bs, u < s7.nWires := fun u hu => lt_of_lt_of_le (hbs u hu) hs07
  have hab7 : ∀ u ∈ abBus, u < s7.nWires := fun u hu =>
    lt_of_lt_of_le (hab_lt4 u hu) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hs67))
  rw [fftMulFn_eq_mulGadget s7 as bs abBus hW hab (by rw [hab_len]) has7 hbs7 hab7]
  set s8 := mulGadget s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7
  have hs78 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 as bs abBus _ _ has7 hbs7 hab7
  have hq8 : ∀ u ∈ qBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hq_lt3 u hu) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs67 hs78))))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs67 hs78))))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hqn_lt5 u hu) (le_trans (Nat.le_add_right _ _) (le_trans hs67 hs78))
  have hqW : 16 ≤ qBus.length := by rw [hq_len]; exact hW
  rw [leastFFTPrimeData_triple_eq hW hqW hq_len.symm]
  rw [fftMulFn_eq_mulGadget s8 qBus nBus qnBus hqW (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8]
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 qBus nBus qnBus _ _ hq8 hn8 hqn8
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) hs89
  have hcz9 : ∀ u ∈ cs ++ z1, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hcs u h) (le_trans hs07 (le_trans hs78 hs89))
    · exact lt_of_lt_of_le (hz1_lt6 u h) (le_trans hs67 (le_trans hs78 hs89))
  have hab9 : ∀ u ∈ abBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hab7 u hu) (le_trans hs78 hs89)
  rw [rawAdd_eq s9 qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9]
  exact rawOrder_eq true _ cs nBus (by rw [← hac, hn_len]) _ _

abbrev mulModIn := (RawState × (ℕ × (List ℕ × (List ℕ × List ℕ)))) × (ℕ × (ℕ × ℕ))
abbrev mulModInEnc : mulModIn → List Bool :=
  pairBitEnc
    (pairBitEnc rawStateEnc
      (pairBitEnc natEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))))
    fftTripleEnc

private abbrev mulModMid :=
  ((RawState × (List ℕ × (List ℕ × List ℕ))) × (List ℕ × (List ℕ × List ℕ))) ×
  ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ)))
private abbrev mulModMidEnc : mulModMid → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)))
      (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)))
    (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) fftTripleEnc)

private def mulModPrepFn (p : mulModIn) : mulModMid :=
  let s := p.1.1; let N := p.1.2.1; let as := p.1.2.2.1; let bs := p.1.2.2.2.1; let cs := p.1.2.2.2.2
  let fft := p.2; let W := as.length
  let nBus := (List.range W).map (fun i => s.1 + i)
  let s1 : RawState := (s.1 + W, s.2)
  let s2 := rawClampConst s1 nBus N
  let qBus := (List.range W).map (fun i => s2.1 + i)
  let s3 : RawState := (s2.1 + W, s2.2)
  let abBus := (List.range (as ++ as).length).map (fun i => s3.1 + i)
  let s4 : RawState := (s3.1 + (as ++ as).length, s3.2)
  let qnBus := (List.range (as ++ as).length).map (fun i => s4.1 + i)
  let s5 : RawState := (s4.1 + (as ++ as).length, s4.2)
  let z1 := (List.range W).map (fun i => s5.1 + i)
  let s6 : RawState := (s5.1 + W, s5.2)
  let s7 := rawClampConst s6 z1 0
  (((s7, (as, (bs, abBus))), (qBus, (nBus, qnBus))), ((cs, z1), fft))

private noncomputable def ptmMulModPrep : PTM2 mulModInEnc mulModMidEnc mulModPrepFn := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let aE := pairBitEnc rawStateEnc (pairBitEnc natEnc b3E)
  let mA := PTM2.fst aE fftTripleEnc
  let mFft := PTM2.snd aE fftTripleEnc
  let mS := mA.comp (PTM2.fst rawStateEnc (pairBitEnc natEnc b3E))
  let mNB := mA.comp (PTM2.snd rawStateEnc (pairBitEnc natEnc b3E))
  let mN := mNB.comp (PTM2.fst natEnc b3E)
  let mB3 := mNB.comp (PTM2.snd natEnc b3E)
  let mAs := mB3.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mBC := mB3.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mBs := mBC.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mCs := mBC.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mAs.comp (PTM2.listLength natEnc 0)
  let mNBus := (mNW.pair mAs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 : PTM2 mulModInEnc rawStateEnc (fun p =>
      rawClampConst (p.1.1.1 + p.1.2.2.1.length, p.1.1.2)
        ((List.range p.1.2.2.1.length).map (fun i => p.1.1.1 + i)) p.1.2.1) :=
    (mS1.pair (mNBus.pair mN)).comp ptmClampConst
  let mS2NW := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mS2Gs := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mQBus := (mS2NW.pair mAs).comp ptmRangeFromLike
  let mS3NW := (mS2NW.pair mW).comp PTM2.natAdd
  let mAs2 := (mAs.pair mAs).comp (PTM2.listAppend natEnc 0)
  let m2W := mAs2.comp (PTM2.listLength natEnc 0)
  let mABBus := (mS3NW.pair mAs2).comp ptmRangeFromLike
  let mS4NW := (mS3NW.pair m2W).comp PTM2.natAdd
  let mQNBus := (mS4NW.pair mAs2).comp ptmRangeFromLike
  let mS5NW := (mS4NW.pair m2W).comp PTM2.natAdd
  let mZ1 := (mS5NW.pair mAs).comp ptmRangeFromLike
  let mS6 := ((mS5NW.pair mW).comp PTM2.natAdd).pair mS2Gs
  let mS7 := (mS6.pair (mZ1.pair (PTM2.const mulModInEnc natEnc 0))).comp ptmClampConst
  exact (((mS7.pair (mAs.pair (mBs.pair mABBus))).pair (mQBus.pair (mNBus.pair mQNBus))).pair
    ((mCs.pair mZ1).pair mFft)).weaken (fun _ => rfl)
attribute [irreducible] ptmMulModPrep

private noncomputable def ptmMulModFinish : PTM2 mulModMidEnc rawStateEnc
    (fun q =>
      let s8 := fftMulFn (q.1.1, q.2.2)
      let s9 := fftMulFn ((s8, q.1.2), q.2.2)
      let s10 := rawAdd s9 q.1.2.2.2 (q.2.1.1 ++ q.2.1.2) q.1.1.2.2.2
      rawOrder true s10 q.2.1.1 q.1.2.2.1) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let s7E := pairBitEnc rawStateEnc b3E
  let zE := pairBitEnc natListBitEnc natListBitEnc
  let lE := pairBitEnc s7E b3E
  let rE := pairBitEnc zE fftTripleEnc
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mS7B := mL.comp (PTM2.fst s7E b3E)
  let mQNB := mL.comp (PTM2.snd s7E b3E)
  let mABBus := (mS7B.comp (PTM2.snd rawStateEnc b3E)).comp
    (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)) |>.comp
    (PTM2.snd natListBitEnc natListBitEnc)
  let mNQn := mQNB.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mNBus := mNQn.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mQNBus := mNQn.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mCZ := mR.comp (PTM2.fst zE fftTripleEnc)
  let mFft := mR.comp (PTM2.snd zE fftTripleEnc)
  let mCs := mCZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZ1 := mCZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mS8 := (mS7B.pair mFft).comp ptmFftMul
  let mS9 := ((mS8.pair mQNB).pair mFft).comp ptmFftMul
  let mCZ1 := (mCs.pair mZ1).comp (PTM2.listAppend natEnc 0)
  let mS10 := (mS9.pair (mQNBus.pair (mCZ1.pair mABBus))).comp ptmAdd
  exact (((PTM2.const mulModMidEnc boolBitEnc true).pair (mS10.pair (mCs.pair mNBus))).comp ptmOrder).weaken
    (fun _ => rfl)
attribute [irreducible] ptmMulModFinish

noncomputable def ptmMulMod :
    PTM2 mulModInEnc rawStateEnc (fun p => rawMulMod p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) :=
  (ptmMulModPrep.comp ptmMulModFinish).weaken (fun _ => rfl)
attribute [irreducible] ptmMulMod

/-! ## Section 3: `rawPowerModDepth` & `ptmPowerModDepth`, `rawPowerMod` & `ptmPowerMod` -/

/-- Depth-bounded structural mirror of `powerModAux`; exact for all `1 ≤ j < 2 ^ d`. -/
def rawPowerModDepth : ℕ → RawState → ℕ → ℕ → List ℕ → List ℕ → (ℕ × (ℕ × ℕ)) → RawState
  | 0, s, _, _, rs, zs, _ => rawEqBus s rs zs
  | d + 1, s, j, N, rs, zs, fft =>
    if j ≤ 1 then rawEqBus s rs zs
    else
      let W := rs.length
      let tBus := (List.range W).map (fun i => s.1 + i)
      let s1 : RawState := (s.1 + W, s.2)
      let s2 := rawPowerModDepth d s1 (j / 2) N rs tBus fft
      if j % 2 = 0 then rawMulMod s2 N tBus tBus zs fft
      else
        let t2Bus := (List.range W).map (fun i => s2.1 + i)
        let s3 : RawState := (s2.1 + W, s2.2)
        let s4 := rawMulMod s3 N tBus tBus t2Bus fft
        rawMulMod s4 N t2Bus rs zs fft

lemma rawPowerModDepth_eq :
    ∀ (d : ℕ) (j : ℕ) (hj : 1 ≤ j) (_hj_lt : j < 2 ^ d) (N : ℕ)
      (s : CircuitState) (rs zs : List ℕ) (hW : 16 ≤ rs.length)
      (hlen : rs.length = zs.length) (hrs : ∀ w ∈ rs, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires),
      let F := leastFFTPrimeData hW
      rawPowerModDepth d (stateToRaw s) j N rs zs (F.p, (F.ρ.val, F.D_inv.val)) =
        stateToRaw (powerModAux j hj N s rs zs hlen hrs hzs).1
  | 0, j, hj, hj_lt, _, _, _, _, _, _, _, _ => by simp at hj_lt; omega
  | d + 1, j, hj, hj_lt, N, s, rs, zs, hW, hlen, hrs, hzs => by
    dsimp only
    rw [rawPowerModDepth, powerModAux]
    by_cases hj1 : j = 1
    · rw [ite_eq_left (by omega : j ≤ 1), dite_eq_left hj1]
      exact rawEqBus_eq s rs zs hlen hrs hzs
    · rw [ite_eq_right (by omega : ¬ j ≤ 1), dite_eq_right hj1]
      set W := rs.length; set k := j / 2
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < 2 ^ d := by rw [pow_succ] at hj_lt; omega
      set s1 := (s.allocBus W).2; set tBus := (s.allocBus W).1
      have ht_len : tBus.length = W := allocBus_length W s
      have hrs1 : ∀ u ∈ rs, u < s1.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) (Nat.le_add_right _ _)
      have ht1 : ∀ u ∈ tBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
      have ht_eq : (List.range W).map (fun i => (stateToRaw s).1 + i) = tBus := rfl
      have hr1 : (((stateToRaw s).1 + W, (stateToRaw s).2) : RawState) = stateToRaw s1 := rfl
      dsimp only
      rw [ht_eq, hr1]
      have hrec := rawPowerModDepth_eq d k hk1 hk_lt N s1 rs tBus hW ht_len.symm hrs1 ht1
      dsimp only at hrec
      rw [hrec]
      set r2 := powerModAux k hk1 N s1 rs tBus ht_len.symm hrs1 ht1
      set s2 := r2.1
      have htW : 16 ≤ tBus.length := by rw [ht_len]; exact hW
      have hFt := leastFFTPrimeData_triple_eq hW htW ht_len.symm
      have ht2 : ∀ u ∈ tBus, u < s2.nWires := fun u hu => lt_of_lt_of_le (ht1 u hu) r2.2
      have hrs2 : ∀ u ∈ rs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hrs1 u hu) r2.2
      have hzs2 : ∀ u ∈ zs, u < s2.nWires := fun u hu =>
        lt_of_lt_of_le (hzs u hu) (le_trans (Nat.le_add_right _ _) r2.2)
      by_cases hpar : j % 2 = 0
      · rw [ite_eq_left hpar, dite_eq_left hpar, hFt]
        exact rawMulMod_eq N s2 tBus tBus zs htW rfl (by rw [ht_len]; exact hlen) ht2 ht2 hzs2
      · rw [ite_eq_right hpar, dite_eq_right hpar]
        set s3 := (s2.allocBus W).2; set t2Bus := (s2.allocBus W).1
        have ht2_len : t2Bus.length = W := allocBus_length W s2
        have ht3 : ∀ u ∈ tBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (ht2 u hu) (Nat.le_add_right _ _)
        have ht23 : ∀ u ∈ t2Bus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
        have ht2_eq : (List.range W).map (fun i => (stateToRaw s2).1 + i) = t2Bus := rfl
        have hr3 : (((stateToRaw s2).1 + W, (stateToRaw s2).2) : RawState) = stateToRaw s3 := rfl
        dsimp only
        rw [ht2_eq, hr3]
        have hmul1 : rawMulMod (stateToRaw s3) N tBus tBus t2Bus
            ((leastFFTPrimeData hW).p, ((leastFFTPrimeData hW).ρ.val, (leastFFTPrimeData hW).D_inv.val)) =
            stateToRaw (mulModGadget N s3 tBus tBus t2Bus rfl (by rw [ht_len, ht2_len]) ht3 ht3 ht23) := by
          rw [hFt]
          exact rawMulMod_eq N s3 tBus tBus t2Bus htW rfl (by rw [ht_len, ht2_len]) ht3 ht3 ht23
        rw [hmul1]
        have ht2W : 16 ≤ t2Bus.length := by rw [ht2_len]; exact hW
        rw [leastFFTPrimeData_triple_eq hW ht2W ht2_len.symm]
        exact rawMulMod_eq N _ t2Bus rs zs ht2W _ _ _ _ _

abbrev pmAuxIn := (RawState × ((ℕ × ℕ) × (List ℕ × List ℕ))) × (ℕ × (ℕ × ℕ))
abbrev pmAuxInEnc : pmAuxIn → List Bool :=
  pairBitEnc
    (pairBitEnc rawStateEnc (pairBitEnc nat2Enc (pairBitEnc natListBitEnc natListBitEnc)))
    fftTripleEnc

private noncomputable def ptmPowerModDepthZero :
    PTM2 pmAuxInEnc rawStateEnc
      (fun q => rawPowerModDepth 0 q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let rzE := pairBitEnc natListBitEnc natListBitEnc
  let aE := pairBitEnc rawStateEnc (pairBitEnc nat2Enc rzE)
  let mA := PTM2.fst aE fftTripleEnc
  let mS := mA.comp (PTM2.fst rawStateEnc (pairBitEnc nat2Enc rzE))
  let mRZ := (mA.comp (PTM2.snd rawStateEnc (pairBitEnc nat2Enc rzE))).comp (PTM2.snd nat2Enc rzE)
  exact ((mS.pair mRZ).comp ptmEqBus).weaken (fun _ => rfl)
attribute [irreducible] ptmPowerModDepthZero

private noncomputable def ptmPowerModDepthStep (d : ℕ)
    (mRec : PTM2 pmAuxInEnc rawStateEnc
      (fun q => rawPowerModDepth d q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2 q.2)) :
    PTM2 pmAuxInEnc rawStateEnc
      (fun q => rawPowerModDepth (d + 1) q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let rzE := pairBitEnc natListBitEnc natListBitEnc
  let aE := pairBitEnc rawStateEnc (pairBitEnc nat2Enc rzE)
  let mA := PTM2.fst aE fftTripleEnc
  let mFft := PTM2.snd aE fftTripleEnc
  let mS := mA.comp (PTM2.fst rawStateEnc (pairBitEnc nat2Enc rzE))
  let mRest := mA.comp (PTM2.snd rawStateEnc (pairBitEnc nat2Enc rzE))
  let mJN := mRest.comp (PTM2.fst nat2Enc rzE)
  let mJ := mJN.comp (PTM2.fst natEnc natEnc)
  let mN := mJN.comp (PTM2.snd natEnc natEnc)
  let mRZ := mRest.comp (PTM2.snd nat2Enc rzE)
  let mRs := mRZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZs := mRZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mRs.comp (PTM2.listLength natEnc 0)
  let mBase := (mS.pair mRZ).comp ptmEqBus
  let mTBus := (mNW.pair mRs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mJ2 := mJ.comp PTM2.natShiftR1
  let mS2 : PTM2 pmAuxInEnc rawStateEnc (fun q =>
      rawPowerModDepth d (q.1.1.1 + q.1.2.2.1.length, q.1.1.2) (q.1.2.1.1 / 2) q.1.2.1.2
        q.1.2.2.1 ((List.range q.1.2.2.1.length).map (fun i => q.1.1.1 + i)) q.2) :=
    ((mS1.pair ((mJ2.pair mN).pair (mRs.pair mTBus))).pair mFft).comp mRec
  let mEven := ((mS2.pair (mN.pair (mTBus.pair (mTBus.pair mZs)))).pair mFft).comp ptmMulMod
  let mS2NW := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mS2Gs := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mT2Bus := (mS2NW.pair mRs).comp ptmRangeFromLike
  let mS3 := ((mS2NW.pair mW).comp PTM2.natAdd).pair mS2Gs
  let mS4 := ((mS3.pair (mN.pair (mTBus.pair (mTBus.pair mT2Bus)))).pair mFft).comp ptmMulMod
  let mOdd := ((mS4.pair (mN.pair (mT2Bus.pair (mRs.pair mZs)))).pair mFft).comp ptmMulMod
  let mPar := (mJ.comp PTM2.natMod2).comp PTM2.boolNot
  let mLe1 := (mJ.pair (PTM2.const pmAuxInEnc natEnc 1)).comp PTM2.natLe
  exact (mLe1.cond mBase (mPar.cond mEven mOdd)).weaken (fun q => by
    rw [rawPowerModDepth]; dsimp only
    by_cases hj : q.1.2.1.1 ≤ 1
    · simp [hj]
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : q.1.2.1.1 % 2 = 0
      · simp [hp]
      · have heq : q.1.2.1.1 % 2 = 1 := by omega
        simp [heq])
attribute [irreducible] ptmPowerModDepthStep

noncomputable def ptmPowerModDepth : (d : ℕ) →
    PTM2 pmAuxInEnc rawStateEnc
      (fun q => rawPowerModDepth d q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2 q.2)
  | 0 => ptmPowerModDepthZero
  | d + 1 => ptmPowerModDepthStep d (ptmPowerModDepth d)

/-- Exact raw mirror of `powerModGadget` for all `1 ≤ j < 64` (in particular all `1 ≤ j ≤ 30`). -/
def rawPowerMod (s : RawState) (j N k : ℕ) (ys : List ℕ) (fft : ℕ × (ℕ × ℕ)) : RawState :=
  let W := ys.length
  let rBus := (List.range W).map (fun i => s.1 + i)
  let s1 : RawState := (s.1 + W, s.2)
  let s2 := rawModReduce s1 N ys rBus fft
  let zBus := (List.range W).map (fun i => s2.1 + i)
  let s3 : RawState := (s2.1 + W, s2.2)
  let s4 := rawPowerModDepth 6 s3 j N rBus zBus fft
  rawClampConst s4 zBus (k % N)

theorem rawPowerMod_eq (j : ℕ) (hj : 1 ≤ j) (hj64 : j < 64) (N k : ℕ)
    (s : CircuitState) (ys : List ℕ) (hW : 16 ≤ ys.length) (hys : ∀ w ∈ ys, w < s.nWires) :
    let F := leastFFTPrimeData hW
    rawPowerMod (stateToRaw s) j N k ys (F.p, (F.ρ.val, F.D_inv.val)) =
      stateToRaw (powerModGadget j hj N k s ys hys) := by
  dsimp only
  unfold rawPowerMod powerModGadget; dsimp only
  set W := ys.length
  set s1 := (s.allocBus W).2; set rBus := (s.allocBus W).1
  have hr_len : rBus.length = W := allocBus_length W s
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) (Nat.le_add_right _ _)
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have hr_eq : (List.range W).map (fun i => (stateToRaw s).1 + i) = rBus := rfl
  have hr1raw : (((stateToRaw s).1 + W, (stateToRaw s).2) : RawState) = stateToRaw s1 := rfl
  rw [hr_eq, hr1raw]
  have hmod := rawModReduce_eq N s1 ys rBus hW hr_len.symm hys1 hr1
  dsimp only at hmod; rw [hmod]
  set s2 := modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1
  have hs12 : s1.nWires ≤ s2.nWires := by
    have hnw : s1.nWires ≤ (modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1).nWires := by
      unfold modReduceGadget
      have ha : ∀ (t : CircuitState) (m : ℕ), t.nWires ≤ (t.allocBus m).2.nWires := fun _ _ => Nat.le_add_right _ _
      exact le_trans (ha _ _) (le_trans (clampConstGadget_spec _ _ _ N).1.1
        (le_trans (ha _ _) (le_trans (ha _ _) (le_trans (ha _ _)
        (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (ha _ _)
        (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (mulGadget_nWires_le _ _ _ _ _ _ _ _ _)
        (le_trans (addGadget_spec _ _ _ _ _ _ _ _ _).1.1 (orderGadget_spec true _ _ _ _ _ _).1.1)))))))))
    exact hnw
  set s3 := (s2.allocBus W).2; set zBus := (s2.allocBus W).1
  have hz_len : zBus.length = W := allocBus_length W s2
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (hr1 u hu) (le_trans hs12 (Nat.le_add_right _ _))
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  have hz_eq : (List.range W).map (fun i => (stateToRaw s2).1 + i) = zBus := rfl
  have hr3raw : (((stateToRaw s2).1 + W, (stateToRaw s2).2) : RawState) = stateToRaw s3 := rfl
  rw [hz_eq, hr3raw]
  have hrW : 16 ≤ rBus.length := by rw [hr_len]; exact hW
  rw [leastFFTPrimeData_triple_eq hW hrW hr_len.symm]
  have hpow := rawPowerModDepth_eq 6 j hj (by norm_num; exact hj64) N s3 rBus zBus hrW
    (by rw [hr_len, hz_len]) hr3 hz3
  dsimp only at hpow; rw [hpow]
  exact rawClampConst_eq _ zBus _ (k % N)

abbrev powerModIn := (RawState × ((ℕ × (ℕ × ℕ)) × List ℕ)) × (ℕ × (ℕ × ℕ))
abbrev powerModInEnc : powerModIn → List Bool :=
  pairBitEnc
    (pairBitEnc rawStateEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) natListBitEnc))
    fftTripleEnc

noncomputable def ptmPowerMod :
    PTM2 powerModInEnc rawStateEnc
      (fun q => rawPowerMod q.1.1 q.1.2.1.1 q.1.2.1.2.1 q.1.2.1.2.2 q.1.2.2 q.2) := by
  let jnkE := pairBitEnc natEnc nat2Enc
  let aE := pairBitEnc rawStateEnc (pairBitEnc jnkE natListBitEnc)
  let mA := PTM2.fst aE fftTripleEnc
  let mFft := PTM2.snd aE fftTripleEnc
  let mS := mA.comp (PTM2.fst rawStateEnc (pairBitEnc jnkE natListBitEnc))
  let mRest := mA.comp (PTM2.snd rawStateEnc (pairBitEnc jnkE natListBitEnc))
  let mJNK := mRest.comp (PTM2.fst jnkE natListBitEnc)
  let mYs := mRest.comp (PTM2.snd jnkE natListBitEnc)
  let mJ := mJNK.comp (PTM2.fst natEnc nat2Enc)
  let mNK := mJNK.comp (PTM2.snd natEnc nat2Enc)
  let mN := mNK.comp (PTM2.fst natEnc natEnc)
  let mK := mNK.comp (PTM2.snd natEnc natEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mYs.comp (PTM2.listLength natEnc 0)
  let mRBus := (mNW.pair mYs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 : PTM2 powerModInEnc rawStateEnc (fun q =>
      rawModReduce (q.1.1.1 + q.1.2.2.length, q.1.1.2) q.1.2.1.2.1 q.1.2.2
        ((List.range q.1.2.2.length).map (fun i => q.1.1.1 + i)) q.2) :=
    ((mS1.pair (mN.pair (mYs.pair mRBus))).pair mFft).comp ptmModReduce
  let mS2NW := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mS2Gs := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mZBus := (mS2NW.pair mYs).comp ptmRangeFromLike
  let mS3 := ((mS2NW.pair mW).comp PTM2.natAdd).pair mS2Gs
  let mS4 := ((mS3.pair ((mJ.pair mN).pair (mRBus.pair mZBus))).pair mFft).comp (ptmPowerModDepth 6)
  let mKModN := (mK.pair mN).comp PTM2.natMod
  exact ((mS4.pair (mZBus.pair mKModN)).comp ptmClampConst).weaken (fun _ => rfl)
attribute [irreducible] ptmPowerMod

end PrimeDirichletTM2.TM2.SubexpLeastPrime
