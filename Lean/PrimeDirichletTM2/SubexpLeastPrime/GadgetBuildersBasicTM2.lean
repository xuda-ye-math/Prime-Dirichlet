import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersCoreTM2

/-!
# Basic Raw-Circuit `PTM2` Gadget Builders (`GadgetBuildersBasicTM2`)

Exact `RawState` mirrors and `PTM2` implementations for all Lemma 1 gadgets used by
`S1CircuitTM2`, `SigmaBoxCircuitTM2`, and `GadgetBuildersFftTM2`:
- `rawClampConst` / `ptmClampConst`
- `rawEqBus` / `ptmEqBus`
- `rawAddCarry` / `ptmAddCarry`, `rawAdd` / `ptmAdd`
- `rawOrder` / `ptmOrder`
- `rawRange` / `ptmRange`
- `rawAffineShiftPos` / `ptmAffineShiftPos`
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: `rawClampConst` & `ptmClampConst` -/

def clampGatesAux : List ℕ → ℕ → List RawGate → List RawGate
  | [], _, acc => acc.reverse
  | x :: xs, a, acc => clampGatesAux xs (a / 2) (((0, [(decide (a % 2 = 1)).toNat]), [x]) :: acc)

lemma clampGatesAux_eq (xs : List ℕ) (a : ℕ) (acc : List RawGate) :
    clampGatesAux xs a acc =
      acc.reverse ++ (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        gateSpecToRaw ⟨.constBit (a.testBit j), [xs[j]'(List.mem_range.mp hj)]⟩) := by
  induction xs generalizing a acc with
  | nil => simp [clampGatesAux]
  | cons x xs ih =>
    simp only [clampGatesAux, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_attach, List.getElem_range]
        change ((0, [(decide (a % 2 = 1)).toNat]), [x]) = ((0, [(a.testBit 0).toNat]), [x])
        have h0 : a.testBit 0 = decide (a % 2 = 1) := by
          rw [Nat.testBit_zero]
        rw [h0]
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.getElem_range]
        change ((0, [((a / 2).testBit k).toNat]), [xs[k]'(by simp at hi1; omega)]) =
          ((0, [(a.testBit (k + 1)).toNat]), [xs[k]'(by simp at hi1; omega)])
        rw [Nat.testBit_succ]

def rawClampConst (s : RawState) (xs : List ℕ) (a : ℕ) : RawState :=
  if ltTwoPowBool a xs.length then (s.1, s.2 ++ clampGatesAux xs a [])
  else (s.1 + 1, s.2 ++ [((1, []), [s.1])])

lemma rawClampConst_eq (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (a : ℕ) :
    rawClampConst (stateToRaw s) xs a = stateToRaw (clampConstGadget s xs hxs a) := by
  unfold rawClampConst clampConstGadget
  rw [ltTwoPowBool_eq_decide]
  by_cases ha : a < 2 ^ xs.length
  · simp only [ha, decide_true, ↓reduceIte, stateToRaw, CircuitState.addGates, List.map_append,
      clampGatesAux_eq, List.reverse_nil, List.nil_append, List.map_map]
    rfl
  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, stateToRaw, CircuitState.addGate,
      CircuitState.allocWire, List.map_append, List.map_cons, List.map_nil]
    rfl

private abbrev clSt := List ℕ × (ℕ × List RawGate)
private abbrev clStEnc : clSt → List Bool := pairBitEnc natListBitEnc (pairBitEnc natEnc rawGateListEnc)

private noncomputable def ptmClampGatesAux :
    PTM2 clStEnc rawGateListEnc (fun p => clampGatesAux p.1 p.2.1 p.2.2) := by
  let mXs := PTM2.fst natListBitEnc (pairBitEnc natEnc rawGateListEnc)
  let mR := PTM2.snd natListBitEnc (pairBitEnc natEnc rawGateListEnc)
  let mA := mR.comp (PTM2.fst natEnc rawGateListEnc)
  let mAcc := mR.comp (PTM2.snd natEnc rawGateListEnc)
  let mBit := (mA.comp PTM2.natMod2).comp PTM2.boolToNat
  let mGate : PTM2 clStEnc rawGateEnc
      (fun p => ((0, [(decide (p.2.1 % 2 = 1)).toNat]), [p.1.headD 0])) :=
    ((PTM2.const clStEnc natEnc 0).pair (mBit.comp (ptmSingleton natEnc))).pair
      ((mXs.comp (PTM2.listHeadD natEnc 0)).comp (ptmSingleton natEnc))
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond
    ((mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate)).comp (PTM2.inr clStEnc rawGateListEnc))
    (((mXs.comp (PTM2.listTail natEnc 0)).pair
      ((mA.comp PTM2.natShiftR1).pair ((mGate.pair mAcc).comp (PTM2.listCons rawGateEnc)))).comp
      (PTM2.inl clStEnc rawGateListEnc))
  exact PTM2.loop (fun p : clSt => clampGatesAux p.1 p.2.1 p.2.2) mStep
    (fun p0 q => clampGatesAux q.1 q.2.1 q.2.2 = clampGatesAux p0.1 p0.2.1 p0.2.2 ∧
      (natEnc q.2.1).length ≤ (natEnc p0.2.1).length ∧
      2 * (natListBitEnc q.1).length + (rawGateListEnc q.2.2).length + 40 * q.1.length ≤
        2 * (natListBitEnc p0.1).length + (rawGateListEnc p0.2.2).length + 40 * p0.1.length)
    (fun _ q => q.1.length)
    (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, ha, hbits⟩ => by
      cases hq : q.1 with
      | nil => simp; simpa [hq, clampGatesAux] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [hq, List.length_cons] at hbits
        simp only [natListBitEnc, rawGateListEnc] at hbits
        rw [listBitEnc_cons_len] at hbits
        have ha' : (natEnc (q.2.1 / 2)).length ≤ (natEnc p0.2.1).length :=
          le_trans (natEnc_length_mono (Nat.div_le_self _ _)) ha
        have hb0 : (natEnc (decide (q.2.1 % 2 = 1)).toNat).length ≤ 1 := by
          cases decide (q.2.1 % 2 = 1) <;> decide
        have hg : (rawGateEnc ((0, [(decide (q.2.1 % 2 = 1)).toNat]), [x])).length ≤
            2 * (natEnc x).length + 18 := by
          rw [rawGateEnc_len]
          have h0 : (natEnc 0).length = 0 := rfl
          simp only [natListBitEnc, listBitEnc_cons_len, listBitEnc_nil_len, h0]; omega
        refine ⟨⟨by simpa [hq, clampGatesAux] using hinv, ha', ?_⟩, by simp⟩
        simp only [natListBitEnc, rawGateListEnc, listBitEnc_cons_len]; omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1
      simp only [clStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨30, 1, fun p0 q ⟨_, ha, hbits⟩ => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1
      simp only [clStEnc, natListBitEnc, pairBitEnc_length, pow_one] at *; omega⟩
attribute [irreducible] ptmClampGatesAux

noncomputable def ptmClampConst :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natEnc)) rawStateEnc
      (fun p => rawClampConst p.1 p.2.1 p.2.2) := by
  let inE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natEnc)
  let mS := PTM2.fst rawStateEnc (pairBitEnc natListBitEnc natEnc)
  let mR := PTM2.snd rawStateEnc (pairBitEnc natListBitEnc natEnc)
  let mXs := mR.comp (PTM2.fst natListBitEnc natEnc)
  let mA := mR.comp (PTM2.snd natListBitEnc natEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mCond := (mA.pair (mXs.comp (PTM2.listLength natEnc 0))).comp ptmLtTwoPow
  let mNewGs := (mXs.pair (mA.pair (PTM2.listNil inE rawGateEnc))).comp ptmClampGatesAux
  let mYes := mNW.pair ((mGs.pair mNewGs).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  let mZeroGate : PTM2 inE rawGateEnc (fun p => ((1, []), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (1, [])).pair (mNW.comp (ptmSingleton natEnc))
  let mNo := (mNW.comp (PTM2.addConst 1)).pair
    ((mGs.pair (mZeroGate.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  exact (mCond.cond mYes mNo).weaken (fun _ => rfl)
attribute [irreducible] ptmClampConst

/-! ## Section 2: `rawEqBus` & `ptmEqBus` -/

def eqBusGatesAux : List ℕ → List ℕ → List RawGate → List RawGate
  | [], _, acc => acc.reverse
  | x :: xs, ys, acc => eqBusGatesAux xs ys.tail (((2, []), [x, ys.headD 0]) :: acc)

lemma eqBusGatesAux_eq (xs ys : List ℕ) (hlen : xs.length = ys.length) (acc : List RawGate) :
    eqBusGatesAux xs ys acc =
      acc.reverse ++ (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        gateSpecToRaw ⟨.eq2, [xs[j]'(List.mem_range.mp hj), ys[j]'(hlen ▸ List.mem_range.mp hj)]⟩) := by
  induction xs generalizing ys acc with
  | nil => simp [eqBusGatesAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [eqBusGatesAux, List.tail_cons, List.headD_cons, ih ys hlen,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i <;> simp [gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

def rawEqBus (s : RawState) (xs ys : List ℕ) : RawState :=
  (s.1, s.2 ++ eqBusGatesAux xs ys [])

lemma rawEqBus_eq (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    rawEqBus (stateToRaw s) xs ys = stateToRaw (eqBusGadget s xs ys hlen hxs hys) := by
  unfold rawEqBus eqBusGadget
  simp only [stateToRaw, CircuitState.addGates, List.map_append, eqBusGatesAux_eq xs ys hlen,
    List.reverse_nil, List.nil_append, List.map_map]
  rfl

private abbrev eqSt := List ℕ × (List ℕ × List RawGate)
private abbrev eqStEnc : eqSt → List Bool :=
  pairBitEnc natListBitEnc (pairBitEnc natListBitEnc rawGateListEnc)

private noncomputable def ptmEqBusGatesAux :
    PTM2 eqStEnc rawGateListEnc (fun p => eqBusGatesAux p.1 p.2.1 p.2.2) := by
  let mXs := PTM2.fst natListBitEnc (pairBitEnc natListBitEnc rawGateListEnc)
  let mR := PTM2.snd natListBitEnc (pairBitEnc natListBitEnc rawGateListEnc)
  let mYs := mR.comp (PTM2.fst natListBitEnc rawGateListEnc)
  let mAcc := mR.comp (PTM2.snd natListBitEnc rawGateListEnc)
  let mGate : PTM2 eqStEnc rawGateEnc (fun p => ((2, []), [p.1.headD 0, p.2.1.headD 0])) :=
    (PTM2.const eqStEnc (pairBitEnc natEnc natListBitEnc) (2, [])).pair
      (((mXs.comp (PTM2.listHeadD natEnc 0)).pair (mYs.comp (PTM2.listHeadD natEnc 0))).comp (ptmList2 natEnc))
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond
    ((mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate)).comp (PTM2.inr eqStEnc rawGateListEnc))
    (((mXs.comp (PTM2.listTail natEnc 0)).pair
      ((mYs.comp (PTM2.listTail natEnc 0)).pair ((mGate.pair mAcc).comp (PTM2.listCons rawGateEnc)))).comp
      (PTM2.inl eqStEnc rawGateListEnc))
  exact PTM2.loop (fun p : eqSt => eqBusGatesAux p.1 p.2.1 p.2.2) mStep
    (fun p0 q => eqBusGatesAux q.1 q.2.1 q.2.2 = eqBusGatesAux p0.1 p0.2.1 p0.2.2 ∧
      2 * (natListBitEnc q.1).length + 2 * (natListBitEnc q.2.1).length +
        (rawGateListEnc q.2.2).length + 50 * q.1.length ≤
        2 * (natListBitEnc p0.1).length + 2 * (natListBitEnc p0.2.1).length +
          (rawGateListEnc p0.2.2).length + 50 * p0.1.length)
    (fun _ q => q.1.length)
    (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hbits⟩ => by
      cases hq : q.1 with
      | nil => simp; simpa [hq, eqBusGatesAux] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [hq, List.length_cons] at hbits
        simp only [natListBitEnc, rawGateListEnc] at hbits
        rw [listBitEnc_cons_len] at hbits
        have h2 : (natEnc 2).length = 2 := by decide
        have h0 : (natEnc 0).length = 0 := rfl
        have hyb : 2 * (listBitEnc natEnc q.2.1.tail).length + 4 * (natEnc (q.2.1.headD 0)).length ≤
            2 * (listBitEnc natEnc q.2.1).length := by
          cases q.2.1 with
          | nil => simp [h0]
          | cons y ys => rw [List.tail_cons, List.headD_cons, listBitEnc_cons_len]; omega
        have hg : (rawGateEnc ((2, []), [x, q.2.1.headD 0])).length =
            18 + 2 * (natEnc x).length + 2 * (natEnc (q.2.1.headD 0)).length := by
          rw [rawGateEnc_len]
          simp only [natListBitEnc, listBitEnc_cons_len, listBitEnc_nil_len, h2]; omega
        refine ⟨⟨by simpa [hq, eqBusGatesAux] using hinv, ?_⟩, by simp⟩
        simp only [natListBitEnc, rawGateListEnc, listBitEnc_cons_len, hg]; omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1
      simp only [eqStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨40, 1, fun p0 q ⟨_, hbits⟩ => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1
      simp only [eqStEnc, natListBitEnc, pairBitEnc_length, pow_one] at *; omega⟩
attribute [irreducible] ptmEqBusGatesAux

noncomputable def ptmEqBus :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)) rawStateEnc
      (fun p => rawEqBus p.1 p.2.1 p.2.2) := by
  let inE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mS := PTM2.fst rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mR := PTM2.snd rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mXs := mR.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mYs := mR.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mNew := (mXs.pair (mYs.pair (PTM2.listNil inE rawGateEnc))).comp ptmEqBusGatesAux
  exact (mNW.pair ((mGs.pair mNew).comp (PTM2.listAppend rawGateEnc dummyRawGate))).weaken (fun _ => rfl)
attribute [irreducible] ptmEqBus

/-! ## Section 3: `rawAddCarry`, `ptmAddCarry`, `rawAdd`, `ptmAdd` -/

def addCarryGatesAux : List ℕ → List ℕ → List ℕ → ℕ → List RawGate → List RawGate
  | [], _, _, _, acc => acc.reverse
  | x :: xs, ys, zs, c, acc =>
    addCarryGatesAux xs ys.tail zs.tail (c + 1)
      (((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1]) :: acc)

lemma addCarryGatesAux_eq (xs ys zs : List ℕ) (hxy : xs.length = ys.length)
    (hxz : xs.length = zs.length) (c0 : ℕ) (acc : List RawGate) :
    addCarryGatesAux xs ys zs c0 acc =
      acc.reverse ++ (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        have hjW : j < xs.length := List.mem_range.mp hj
        gateSpecToRaw ⟨.fullAdder, [xs[j]'hjW, ys[j]'(hxy ▸ hjW), c0 + j, zs[j]'(hxz ▸ hjW), c0 + (j + 1)]⟩) := by
  induction xs generalizing ys zs c0 acc with
  | nil => simp [addCarryGatesAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hxz
      | cons z zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy hxz
        simp only [addCarryGatesAux, List.tail_cons, List.headD_cons, ih ys zs hxy hxz (c0 + 1),
          List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          cases i with
          | zero => simp [gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.getElem_range]
            change ((4, []), [xs[k]'(by simp at hi1; omega), ys[k]'(by simp at hi1; omega), c0 + 1 + k,
                zs[k]'(by simp at hi1; omega), c0 + 1 + (k + 1)]) =
              ((4, []), [xs[k]'(by simp at hi1; omega), ys[k]'(by simp at hi1; omega), c0 + (k + 1),
                zs[k]'(by simp at hi1; omega), c0 + (k + 1 + 1)])
            have h1 : c0 + 1 + k = c0 + (k + 1) := by omega
            have h2 : c0 + 1 + (k + 1) = c0 + (k + 1 + 1) := by omega
            rw [h1, h2]

def rawAddCarry (s : RawState) (xs ys zs : List ℕ) (γ : ℕ) : RawState :=
  let W := xs.length
  let bnd : List RawGate := [((0, [0]), [s.1]), ((2, []), [s.1 + W, γ])]
  (s.1 + (W + 1), s.2 ++ (bnd ++ addCarryGatesAux xs ys zs s.1 []))

lemma rawAddCarry_eq (s : CircuitState) (xs ys zs : List ℕ) (γ : ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) (hγ : γ < s.nWires) :
    rawAddCarry (stateToRaw s) xs ys zs γ =
      stateToRaw (addCarryGadget s xs ys zs γ hxy hxz hxs hys hzs hγ) := by
  unfold rawAddCarry addCarryGadget
  simp only [stateToRaw, CircuitState.addGates, List.map_append, addCarryGatesAux_eq xs ys zs hxy hxz,
    List.reverse_nil, List.nil_append, List.map_map]
  refine Prod.ext rfl ?_
  simp [allocBus, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

private abbrev acSt := (List ℕ × (List ℕ × List ℕ)) × (ℕ × List RawGate)
private abbrev acStEnc : acSt → List Bool :=
  pairBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
    (pairBitEnc natEnc rawGateListEnc)

private noncomputable def ptmAddCarryGatesAux :
    PTM2 acStEnc rawGateListEnc (fun p => addCarryGatesAux p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let rE := pairBitEnc natEnc rawGateListEnc
  let mB := PTM2.fst b3E rE; let mR := PTM2.snd b3E rE
  let mXs := mB.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mYZ := mB.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mYs := mYZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZs := mYZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mC := mR.comp (PTM2.fst natEnc rawGateListEnc)
  let mAcc := mR.comp (PTM2.snd natEnc rawGateListEnc)
  let mWires : PTM2 acStEnc natListBitEnc
      (fun p => [p.1.1.headD 0, p.1.2.1.headD 0, p.2.1, p.1.2.2.headD 0, p.2.1 + 1]) :=
    ((mXs.comp (PTM2.listHeadD natEnc 0)).pair
      (((mYs.comp (PTM2.listHeadD natEnc 0)).pair
        ((mC.pair (((mZs.comp (PTM2.listHeadD natEnc 0)).pair
          ((mC.comp (PTM2.addConst 1)).comp (ptmSingleton natEnc))).comp (PTM2.listCons natEnc))).comp
          (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc)
  let mGate : PTM2 acStEnc rawGateEnc
      (fun p => ((4, []), [p.1.1.headD 0, p.1.2.1.headD 0, p.2.1, p.1.2.2.headD 0, p.2.1 + 1])) :=
    (PTM2.const acStEnc (pairBitEnc natEnc natListBitEnc) (4, [])).pair mWires
  let mNext : PTM2 acStEnc acStEnc
      (fun p => ((p.1.1.tail, (p.1.2.1.tail, p.1.2.2.tail)),
        (p.2.1 + 1, ((4, []), [p.1.1.headD 0, p.1.2.1.headD 0, p.2.1, p.1.2.2.headD 0, p.2.1 + 1]) :: p.2.2))) :=
    ((mXs.comp (PTM2.listTail natEnc 0)).pair
      ((mYs.comp (PTM2.listTail natEnc 0)).pair (mZs.comp (PTM2.listTail natEnc 0)))).pair
      ((mC.comp (PTM2.addConst 1)).pair ((mGate.pair mAcc).comp (PTM2.listCons rawGateEnc)))
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond
    ((mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate)).comp (PTM2.inr acStEnc rawGateListEnc))
    (mNext.comp (PTM2.inl acStEnc rawGateListEnc))
  exact PTM2.loop (fun p : acSt => addCarryGatesAux p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) mStep
    (fun p0 q => addCarryGatesAux q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 =
        addCarryGatesAux p0.1.1 p0.1.2.1 p0.1.2.2 p0.2.1 p0.2.2 ∧
      q.2.1 + q.1.1.length = p0.2.1 + p0.1.1.length ∧
      2 * (natListBitEnc q.1.1).length + 2 * (natListBitEnc q.1.2.1).length +
        2 * (natListBitEnc q.1.2.2).length + (rawGateListEnc q.2.2).length +
        q.1.1.length * (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80) ≤
        2 * (natListBitEnc p0.1.1).length + 2 * (natListBitEnc p0.1.2.1).length +
          2 * (natListBitEnc p0.1.2.2).length + (rawGateListEnc p0.2.2).length +
          p0.1.1.length * (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80))
    (fun _ q => q.1.1.length)
    (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hsum, hbits⟩ => by
      cases hq : q.1.1 with
      | nil => simp; simpa [hq, addCarryGatesAux] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [hq, List.length_cons] at hsum hbits
        simp only [natListBitEnc, rawGateListEnc] at hbits
        rw [listBitEnc_cons_len] at hbits
        have h4 : (natEnc 4).length = 3 := by decide
        have h0 : (natEnc 0).length = 0 := rfl
        have hyb : 2 * (listBitEnc natEnc q.1.2.1.tail).length + 4 * (natEnc (q.1.2.1.headD 0)).length ≤
            2 * (listBitEnc natEnc q.1.2.1).length := by
          cases q.1.2.1 with
          | nil => simp [h0]
          | cons y ys => rw [List.tail_cons, List.headD_cons, listBitEnc_cons_len]; omega
        have hzb : 2 * (listBitEnc natEnc q.1.2.2.tail).length + 4 * (natEnc (q.1.2.2.headD 0)).length ≤
            2 * (listBitEnc natEnc q.1.2.2).length := by
          cases q.1.2.2 with
          | nil => simp [h0]
          | cons z zs => rw [List.tail_cons, List.headD_cons, listBitEnc_cons_len]; omega
        have hc1 : (natEnc q.2.1).length ≤ (natEnc (p0.2.1 + p0.1.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have hc2 : (natEnc (q.2.1 + 1)).length ≤ (natEnc (p0.2.1 + p0.1.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have hg : (rawGateEnc ((4, []), [x, q.1.2.1.headD 0, q.2.1, q.1.2.2.headD 0, q.2.1 + 1])).length =
            28 + 2 * (natEnc x).length + 2 * (natEnc (q.1.2.1.headD 0)).length +
              2 * (natEnc q.2.1).length + 2 * (natEnc (q.1.2.2.headD 0)).length +
              2 * (natEnc (q.2.1 + 1)).length := by
          rw [rawGateEnc_len]
          simp only [natListBitEnc, listBitEnc_cons_len, listBitEnc_nil_len, h4]; omega
        refine ⟨⟨by simpa [hq, addCarryGatesAux] using hinv, by omega, ?_⟩, by simp⟩
        simp only [natListBitEnc, rawGateListEnc, listBitEnc_cons_len, hg]
        have hmul : (xs.length + 1) * (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80) =
            xs.length * (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80) +
              (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80) := by ring
        omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1.1
      simp only [acStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨250, 2, fun p0 q ⟨_, hsum, hbits⟩ => by
      set L := (acStEnc p0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natListBitEnc p0.1.1).length + (natListBitEnc p0.1.2.1).length +
          (natListBitEnc p0.1.2.2).length + (natEnc p0.2.1).length + (rawGateListEnc p0.2.2).length + 4 ≤ L := by
        simp only [L, acStEnc, pairBitEnc_length]; omega
      have hlen : p0.1.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc p0.1.1; simp only [natListBitEnc] at h0; omega
      have hcb : (natEnc (p0.2.1 + p0.1.1.length + 1)).length ≤ 2 * L := by
        have h1 := natEnc_length_add_le (p0.2.1 + p0.1.1.length) 1
        have h2 := natEnc_length_add_le p0.2.1 p0.1.1.length
        have h3 := natEnc_length_le_self p0.1.1.length
        have h4 : (natEnc 1).length = 1 := rfl
        omega
      have hq21 : (natEnc q.2.1).length ≤ 2 * L :=
        le_trans (natEnc_length_mono (by omega)) hcb
      have hprod : p0.1.1.length * (8 * (natEnc (p0.2.1 + p0.1.1.length + 1)).length + 80) ≤
          (16 * L + 80) * L := by
        calc _ ≤ L * (8 * (2 * L) + 80) := Nat.mul_le_mul hlen (by omega)
          _ = (16 * L + 80) * L := by ring
      have hacc_le : 2 * (natListBitEnc q.1.1).length + 2 * (natListBitEnc q.1.2.1).length +
          2 * (natListBitEnc q.1.2.2).length + (rawGateListEnc q.2.2).length ≤ 100 * L ^ 2 := by
        nlinarith only [h0, hbits, hprod, hL1, hL2]
      have hsc : (acStEnc q).length + 1 ≤
          4 * (natListBitEnc q.1.1).length + 4 * (natListBitEnc q.1.2.1).length +
            2 * (natListBitEnc q.1.2.2).length + 2 * (natEnc q.2.1).length +
            (rawGateListEnc q.2.2).length + 20 := by
        simp only [acStEnc, pairBitEnc_length]; omega
      nlinarith only [hsc, hacc_le, hq21, hL1, hL2]⟩
attribute [irreducible] ptmAddCarryGatesAux

noncomputable def ptmAddCarry :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)) natEnc))
      rawStateEnc
      (fun p => rawAddCarry p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let inE := pairBitEnc rawStateEnc (pairBitEnc b3E natEnc)
  let mS := PTM2.fst rawStateEnc (pairBitEnc b3E natEnc)
  let mR := PTM2.snd rawStateEnc (pairBitEnc b3E natEnc)
  let mB := mR.comp (PTM2.fst b3E natEnc)
  let mG := mR.comp (PTM2.snd b3E natEnc)
  let mXs := mB.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let mNW1 := (mNW.pair (mW.comp (PTM2.addConst 1))).comp PTM2.natAdd
  let mG0 : PTM2 inE rawGateEnc (fun p => ((0, [0]), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (0, [0])).pair (mNW.comp (ptmSingleton natEnc))
  let mG1 : PTM2 inE rawGateEnc (fun p => ((2, []), [p.1.1 + p.2.1.1.length, p.2.2])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (2, [])).pair
      (((mNW.pair mW).comp PTM2.natAdd).pair mG |>.comp (ptmList2 natEnc))
  let mBnd := (mG0.pair mG1).comp (ptmList2 rawGateEnc)
  let mBody := (mB.pair (mNW.pair (PTM2.listNil inE rawGateEnc))).comp ptmAddCarryGatesAux
  let mAll := (mGs.pair ((mBnd.pair mBody).comp (PTM2.listAppend rawGateEnc dummyRawGate))).comp
    (PTM2.listAppend rawGateEnc dummyRawGate)
  exact (mNW1.pair mAll).weaken (fun _ => rfl)
attribute [irreducible] ptmAddCarry

def rawAdd (s : RawState) (xs ys zs : List ℕ) : RawState :=
  let γ := s.1
  let s2 : RawState := (s.1 + 1, s.2 ++ [((0, [0]), [γ])])
  rawAddCarry s2 xs ys zs γ

lemma rawAdd_eq (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    rawAdd (stateToRaw s) xs ys zs =
      stateToRaw (addGadget s xs ys zs hxy hxz hxs hys hzs) := by
  unfold rawAdd addGadget
  have hs2 : ((s.nWires + 1, s.gates.map gateSpecToRaw ++ [((0, [0]), [s.nWires])]) : RawState) =
      stateToRaw ((s.allocWire.2).addGate ⟨.constBit false, [s.allocWire.1]⟩
        (by simp [GateKind.arity])
        (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)) := by
    simp [stateToRaw, CircuitState.addGate, CircuitState.allocWire,
      gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
  change rawAddCarry (s.nWires + 1, s.gates.map gateSpecToRaw ++ [((0, [0]), [s.nWires])]) xs ys zs s.nWires = _
  rw [hs2]
  exact rawAddCarry_eq _ xs ys zs s.allocWire.1 hxy hxz _ _ _ _

noncomputable def ptmAdd :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)))
      rawStateEnc
      (fun p => rawAdd p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let inE := pairBitEnc rawStateEnc b3E
  let mS := PTM2.fst rawStateEnc b3E
  let mB := PTM2.snd rawStateEnc b3E
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mG0 : PTM2 inE rawGateEnc (fun p => ((0, [0]), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (0, [0])).pair (mNW.comp (ptmSingleton natEnc))
  let mS2 : PTM2 inE rawStateEnc (fun p => (p.1.1 + 1, p.1.2 ++ [((0, [0]), [p.1.1])])) :=
    (mNW.comp (PTM2.addConst 1)).pair
      ((mGs.pair (mG0.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  exact ((mS2.pair (mB.pair mNW)).comp ptmAddCarry).weaken (fun _ => rfl)
attribute [irreducible] ptmAdd

/-! ## Section 4: `rawOrder` & `ptmOrder` -/

def orderGatesAux (strict : Bool) : List ℕ → List ℕ → ℕ → ℕ → List RawGate → List RawGate
  | [], _, _, _, acc => acc.reverse
  | x :: xs, ys, e, l, acc =>
    orderGatesAux strict xs ys.tail (e + 1) (l + 1)
      (((5, [strict.toNat]), [x, ys.headD 0, e + 1, l + 1, e, l]) :: acc)

lemma orderGatesAux_eq (strict : Bool) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (e0 l0 : ℕ) (acc : List RawGate) :
    orderGatesAux strict xs ys e0 l0 acc =
      acc.reverse ++ (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        have hjW : j < xs.length := List.mem_range.mp hj
        gateSpecToRaw ⟨.orderStep strict,
          [xs[j]'hjW, ys[j]'(hlen ▸ hjW), e0 + (j + 1), l0 + (j + 1), e0 + j, l0 + j]⟩) := by
  induction xs generalizing ys e0 l0 acc with
  | nil => simp [orderGatesAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [orderGatesAux, List.tail_cons, List.headD_cons, ih ys hlen (e0 + 1) (l0 + 1),
        List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp [gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.getElem_range]
          change ((5, [strict.toNat]), [xs[k]'(by simp at hi1; omega), ys[k]'(by simp at hi1; omega),
              e0 + 1 + (k + 1), l0 + 1 + (k + 1), e0 + 1 + k, l0 + 1 + k]) =
            ((5, [strict.toNat]), [xs[k]'(by simp at hi1; omega), ys[k]'(by simp at hi1; omega),
              e0 + (k + 1 + 1), l0 + (k + 1 + 1), e0 + (k + 1), l0 + (k + 1)])
          have h1 : e0 + 1 + (k + 1) = e0 + (k + 1 + 1) := by omega
          have h2 : l0 + 1 + (k + 1) = l0 + (k + 1 + 1) := by omega
          have h3 : e0 + 1 + k = e0 + (k + 1) := by omega
          have h4 : l0 + 1 + k = l0 + (k + 1) := by omega
          rw [h1, h2, h3, h4]

def rawOrder (strict : Bool) (s : RawState) (xs ys : List ℕ) : RawState :=
  let W := xs.length
  let e0 := s.1
  let l0 := s.1 + (W + 1)
  let bnd : List RawGate :=
    [((0, [1]), [e0 + W]), ((0, [(!strict).toNat]), [l0 + W]), ((0, [1]), [l0])]
  (l0 + (W + 1), s.2 ++ (bnd ++ orderGatesAux strict xs ys e0 l0 []))

lemma rawOrder_eq (strict : Bool) (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    rawOrder strict (stateToRaw s) xs ys =
      stateToRaw (orderGadget strict s xs ys hlen hxs hys) := by
  unfold rawOrder orderGadget
  simp only [stateToRaw, CircuitState.addGates, List.map_append, orderGatesAux_eq strict xs ys hlen,
    List.reverse_nil, List.nil_append, List.map_map]
  refine Prod.ext rfl ?_
  simp [allocBus, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

private abbrev ordSt := (Bool × (List ℕ × List ℕ)) × ((ℕ × ℕ) × List RawGate)
private abbrev ordStEnc : ordSt → List Bool :=
  pairBitEnc (pairBitEnc boolBitEnc (pairBitEnc natListBitEnc natListBitEnc))
    (pairBitEnc nat2Enc rawGateListEnc)

private noncomputable def ptmOrderGatesAux :
    PTM2 ordStEnc rawGateListEnc (fun p => orderGatesAux p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let lE := pairBitEnc boolBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let rE := pairBitEnc nat2Enc rawGateListEnc
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mStrict := mL.comp (PTM2.fst boolBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mXY := mL.comp (PTM2.snd boolBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mXs := mXY.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mYs := mXY.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mEL := mR.comp (PTM2.fst nat2Enc rawGateListEnc)
  let mE := mEL.comp (PTM2.fst natEnc natEnc)
  let mL0 := mEL.comp (PTM2.snd natEnc natEnc)
  let mAcc := mR.comp (PTM2.snd nat2Enc rawGateListEnc)
  let mKind : PTM2 ordStEnc (pairBitEnc natEnc natListBitEnc) (fun p => (5, [p.1.1.toNat])) :=
    (PTM2.const ordStEnc natEnc 5).pair ((mStrict.comp PTM2.boolToNat).comp (ptmSingleton natEnc))
  let mWires : PTM2 ordStEnc natListBitEnc
      (fun p => [p.1.2.1.headD 0, p.1.2.2.headD 0, p.2.1.1 + 1, p.2.1.2 + 1, p.2.1.1, p.2.1.2]) :=
    ((mXs.comp (PTM2.listHeadD natEnc 0)).pair
      (((mYs.comp (PTM2.listHeadD natEnc 0)).pair
        (((mE.comp (PTM2.addConst 1)).pair
          (((mL0.comp (PTM2.addConst 1)).pair
            ((mE.pair (mL0.comp (ptmSingleton natEnc))).comp (PTM2.listCons natEnc))).comp
            (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))).comp
        (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc)
  let mGate := mKind.pair mWires
  let mNext :=
    (mStrict.pair ((mXs.comp (PTM2.listTail natEnc 0)).pair (mYs.comp (PTM2.listTail natEnc 0)))).pair
      (((mE.comp (PTM2.addConst 1)).pair (mL0.comp (PTM2.addConst 1))).pair
        ((mGate.pair mAcc).comp (PTM2.listCons rawGateEnc)))
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond
    ((mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate)).comp (PTM2.inr ordStEnc rawGateListEnc))
    (mNext.comp (PTM2.inl ordStEnc rawGateListEnc))
  exact PTM2.loop (fun p : ordSt => orderGatesAux p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2) mStep
    (fun p0 q => orderGatesAux q.1.1 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2 =
        orderGatesAux p0.1.1 p0.1.2.1 p0.1.2.2 p0.2.1.1 p0.2.1.2 p0.2.2 ∧
      q.2.1.1 + q.1.2.1.length = p0.2.1.1 + p0.1.2.1.length ∧
      q.2.1.2 + q.1.2.1.length = p0.2.1.2 + p0.1.2.1.length ∧
      2 * (natListBitEnc q.1.2.1).length + 2 * (natListBitEnc q.1.2.2).length +
        (rawGateListEnc q.2.2).length +
        q.1.2.1.length * (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
          8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120) ≤
        2 * (natListBitEnc p0.1.2.1).length + 2 * (natListBitEnc p0.1.2.2).length +
          (rawGateListEnc p0.2.2).length +
          p0.1.2.1.length * (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
            8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120))
    (fun _ q => q.1.2.1.length)
    (fun _ => ⟨rfl, rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hse, hsl, hbits⟩ => by
      cases hq : q.1.2.1 with
      | nil => simp; simpa [hq, orderGatesAux] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [hq, List.length_cons] at hse hsl hbits
        simp only [natListBitEnc, rawGateListEnc] at hbits
        rw [listBitEnc_cons_len] at hbits
        have h5 : (natEnc 5).length = 3 := by decide
        have h0 : (natEnc 0).length = 0 := rfl
        have hb1 : (natEnc q.1.1.toNat).length ≤ 1 := by cases q.1.1 <;> decide
        have hyb : 2 * (listBitEnc natEnc q.1.2.2.tail).length + 4 * (natEnc (q.1.2.2.headD 0)).length ≤
            2 * (listBitEnc natEnc q.1.2.2).length := by
          cases q.1.2.2 with
          | nil => simp [h0]
          | cons y ys => rw [List.tail_cons, List.headD_cons, listBitEnc_cons_len]; omega
        have he1 : (natEnc q.2.1.1).length ≤ (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have he2 : (natEnc (q.2.1.1 + 1)).length ≤ (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have hl1 : (natEnc q.2.1.2).length ≤ (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have hl2 : (natEnc (q.2.1.2 + 1)).length ≤ (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length :=
          natEnc_length_mono (by omega)
        have hg : (rawGateEnc ((5, [q.1.1.toNat]), [x, q.1.2.2.headD 0, q.2.1.1 + 1, q.2.1.2 + 1, q.2.1.1, q.2.1.2])).length ≤
            44 + 2 * (natEnc x).length + 2 * (natEnc (q.1.2.2.headD 0)).length +
              2 * (natEnc (q.2.1.1 + 1)).length + 2 * (natEnc (q.2.1.2 + 1)).length +
              2 * (natEnc q.2.1.1).length + 2 * (natEnc q.2.1.2).length := by
          rw [rawGateEnc_len]
          simp only [natListBitEnc, listBitEnc_cons_len, listBitEnc_nil_len, h5]; omega
        refine ⟨⟨by simpa [hq, orderGatesAux] using hinv, by omega, by omega, ?_⟩, by simp⟩
        simp only [natListBitEnc, rawGateListEnc, listBitEnc_cons_len]
        have hmul : (xs.length + 1) * (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
              8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120) =
            xs.length * (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
              8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120) +
            (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
              8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120) := by ring
        omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1.2.1
      simp only [ordStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨400, 2, fun p0 q ⟨_, hse, hsl, hbits⟩ => by
      set L := (ordStEnc p0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natListBitEnc p0.1.2.1).length + (natListBitEnc p0.1.2.2).length +
          (natEnc p0.2.1.1).length + (natEnc p0.2.1.2).length + (rawGateListEnc p0.2.2).length + 4 ≤ L := by
        simp only [L, ordStEnc, nat2Enc, pairBitEnc_length]; omega
      have hlen : p0.1.2.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc p0.1.2.1; simp only [natListBitEnc] at h0; omega
      have heb : (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length ≤ 2 * L := by
        have h1 := natEnc_length_add_le (p0.2.1.1 + p0.1.2.1.length) 1
        have h2 := natEnc_length_add_le p0.2.1.1 p0.1.2.1.length
        have h3 := natEnc_length_le_self p0.1.2.1.length
        have h4 : (natEnc 1).length = 1 := rfl
        omega
      have hlb : (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length ≤ 2 * L := by
        have h1 := natEnc_length_add_le (p0.2.1.2 + p0.1.2.1.length) 1
        have h2 := natEnc_length_add_le p0.2.1.2 p0.1.2.1.length
        have h3 := natEnc_length_le_self p0.1.2.1.length
        have h4 : (natEnc 1).length = 1 := rfl
        omega
      have hqe : (natEnc q.2.1.1).length ≤ 2 * L := le_trans (natEnc_length_mono (by omega)) heb
      have hql : (natEnc q.2.1.2).length ≤ 2 * L := le_trans (natEnc_length_mono (by omega)) hlb
      have hprod : p0.1.2.1.length * (8 * (natEnc (p0.2.1.1 + p0.1.2.1.length + 1)).length +
            8 * (natEnc (p0.2.1.2 + p0.1.2.1.length + 1)).length + 120) ≤ (32 * L + 120) * L := by
        calc _ ≤ L * (8 * (2 * L) + 8 * (2 * L) + 120) := Nat.mul_le_mul hlen (by omega)
          _ = (32 * L + 120) * L := by ring
      have hacc_le : 2 * (natListBitEnc q.1.2.1).length + 2 * (natListBitEnc q.1.2.2).length +
          (rawGateListEnc q.2.2).length ≤ 160 * L ^ 2 := by
        nlinarith only [h0, hbits, hprod, hL1, hL2]
      have hbl : (boolBitEnc q.1.1).length = 1 := by cases q.1.1 <;> rfl
      have hsc : (ordStEnc q).length + 1 ≤
          4 * (natListBitEnc q.1.2.1).length + 2 * (natListBitEnc q.1.2.2).length +
            4 * (natEnc q.2.1.1).length + 2 * (natEnc q.2.1.2).length +
            (rawGateListEnc q.2.2).length + 30 := by
        simp only [ordStEnc, nat2Enc, pairBitEnc_length, hbl]; omega
      nlinarith only [hsc, hacc_le, hqe, hql, hL1, hL2]⟩
attribute [irreducible] ptmOrderGatesAux

noncomputable def ptmOrder :
    PTM2 (pairBitEnc boolBitEnc (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)))
      rawStateEnc
      (fun p => rawOrder p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let rE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natListBitEnc)
  let inE := pairBitEnc boolBitEnc rE
  let mStrict := PTM2.fst boolBitEnc rE
  let mR := PTM2.snd boolBitEnc rE
  let mS := mR.comp (PTM2.fst rawStateEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mXY := mR.comp (PTM2.snd rawStateEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mXs := mXY.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let mW1 := mW.comp (PTM2.addConst 1)
  let mL0 := (mNW.pair mW1).comp PTM2.natAdd
  let mNWEnd := (mL0.pair mW1).comp PTM2.natAdd
  let mG0 : PTM2 inE rawGateEnc (fun p => ((0, [1]), [p.2.1.1 + p.2.2.1.length])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (0, [1])).pair
      (((mNW.pair mW).comp PTM2.natAdd).comp (ptmSingleton natEnc))
  let mG1 : PTM2 inE rawGateEnc
      (fun p => ((0, [(!p.1).toNat]), [p.2.1.1 + (p.2.2.1.length + 1) + p.2.2.1.length])) :=
    ((PTM2.const inE natEnc 0).pair
      (((mStrict.comp PTM2.boolNot).comp PTM2.boolToNat).comp (ptmSingleton natEnc))).pair
      (((mL0.pair mW).comp PTM2.natAdd).comp (ptmSingleton natEnc))
  let mG2 : PTM2 inE rawGateEnc (fun p => ((0, [1]), [p.2.1.1 + (p.2.2.1.length + 1)])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (0, [1])).pair (mL0.comp (ptmSingleton natEnc))
  let mBnd := (mG0.pair ((mG1.pair mG2).comp (ptmList2 rawGateEnc))).comp (PTM2.listCons rawGateEnc)
  let mBody := ((mStrict.pair mXY).pair ((mNW.pair mL0).pair (PTM2.listNil inE rawGateEnc))).comp
    ptmOrderGatesAux
  let mAll := (mGs.pair ((mBnd.pair mBody).comp (PTM2.listAppend rawGateEnc dummyRawGate))).comp
    (PTM2.listAppend rawGateEnc dummyRawGate)
  exact (mNWEnd.pair mAll).weaken (fun _ => rfl)
attribute [irreducible] ptmOrder

/-! ## Section 5: `rawRange` & `ptmRange`, `rawAffineShiftPos` & `ptmAffineShiftPos` -/

def rawRange (s : RawState) (xs : List ℕ) (A B : ℕ) : RawState :=
  let W := xs.length
  if decide (A ≤ B) && ltTwoPowBool A W then
    let aBus := (List.range W).map (fun i => s.1 + i)
    let s1 : RawState := (s.1 + W, s.2)
    let s2 := rawClampConst s1 aBus A
    let s3 := rawOrder false s2 aBus xs
    if ltTwoPowBool B W then
      let bBus := (List.range W).map (fun i => s3.1 + i)
      let s4 : RawState := (s3.1 + W, s3.2)
      let s5 := rawClampConst s4 bBus B
      rawOrder false s5 xs bBus
    else s3
  else (s.1 + 1, s.2 ++ [((1, []), [s.1])])

lemma rawRange_eq (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (A B : ℕ) :
    rawRange (stateToRaw s) xs A B = stateToRaw (rangeGadget s xs hxs A B) := by
  unfold rawRange rangeGadget
  dsimp only
  rw [ltTwoPowBool_eq_decide A xs.length, ltTwoPowBool_eq_decide B xs.length]
  by_cases hAB : A ≤ B ∧ A < 2 ^ xs.length
  · have hcond : (decide (A ≤ B) && decide (A < 2 ^ xs.length)) = true := by simp [hAB]
    rw [ite_eq_left hcond, dite_eq_left hAB]
    set aBus := (s.allocBus xs.length).1
    set s1 := (s.allocBus xs.length).2
    have ha_lt : ∀ w ∈ aBus, w < s1.nWires := fun w hw => (allocBus_bounds xs.length s w hw).2
    set s2 := clampConstGadget s1 aBus ha_lt A
    have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 aBus ha_lt A).1.1
    set s3 := leGadget s2 aBus xs (allocBus_length xs.length s)
      (fun w hw => lt_of_lt_of_le (ha_lt w hw) hs12)
      (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
    have hr1 : ((s.nWires + xs.length, s.gates.map gateSpecToRaw) : RawState) = stateToRaw s1 := rfl
    have hr2 : rawClampConst (stateToRaw s1) aBus A = stateToRaw s2 := rawClampConst_eq s1 aBus ha_lt A
    have hr3 : rawOrder false (stateToRaw s2) aBus xs = stateToRaw s3 :=
      rawOrder_eq false s2 aBus xs (allocBus_length xs.length s) _ _
    have haBus_eq : (List.range xs.length).map (fun i => s.nWires + i) = aBus := rfl
    change (if decide (B < 2 ^ xs.length) = true then
        let s3r := rawOrder false (rawClampConst (s.nWires + xs.length, s.gates.map gateSpecToRaw)
          ((List.range xs.length).map (fun i => s.nWires + i)) A)
          ((List.range xs.length).map (fun i => s.nWires + i)) xs
        rawOrder false (rawClampConst (s3r.1 + xs.length, s3r.2)
          ((List.range xs.length).map (fun i => s3r.1 + i)) B) xs
          ((List.range xs.length).map (fun i => s3r.1 + i))
      else rawOrder false (rawClampConst (s.nWires + xs.length, s.gates.map gateSpecToRaw)
          ((List.range xs.length).map (fun i => s.nWires + i)) A)
          ((List.range xs.length).map (fun i => s.nWires + i)) xs) = _
    rw [haBus_eq, hr1, hr2, hr3]
    by_cases hB : B < 2 ^ xs.length
    · rw [ite_eq_left (decide_eq_true hB), dite_eq_left hB]
      set bBus := (s3.allocBus xs.length).1
      set s4 := (s3.allocBus xs.length).2
      have hb_lt : ∀ w ∈ bBus, w < s4.nWires := fun w hw => (allocBus_bounds xs.length s3 w hw).2
      set s5 := clampConstGadget s4 bBus hb_lt B
      have hb_eq : (List.range xs.length).map (fun i => (stateToRaw s3).1 + i) = bBus := rfl
      have hr4 : (((stateToRaw s3).1 + xs.length, (stateToRaw s3).2) : RawState) = stateToRaw s4 := rfl
      dsimp only
      rw [hb_eq, hr4, rawClampConst_eq s4 bBus hb_lt B]
      exact rawOrder_eq false s5 xs bBus (allocBus_length xs.length s3).symm _ _
    · rw [ite_eq_right (by simp [hB]), dite_eq_right hB]
  · have hcond : ¬ ((decide (A ≤ B) && decide (A < 2 ^ xs.length)) = true) := by
      simp [hAB]
    rw [ite_eq_right hcond, dite_eq_right hAB]
    simp [stateToRaw, CircuitState.addGate, CircuitState.allocWire,
      gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

noncomputable def ptmRange :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc nat2Enc)) rawStateEnc
      (fun p => rawRange p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let inE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc nat2Enc)
  let mS := PTM2.fst rawStateEnc (pairBitEnc natListBitEnc nat2Enc)
  let mR := PTM2.snd rawStateEnc (pairBitEnc natListBitEnc nat2Enc)
  let mXs := mR.comp (PTM2.fst natListBitEnc nat2Enc)
  let mAB := mR.comp (PTM2.snd natListBitEnc nat2Enc)
  let mA := mAB.comp (PTM2.fst natEnc natEnc)
  let mB := mAB.comp (PTM2.snd natEnc natEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let mCond1 := ((mA.pair mB).comp PTM2.natLe |>.pair ((mA.pair mW).comp ptmLtTwoPow)).comp PTM2.boolAnd
  let mABus := (mNW.pair mXs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 := (mS1.pair (mABus.pair mA)).comp ptmClampConst
  let mS3 := ((PTM2.const inE boolBitEnc false).pair (mS2.pair (mABus.pair mXs))).comp ptmOrder
  let mS3NW := mS3.comp (PTM2.fst natEnc rawGateListEnc)
  let mS3Gs := mS3.comp (PTM2.snd natEnc rawGateListEnc)
  let mBBus := (mS3NW.pair mXs).comp ptmRangeFromLike
  let mS4 := ((mS3NW.pair mW).comp PTM2.natAdd).pair mS3Gs
  let mS5 := (mS4.pair (mBBus.pair mB)).comp ptmClampConst
  let mS6 := ((PTM2.const inE boolBitEnc false).pair (mS5.pair (mXs.pair mBBus))).comp ptmOrder
  let mYes := ((mB.pair mW).comp ptmLtTwoPow).cond mS6 mS3
  let mZeroGate : PTM2 inE rawGateEnc (fun p => ((1, []), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (1, [])).pair (mNW.comp (ptmSingleton natEnc))
  let mNo := (mNW.comp (PTM2.addConst 1)).pair
    ((mGs.pair (mZeroGate.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  exact (mCond1.cond mYes mNo).weaken (fun _ => rfl)
attribute [irreducible] ptmRange

def rawAffineShiftPos (s : RawState) (xs ys : List ℕ) (b : ℕ) : RawState :=
  let W := xs.length
  if ltTwoPowBool b W then
    let bBus := (List.range W).map (fun i => s.1 + i)
    let s1 : RawState := (s.1 + W, s.2)
    let s2 := rawClampConst s1 bBus b
    rawAdd s2 xs bBus ys
  else (s.1 + 1, s.2 ++ [((1, []), [s.1])])

lemma rawAffineShiftPos_eq (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (b : ℕ) :
    rawAffineShiftPos (stateToRaw s) xs ys b =
      stateToRaw (affineShiftGadget s xs ys hlen hxs hys (b : ℤ)) := by
  unfold rawAffineShiftPos affineShiftGadget
  dsimp only
  rw [ltTwoPowBool_eq_decide b xs.length]
  have hna : (b : ℤ).natAbs = b := Int.natAbs_natCast b
  have hnn : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  by_cases hb : b < 2 ^ xs.length
  · have hb' : (b : ℤ).natAbs < 2 ^ xs.length := by rwa [hna]
    rw [ite_eq_left (decide_eq_true hb), dite_eq_left hb', ite_eq_left hnn]
    set bBus := (s.allocBus xs.length).1
    set s1 := (s.allocBus xs.length).2
    have hb_lt : ∀ w ∈ bBus, w < s1.nWires := fun w hw => (allocBus_bounds xs.length s w hw).2
    have hr1 : ((s.nWires + xs.length, s.gates.map gateSpecToRaw) : RawState) = stateToRaw s1 := rfl
    have hb_eq : (List.range xs.length).map (fun i => s.nWires + i) = bBus := rfl
    change rawAdd (rawClampConst (s.nWires + xs.length, s.gates.map gateSpecToRaw)
      ((List.range xs.length).map (fun i => s.nWires + i)) b) xs
      ((List.range xs.length).map (fun i => s.nWires + i)) ys = _
    rw [hb_eq, hr1, rawClampConst_eq s1 bBus hb_lt b]
    simpa only [hna] using rawAdd_eq (clampConstGadget s1 bBus hb_lt b) xs bBus ys
      (allocBus_length xs.length s).symm hlen _ _ _
  · have hb' : ¬ ((b : ℤ).natAbs < 2 ^ xs.length) := by rwa [hna]
    rw [ite_eq_right (by simp [hb]), dite_eq_right hb']
    simp [stateToRaw, CircuitState.addGate, CircuitState.allocWire,
      gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

noncomputable def ptmAffineShiftPos :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) natEnc))
      rawStateEnc
      (fun p => rawAffineShiftPos p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let xyE := pairBitEnc natListBitEnc natListBitEnc
  let inE := pairBitEnc rawStateEnc (pairBitEnc xyE natEnc)
  let mS := PTM2.fst rawStateEnc (pairBitEnc xyE natEnc)
  let mR := PTM2.snd rawStateEnc (pairBitEnc xyE natEnc)
  let mXY := mR.comp (PTM2.fst xyE natEnc)
  let mB := mR.comp (PTM2.snd xyE natEnc)
  let mXs := mXY.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mYs := mXY.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let mBBus := (mNW.pair mXs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 := (mS1.pair (mBBus.pair mB)).comp ptmClampConst
  let mYes := (mS2.pair (mXs.pair (mBBus.pair mYs))).comp ptmAdd
  let mZeroGate : PTM2 inE rawGateEnc (fun p => ((1, []), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (1, [])).pair (mNW.comp (ptmSingleton natEnc))
  let mNo := (mNW.comp (PTM2.addConst 1)).pair
    ((mGs.pair (mZeroGate.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  exact (((mB.pair mW).comp ptmLtTwoPow).cond mYes mNo).weaken (fun _ => rfl)
attribute [irreducible] ptmAffineShiftPos

end PrimeDirichletTM2.TM2.SubexpLeastPrime
