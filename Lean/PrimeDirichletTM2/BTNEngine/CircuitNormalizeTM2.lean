import PrimeDirichletTM2.BTNEngine.CircuitEncoding

/-!
# Polynomial-Time `FinTM2` Fanout Normalization (`tmNormalizeFanout`)

Compiles `CircuitDesc.normalizeFanout : CircuitDesc → CircuitDesc` onto a deterministic `FinTM2`
machine `tmNormalizeFanout : TM2Spec circuitDescEnc circuitDescEnc CircuitDesc.normalizeFanout`
(`attribute [irreducible]`) running in `poly((circuitDescEnc D).length + 1)` time and space.

To ensure unconditional polynomial time even when `D.nWires` is encoded in binary with few edges,
`rawFindHighFanout` scans the flat wire-occurrence list `rawAllWires gs` (length `= D.edgeCount`)
and selects the minimum wire `w < D.nWires` with `4 ≤ wireFanout w`, proven equal to
`CircuitDesc.findHighFanoutWire`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: Pure Raw Fanout-Normalization Mirror & Exact Equivalence -/

def rawWireFanout (gs : List RawGate) (w : ℕ) : ℕ :=
  (gs.map (fun g => g.2.count w)).sum

lemma rawWireFanout_eq (D : CircuitDesc) (w : ℕ) :
    rawWireFanout (D.gates.map gateSpecToRaw) w = D.wireFanout w := by
  unfold rawWireFanout CircuitDesc.wireFanout; rw [List.map_map]; rfl

def rawAllWires (gs : List RawGate) : List ℕ := gs.flatMap Prod.snd

def rawMinHighAux (nWires : ℕ) (gs : List RawGate) : List ℕ → Bool × ℕ → Bool × ℕ
  | [], st => st
  | w :: ws, (found, best) =>
    let ok := decide (w < nWires) && decide (4 ≤ rawWireFanout gs w)
    let st' := if ok then (true, if found then min best w else w) else (found, best)
    rawMinHighAux nWires gs ws st'

def rawFindHighFanout (nWires : ℕ) (gs : List RawGate) : Bool × ℕ :=
  rawMinHighAux nWires gs (rawAllWires gs) (false, 0)

private lemma rawMinHighAux_spec (nWires : ℕ) (gs : List RawGate) (ws : List ℕ) :
    ∀ (found : Bool) (best : ℕ),
      (found = true → best < nWires ∧ 4 ≤ rawWireFanout gs best) →
      let res := rawMinHighAux nWires gs ws (found, best)
      (res.1 = false → found = false ∧ res.2 = best ∧ ∀ w ∈ ws, ¬ (w < nWires ∧ 4 ≤ rawWireFanout gs w)) ∧
      (res.1 = true → res.2 < nWires ∧ 4 ≤ rawWireFanout gs res.2 ∧
        (found = true → res.2 ≤ best) ∧
        (∀ w ∈ ws, w < nWires → 4 ≤ rawWireFanout gs w → res.2 ≤ w)) := by
  induction ws with
  | nil =>
    intro found best hb
    simp only [rawMinHighAux, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun hf => hf, fun ht => ⟨(hb ht).1, (hb ht).2, fun _ => le_rfl⟩⟩
  | cons a as ih =>
    intro found best hb
    dsimp only [rawMinHighAux]
    by_cases hok : a < nWires ∧ 4 ≤ rawWireFanout gs a
    · have hokb : (decide (a < nWires) && decide (4 ≤ rawWireFanout gs a)) = true := by simp [hok.1, hok.2]
      rw [hokb]; simp only [↓reduceIte]
      have hnew : true = true → (if found then min best a else a) < nWires ∧
          4 ≤ rawWireFanout gs (if found then min best a else a) := by
        intro _; cases found with
        | false => exact hok
        | true =>
          simp only [↓reduceIte]; by_cases hle : best ≤ a
          · rw [min_eq_left hle]; exact hb rfl
          · rw [min_eq_right (Nat.le_of_not_le hle)]; exact hok
      have hih := ih true (if found then min best a else a) hnew
      refine ⟨fun hf => ?_, fun ht => ?_⟩
      · have hcontra := (hih.1 hf).1; cases hcontra
      rcases hih.2 ht with ⟨h1, h2, h3, h4⟩; have h3' := h3 rfl
      refine ⟨h1, h2, fun hf => by subst hf; exact le_trans h3' (min_le_left _ _), fun w hw hlt h4w => ?_⟩
      rcases List.mem_cons.mp hw with rfl | has
      · cases found <;> [exact h3'; exact le_trans h3' (min_le_right _ _)]
      · exact h4 w has hlt h4w
    · have hokb : (decide (a < nWires) && decide (4 ≤ rawWireFanout gs a)) = false := by
        by_cases h1 : a < nWires
        · have h2 : ¬ 4 ≤ rawWireFanout gs a := fun h => hok ⟨h1, h⟩; simp [h1, h2]
        · simp [h1]
      rw [hokb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih found best hb
      refine ⟨fun hf => ⟨(hih.1 hf).1, (hih.1 hf).2.1, fun w hw => ?_⟩, fun ht => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | has; exact hok; exact (hih.1 hf).2.2 w has
      · rcases hih.2 ht with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, fun w hw hlt h4w => ?_⟩
        rcases List.mem_cons.mp hw with rfl | has
        · exact absurd ⟨hlt, h4w⟩ hok
        · exact h4 w has hlt h4w

private lemma findHighFanoutWire_go_spec (D : CircuitDesc) :
    ∀ k,
      (∀ w, k ≤ w → w < D.nWires → D.wireFanout w ≤ 3) ∧ CircuitDesc.findHighFanoutWire.go D k = none ∨
      ∃ w hw h4, CircuitDesc.findHighFanoutWire.go D k = some ⟨w, hw, h4⟩ ∧ k ≤ w ∧
        ∀ u, k ≤ u → u < w → D.wireFanout u ≤ 3 := by
  intro k
  induction hn : D.nWires - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    unfold CircuitDesc.findHighFanoutWire.go
    by_cases hk : k < D.nWires
    · rw [dite_eq_left hk]
      by_cases h4 : 4 ≤ D.wireFanout k
      · rw [dite_eq_left h4]; exact Or.inr ⟨k, hk, h4, rfl, le_rfl, fun _ h1 h2 => by omega⟩
      · rw [dite_eq_right h4]
        rcases ih (D.nWires - (k + 1)) (by omega) (k + 1) rfl with ⟨hnone, heq⟩ | ⟨w, hw, h4w, heq, hkw, hmin⟩
        · exact Or.inl ⟨fun w hkw' hw' => if he : w = k then by subst he; omega else hnone w (by omega) hw', heq⟩
        · exact Or.inr ⟨w, hw, h4w, heq, by omega, fun u hku huw => if he : u = k then by subst he; omega else hmin u (by omega) huw⟩
    · rw [dite_eq_right hk]; exact Or.inl ⟨fun _ _ _ => by omega, rfl⟩

lemma rawFindHighFanout_eq (D : CircuitDesc) :
    rawFindHighFanout D.nWires (D.gates.map gateSpecToRaw) =
      match D.findHighFanoutWire with
      | none => (false, 0)
      | some ⟨w, _, _⟩ => (true, w) := by
  have hspec := rawMinHighAux_spec D.nWires (D.gates.map gateSpecToRaw)
    (rawAllWires (D.gates.map gateSpecToRaw)) false 0 (fun h => by cases h)
  change (let res := rawFindHighFanout D.nWires (D.gates.map gateSpecToRaw); _) at hspec
  dsimp only at hspec
  set res := rawFindHighFanout D.nWires (D.gates.map gateSpecToRaw)
  rcases findHighFanoutWire_go_spec D 0 with ⟨hnone, heq⟩ | ⟨w, hw, h4, heq, _, hmin⟩
  · change D.findHighFanoutWire = none at heq; rw [heq]
    cases hres : res.1 with
    | false => exact Prod.ext hres (hspec.1 hres).2.1
    | true =>
      rcases hspec.2 hres with ⟨hlt, h4', _, _⟩
      have h4'' : 4 ≤ D.wireFanout res.2 := by rw [← rawWireFanout_eq]; exact h4'
      have := hnone res.2 (Nat.zero_le _) hlt; omega
  · change D.findHighFanoutWire = some ⟨w, hw, h4⟩ at heq; rw [heq]
    have hmem : w ∈ rawAllWires (D.gates.map gateSpecToRaw) := by
      unfold rawAllWires; rw [List.mem_flatMap]
      have hex : ∃ g ∈ D.gates, 0 < g.wires.count w := by
        by_contra hall; push Not at hall; unfold CircuitDesc.wireFanout at h4
        have hz : (D.gates.map (fun g => g.wires.count w)).sum = 0 :=
          List.sum_eq_zero fun x hx => by
            rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩; exact Nat.le_zero.mp (hall g hg)
        omega
      rcases hex with ⟨g, hg, hc⟩
      exact ⟨gateSpecToRaw g, List.mem_map.mpr ⟨g, hg, rfl⟩, List.count_pos_iff.mp hc⟩
    cases hres : res.1 with
    | false =>
      have hno := (hspec.1 hres).2.2 w hmem; rw [rawWireFanout_eq] at hno; exact absurd ⟨hw, h4⟩ hno
    | true =>
      rcases hspec.2 hres with ⟨hlt, h4', _, hle⟩
      have hle1 : res.2 ≤ w := hle w hmem hw (by rw [rawWireFanout_eq]; exact h4)
      have h4'' : 4 ≤ D.wireFanout res.2 := by rw [← rawWireFanout_eq]; exact h4'
      have hle2 : w ≤ res.2 := by by_contra hlt2; have := hmin res.2 (Nat.zero_le _) (by omega); omega
      exact Prod.ext hres (by dsimp only; omega)

def rawRewriteGates (w wNew : ℕ) : List RawGate → ℕ → List RawGate × ℕ
  | [], seen => ([], seen)
  | g :: gs, seen =>
    let (wires', seen1) := CircuitDesc.rewriteWiresFromThird w wNew g.2 seen
    let (gs', seen2) := rawRewriteGates w wNew gs seen1
    ((g.1, wires') :: gs', seen2)

lemma rawRewriteGates_eq (w wNew : ℕ) (gs : List GateSpec) (seen : ℕ) :
    rawRewriteGates w wNew (gs.map gateSpecToRaw) seen =
      ((CircuitDesc.rewriteGatesFromThird w wNew gs seen).1.map gateSpecToRaw,
       (CircuitDesc.rewriteGatesFromThird w wNew gs seen).2) := by
  induction gs generalizing seen with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, rawRewriteGates, CircuitDesc.rewriteGatesFromThird, gateSpecToRaw, ih]

def rawSplitWireOnce (C : RawCircuit) (w : ℕ) : RawCircuit :=
  ((C.1.1, C.1.2 + 1), (rawRewriteGates w C.1.2 C.2 0).1 ++ [((2, []), [w, C.1.2])])

lemma rawSplitWireOnce_eq (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) :
    rawSplitWireOnce (circuitDescToRaw D) w = circuitDescToRaw (D.splitWireOnce w hw) := by
  simp only [rawSplitWireOnce, circuitDescToRaw, CircuitDesc.splitWireOnce, rawRewriteGates_eq,
    List.map_append, List.map_singleton, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

/-! ## Section 2: Compiled `PTM2` Fanout-Splitting Subroutines -/

private noncomputable def ptmCountNatList :
    PTM2 (pairBitEnc natEnc natListBitEnc) natEnc (fun p => p.2.count p.1) := by
  let se := pairBitEnc natEnc (pairBitEnc natListBitEnc natEnc)
  let mW := PTM2.fst natEnc (pairBitEnc natListBitEnc natEnc)
  let mR := PTM2.snd natEnc (pairBitEnc natListBitEnc natEnc)
  let mXs := mR.comp (PTM2.fst natListBitEnc natEnc)
  let mAcc := mR.comp (PTM2.snd natListBitEnc natEnc)
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond (mAcc.comp (PTM2.inr se natEnc))
    ((mW.pair ((mXs.comp (PTM2.listTail natEnc 0)).pair
      ((((mXs.comp (PTM2.listHeadD natEnc 0)).pair mW).comp PTM2.natEq).cond
        (mAcc.comp (PTM2.addConst 1)) mAcc))).comp (PTM2.inl se natEnc))
  let lp := PTM2.loop (fun p : ℕ × (List ℕ × ℕ) => p.2.1.count p.1 + p.2.2) mStep
    (fun p0 q => q.1 = p0.1 ∧ q.2.1.count q.1 + q.2.2 = p0.2.1.count p0.1 + p0.2.2 ∧
      (natListBitEnc q.2.1).length ≤ (natListBitEnc p0.2.1).length)
    (fun _ q => q.2.1.length) (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨h1, hinv, hle⟩ => by
      cases hq2 : q.2.1 with
      | nil => simp; simpa [hq2] using hinv
      | cons a as =>
        dsimp only
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [natListBitEnc, hq2, listBitEnc_cons_len] at hle
        have hst : as.count q.1 + (if decide (a = q.1) = true then q.2.2 + 1 else q.2.2) = (a :: as).count q.1 + q.2.2 := by
          rw [List.count_cons]; by_cases h : a = q.1
          · simp [h]; omega
          · simp [h]
        refine ⟨⟨h1, ?_, by simp only [natListBitEnc]; omega⟩, by simp⟩
        change as.count q.1 + (if decide (a = q.1) = true then q.2.2 + 1 else q.2.2) = _
        rw [hst]; exact hq2 ▸ hinv)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.2.1
      simp only [natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨4, 1, fun p0 q ⟨h1, hinv, hle⟩ => by
      have := List.count_le_length (a := p0.1) (l := p0.2.1)
      have := listBitEnc_length_ge_two_mul natEnc p0.2.1
      have := natEnc_length_mono (show q.2.2 ≤ p0.2.1.length + p0.2.2 by omega)
      have := natEnc_length_add_le p0.2.1.length p0.2.2
      have := natEnc_length_le_self p0.2.1.length
      simp only [natListBitEnc, pairBitEnc_length, pow_one, h1] at hle ⊢; omega⟩
  exact (((PTM2.fst natEnc natListBitEnc).pair
    ((PTM2.snd natEnc natListBitEnc).pair (PTM2.const _ natEnc 0))).comp lp).weaken (fun p => by simp)

private noncomputable def tmCountNatList := ptmCountNatList.spec
private lemma polyTM2_countNatList : PolyTM2 tmCountNatList := ptmCountNatList.poly
attribute [irreducible] tmCountNatList

private noncomputable def ptmRawWireFanout :
    PTM2 (pairBitEnc natEnc rawGateListEnc) natEnc (fun p => rawWireFanout p.2 p.1) := by
  let se := pairBitEnc natEnc (pairBitEnc rawGateListEnc natEnc)
  let mW := PTM2.fst natEnc (pairBitEnc rawGateListEnc natEnc)
  let mR := PTM2.snd natEnc (pairBitEnc rawGateListEnc natEnc)
  let mGs := mR.comp (PTM2.fst rawGateListEnc natEnc)
  let mAcc := mR.comp (PTM2.snd rawGateListEnc natEnc)
  let mWir := (mGs.comp (PTM2.listHeadD rawGateEnc dummyRawGate)).comp
    (PTM2.snd (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mCnt : PTM2 _ _ _ := ⟨tmCountNatList, polyTM2_countNatList⟩
  let mStep := (mGs.comp (PTM2.listIsNil rawGateEnc)).cond (mAcc.comp (PTM2.inr se natEnc))
    ((mW.pair ((mGs.comp (PTM2.listTail rawGateEnc dummyRawGate)).pair
      ((mAcc.pair ((mW.pair mWir).comp mCnt)).comp PTM2.natAdd))).comp (PTM2.inl se natEnc))
  let lp := PTM2.loop (fun p : ℕ × (List RawGate × ℕ) => rawWireFanout p.2.1 p.1 + p.2.2) mStep
    (fun p0 q => q.1 = p0.1 ∧ rawWireFanout q.2.1 q.1 + q.2.2 = rawWireFanout p0.2.1 p0.1 + p0.2.2 ∧
      (rawGateListEnc q.2.1).length ≤ (rawGateListEnc p0.2.1).length)
    (fun _ q => q.2.1.length) (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨h1, hinv, hle⟩ => by
      cases hq2 : q.2.1 with
      | nil => simp; simpa [hq2, rawWireFanout] using hinv
      | cons g gs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [rawGateListEnc, hq2, listBitEnc_cons_len] at hle
        have hst : rawWireFanout gs q.1 + (q.2.2 + g.2.count q.1) = rawWireFanout (g :: gs) q.1 + q.2.2 := by
          simp only [rawWireFanout, List.map_cons, List.sum_cons]; omega
        exact ⟨⟨h1, by rw [hst]; exact hq2 ▸ hinv, by simp only [rawGateListEnc]; omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul rawGateEnc p0.2.1
      simp only [rawGateListEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨4, 1, fun p0 q ⟨h1, hinv, hle⟩ => by
      have hwf : rawWireFanout p0.2.1 p0.1 ≤ (p0.2.1.map (fun g => g.2.length)).sum := by
        unfold rawWireFanout; induction p0.2.1 with
        | nil => simp
        | cons g gs ih => simp only [List.map_cons, List.sum_cons]; have := List.count_le_length (a := p0.1) (l := g.2); omega
      have := rawEdgeCount_le_listBitEnc p0.2.1
      have := natEnc_length_mono (show q.2.2 ≤ (rawGateListEnc p0.2.1).length + p0.2.2 by omega)
      have := natEnc_length_add_le (rawGateListEnc p0.2.1).length p0.2.2
      have := natEnc_length_le_self (rawGateListEnc p0.2.1).length
      simp only [pairBitEnc_length, pow_one, h1]; omega⟩
  exact (((PTM2.fst natEnc rawGateListEnc).pair
    ((PTM2.snd natEnc rawGateListEnc).pair (PTM2.const _ natEnc 0))).comp lp).weaken (fun p => by simp)

private noncomputable def tmRawWireFanout := ptmRawWireFanout.spec
private lemma polyTM2_rawWireFanout : PolyTM2 tmRawWireFanout := ptmRawWireFanout.poly
attribute [irreducible] tmRawWireFanout

private noncomputable def ptmRawAllWires : PTM2 rawGateListEnc natListBitEnc rawAllWires := by
  let pe := pairBitEnc rawGateListEnc natListBitEnc
  let mF := PTM2.fst rawGateListEnc natListBitEnc; let mS := PTM2.snd rawGateListEnc natListBitEnc
  let mW := (mF.comp (PTM2.listHeadD rawGateEnc dummyRawGate)).comp
    (PTM2.snd (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mStep := (mF.comp (PTM2.listIsNil rawGateEnc)).cond (mS.comp (PTM2.inr pe natListBitEnc))
    (((mF.comp (PTM2.listTail rawGateEnc dummyRawGate)).pair
      ((mW.pair mS).comp (PTM2.listRevAppend natEnc 0))).comp (PTM2.inl pe natListBitEnc))
  let lp := PTM2.loop (fun p : List RawGate × List ℕ => (rawAllWires p.1).reverse ++ p.2) mStep
    (fun p0 q => (rawAllWires q.1).reverse ++ q.2 = (rawAllWires p0.1).reverse ++ p0.2 ∧
      (rawGateListEnc q.1).length + (natListBitEnc q.2).length ≤
        (rawGateListEnc p0.1).length + (natListBitEnc p0.2).length)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle⟩ => by
      cases hq1 : q.1 with
      | nil => simp; simpa [hq1, rawAllWires] using hinv
      | cons g gs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [rawGateListEnc, natListBitEnc, hq1, listBitEnc_cons_len, rawGateEnc_len] at hle
        exact ⟨⟨by simpa [hq1, rawAllWires, List.reverse_append, List.append_assoc] using hinv,
          by simp only [rawGateListEnc, natListBitEnc, listBitEnc_append_len, listBitEnc_reverse_len]; omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul rawGateEnc p0.1
      simp only [rawGateListEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨3, 1, fun p0 q ⟨_, hle⟩ => by simp only [pairBitEnc_length, pow_one]; omega⟩
  exact ((((PTM2.id rawGateListEnc).pair (PTM2.listNil rawGateListEnc natEnc)).comp lp).comp
    (PTM2.listRev natEnc 0)).weaken (fun gs => by simp)

private noncomputable def tmRawAllWires := ptmRawAllWires.spec
private lemma polyTM2_rawAllWires : PolyTM2 tmRawAllWires := ptmRawAllWires.poly
attribute [irreducible] tmRawAllWires

private abbrev findSt := (ℕ × List RawGate) × (List ℕ × (Bool × ℕ))
private abbrev findStEnc : findSt → List Bool :=
  pairBitEnc (pairBitEnc natEnc rawGateListEnc) (pairBitEnc natListBitEnc (pairBitEnc boolBitEnc natEnc))

private noncomputable def ptmFindStep :
    PTM2 findStEnc (sumBitEnc findStEnc (pairBitEnc boolBitEnc natEnc))
      (fun s => if s.2.1.isEmpty then .inr s.2.2
        else
          let w := s.2.1.headD 0
          let ok := decide (w < s.1.1) && decide (4 ≤ rawWireFanout s.1.2 w)
          let st' := if ok then (true, if s.2.2.1 then (if decide (s.2.2.2 ≤ w) then s.2.2.2 else w) else w) else s.2.2
          .inl (s.1, (s.2.1.tail, st'))) :=
  let pe1 := pairBitEnc natEnc rawGateListEnc; let peB := pairBitEnc boolBitEnc natEnc
  let pe2 := pairBitEnc natListBitEnc peB
  let m1 := PTM2.fst pe1 pe2; let m2 := PTM2.snd pe1 pe2
  let mN := m1.comp (PTM2.fst natEnc rawGateListEnc); let mGs := m1.comp (PTM2.snd natEnc rawGateListEnc)
  let mWs := m2.comp (PTM2.fst natListBitEnc peB); let mSt := m2.comp (PTM2.snd natListBitEnc peB)
  let mFound := mSt.comp (PTM2.fst boolBitEnc natEnc); let mBest := mSt.comp (PTM2.snd boolBitEnc natEnc)
  let mW := mWs.comp (PTM2.listHeadD natEnc 0)
  let mFan : PTM2 _ _ _ := ⟨tmRawWireFanout, polyTM2_rawWireFanout⟩
  let mOk := (((mW.pair mN).comp PTM2.natLt).pair
    (((PTM2.const findStEnc natEnc 4).pair ((mW.pair mGs).comp mFan)).comp PTM2.natLe)).comp PTM2.boolAnd
  let mMin := ((mBest.pair mW).comp PTM2.natLe).cond mBest mW
  let mSt' := mOk.cond ((PTM2.const findStEnc boolBitEnc true).pair (mFound.cond mMin mW)) mSt
  ((mWs.comp (PTM2.listIsNil natEnc)).cond (mSt.comp (PTM2.inr findStEnc peB))
    ((m1.pair ((mWs.comp (PTM2.listTail natEnc 0)).pair mSt')).comp (PTM2.inl findStEnc peB))).weaken (fun _ => rfl)

private noncomputable def tmFindStep := ptmFindStep.spec
private lemma polyTM2_findStep : PolyTM2 tmFindStep := ptmFindStep.poly
attribute [irreducible] tmFindStep

private noncomputable def ptmRawFindHighFanout :
    PTM2 (pairBitEnc natEnc rawGateListEnc) (pairBitEnc boolBitEnc natEnc)
      (fun p => rawFindHighFanout p.1 p.2) := by
  let pe1 := pairBitEnc natEnc rawGateListEnc; let peB := pairBitEnc boolBitEnc natEnc
  let lp := PTM2.loop (fun s : findSt => rawMinHighAux s.1.1 s.1.2 s.2.1 s.2.2)
    ⟨tmFindStep, polyTM2_findStep⟩
    (fun s0 q => q.1 = s0.1 ∧ rawMinHighAux q.1.1 q.1.2 q.2.1 q.2.2 = rawMinHighAux s0.1.1 s0.1.2 s0.2.1 s0.2.2 ∧
      (natListBitEnc q.2.1).length + (natEnc q.2.2.2).length ≤ (natListBitEnc s0.2.1).length + (natEnc s0.2.2.2).length)
    (fun _ q => q.2.1.length) (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun s0 q ⟨h1, hinv, hle⟩ => by
      cases hq2 : q.2.1 with
      | nil => simp; simpa [hq2, rawMinHighAux] using hinv
      | cons w ws =>
        dsimp only [List.isEmpty, List.tail, List.headD, Bool.false_eq_true, ↓reduceIte]
        simp only [natListBitEnc, hq2, listBitEnc_cons_len] at hle
        have hmin : (if decide (q.2.2.2 ≤ w) = true then q.2.2.2 else w) = min q.2.2.2 w := by
          by_cases h : q.2.2.2 ≤ w
          · simp [h]
          · simp [h, Nat.le_of_not_le]
        refine ⟨⟨h1, ?_, ?_⟩, by simp⟩
        · change rawMinHighAux q.1.1 q.1.2 ws
            (if (decide (w < q.1.1) && decide (4 ≤ rawWireFanout q.1.2 w)) = true then
              (true, if q.2.2.1 = true then if decide (q.2.2.2 ≤ w) = true then q.2.2.2 else w else w)
            else q.2.2) = _
          rw [hmin]; simpa only [hq2, rawMinHighAux, Prod.mk.eta] using hinv
        · change (listBitEnc natEnc ws).length +
            (natEnc (if (decide (w < q.1.1) && decide (4 ≤ rawWireFanout q.1.2 w)) = true then
              (true, if q.2.2.1 = true then if decide (q.2.2.2 ≤ w) = true then q.2.2.2 else w else w)
            else q.2.2).2).length ≤ (listBitEnc natEnc s0.2.1).length + (natEnc s0.2.2.2).length
          by_cases hok : (decide (w < q.1.1) && decide (4 ≤ rawWireFanout q.1.2 w)) = true
          · rw [ite_eq_left hok]
            by_cases hf : q.2.2.1 = true
            · rw [ite_eq_left hf]; split_ifs <;> (dsimp only; omega)
            · rw [ite_eq_right hf]; dsimp only; omega
          · rw [ite_eq_right hok]; omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul natEnc s0.2.1
      simp only [findStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨3, 1, fun s0 q ⟨h1, _, hle⟩ => by
      simp only [findStEnc, pairBitEnc_length, boolBitEnc, List.length_singleton, pow_one, h1]; omega⟩
  let mAW : PTM2 _ _ _ := ⟨tmRawAllWires, polyTM2_rawAllWires⟩
  exact ((PTM2.id pe1).pair (((PTM2.snd natEnc rawGateListEnc).comp mAW).pair (PTM2.const pe1 peB (false, 0)))).comp lp

private noncomputable def tmRawFindHighFanout := ptmRawFindHighFanout.spec
private lemma polyTM2_rawFindHighFanout : PolyTM2 tmRawFindHighFanout := ptmRawFindHighFanout.poly
attribute [irreducible] tmRawFindHighFanout

private def rwWiresLoopFn (w wNew : ℕ) : List ℕ → ℕ → List ℕ → List ℕ × ℕ
  | [], seen, acc => (acc.reverse, seen)
  | x :: xs, seen, acc =>
    if decide (x = w) then
      rwWiresLoopFn w wNew xs (seen + 1) ((if decide (seen < 2) then w else wNew) :: acc)
    else rwWiresLoopFn w wNew xs seen (x :: acc)

private lemma rwWiresLoopFn_eq (w wNew : ℕ) (xs : List ℕ) (seen : ℕ) (acc : List ℕ) :
    rwWiresLoopFn w wNew xs seen acc =
      (acc.reverse ++ (CircuitDesc.rewriteWiresFromThird w wNew xs seen).1,
       (CircuitDesc.rewriteWiresFromThird w wNew xs seen).2) := by
  induction xs generalizing seen acc with
  | nil => simp [rwWiresLoopFn, CircuitDesc.rewriteWiresFromThird]
  | cons x xs ih =>
    simp only [rwWiresLoopFn, CircuitDesc.rewriteWiresFromThird]
    by_cases hxw : x = w
    · simp only [hxw, decide_true, ↓reduceIte, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
      by_cases hs : seen < 2 <;> simp [hs]
    · simp only [hxw, decide_false, Bool.false_eq_true, ↓reduceIte, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev rwWiresSt := (ℕ × ℕ) × ((List ℕ × ℕ) × List ℕ)
private abbrev rwWiresStEnc : rwWiresSt → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc (pairBitEnc natListBitEnc natEnc) natListBitEnc)

private noncomputable def ptmRwWiresStep :
    PTM2 rwWiresStEnc (sumBitEnc rwWiresStEnc (pairBitEnc natListBitEnc natEnc))
      (fun s => if s.2.1.1.isEmpty then .inr (s.2.2.reverse, s.2.1.2)
        else
          let x := s.2.1.1.headD 0
          let eqW := decide (x = s.1.1)
          let sn' := if eqW then s.2.1.2 + 1 else s.2.1.2
          let x' := if eqW then (if decide (s.2.1.2 < 2) then s.1.1 else s.1.2) else x
          .inl (s.1, ((s.2.1.1.tail, sn'), x' :: s.2.2))) :=
  let peX := pairBitEnc natListBitEnc natEnc; let pe2 := pairBitEnc peX natListBitEnc
  let m1 := PTM2.fst nat2Enc pe2; let m2 := PTM2.snd nat2Enc pe2
  let mW := m1.comp (PTM2.fst natEnc natEnc); let mWN := m1.comp (PTM2.snd natEnc natEnc)
  let mXS := m2.comp (PTM2.fst peX natListBitEnc); let mAcc := m2.comp (PTM2.snd peX natListBitEnc)
  let mXs := mXS.comp (PTM2.fst natListBitEnc natEnc); let mSn := mXS.comp (PTM2.snd natListBitEnc natEnc)
  let mX := mXs.comp (PTM2.listHeadD natEnc 0); let mTl := mXs.comp (PTM2.listTail natEnc 0)
  let mEq := (mX.pair mW).comp PTM2.natEq
  let mLt2 := (mSn.pair (PTM2.const rwWiresStEnc natEnc 2)).comp PTM2.natLt
  let mSn' := mEq.cond (mSn.comp (PTM2.addConst 1)) mSn
  let mX' := mEq.cond (mLt2.cond mW mWN) mX
  let mAcc' := (mX'.pair mAcc).comp (PTM2.listCons natEnc)
  ((mXs.comp (PTM2.listIsNil natEnc)).cond
    (((mAcc.comp (PTM2.listRev natEnc 0)).pair mSn).comp (PTM2.inr rwWiresStEnc peX))
    ((m1.pair ((mTl.pair mSn').pair mAcc')).comp (PTM2.inl rwWiresStEnc peX))).weaken (fun _ => rfl)

private noncomputable def tmRwWiresStep := ptmRwWiresStep.spec
private lemma polyTM2_rwWiresStep : PolyTM2 tmRwWiresStep := ptmRwWiresStep.poly
attribute [irreducible] tmRwWiresStep

private noncomputable def ptmRawRewriteWires :
    PTM2 (pairBitEnc nat2Enc (pairBitEnc natListBitEnc natEnc)) (pairBitEnc natListBitEnc natEnc)
      (fun p => CircuitDesc.rewriteWiresFromThird p.1.1 p.1.2 p.2.1 p.2.2) := by
  let peX := pairBitEnc natListBitEnc natEnc
  let lp := PTM2.loop (fun s : rwWiresSt => rwWiresLoopFn s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2)
    ⟨tmRwWiresStep, polyTM2_rwWiresStep⟩
    (fun s0 q => q.1 = s0.1 ∧
      rwWiresLoopFn q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2 = rwWiresLoopFn s0.1.1 s0.1.2 s0.2.1.1 s0.2.1.2 s0.2.2 ∧
      q.2.1.1.length ≤ s0.2.1.1.length ∧
      q.2.1.2 ≤ s0.2.1.2 + (s0.2.1.1.length - q.2.1.1.length) ∧
      (natListBitEnc q.2.1.1).length + (natListBitEnc q.2.2).length +
          2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * q.2.1.1.length ≤
        (natListBitEnc s0.2.1.1).length + (natListBitEnc s0.2.2).length +
          2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * s0.2.1.1.length)
    (fun _ q => q.2.1.1.length) (fun _ => ⟨rfl, rfl, le_rfl, by omega, le_rfl⟩)
    (fun s0 q ⟨h1, hinv, hlen, hsn, hbits⟩ => by
      cases hq : q.2.1.1 with
      | nil => simp; simpa [hq, rwWiresLoopFn] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [natListBitEnc, hq, listBitEnc_cons_len, List.length_cons] at hbits hlen hsn
        refine ⟨⟨h1, ?_, by omega, ?_, ?_⟩, by simp⟩
        · by_cases hx : x = q.1.1 <;> simp [hx, hq, rwWiresLoopFn] at hinv ⊢ <;> exact hinv
        · by_cases hx : x = q.1.1 <;> simp only [hx, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
        · simp only [natListBitEnc, listBitEnc_cons_len, h1]
          have hmul : 2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (xs.length + 1) =
              2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * xs.length +
                2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) := by ring
          by_cases hx : x = s0.1.1
          · simp only [hx, decide_true, ↓reduceIte]; split_ifs <;> omega
          · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]; omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1
      simp only [rwWiresStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨50, 2, fun s0 q ⟨h1, _, hlen, hsn, hbits⟩ => by
      set L := (rwWiresStEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc s0.1.1).length + (natEnc s0.1.2).length + (natListBitEnc s0.2.1.1).length +
          (natEnc s0.2.1.2).length + (natListBitEnc s0.2.2).length + 4 ≤ 2 * L := by
        simp only [L, rwWiresStEnc, pairBitEnc_length]; omega
      have hlen0 : s0.2.1.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1; simp only [natListBitEnc] at h0; omega
      have hsnL : (natEnc q.2.1.2).length ≤ 2 * L := by
        have := natEnc_length_mono (show q.2.1.2 ≤ s0.2.1.2 + s0.2.1.1.length by omega)
        have := natEnc_length_add_le s0.2.1.2 s0.2.1.1.length
        have := natEnc_length_le_self s0.2.1.1.length; omega
      have hprod : 2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * s0.2.1.1.length ≤ 4 * L ^ 2 := by
        have hB : (natEnc s0.1.1).length + (natEnc s0.1.2).length + 2 ≤ 2 * L := by omega
        nlinarith only [hB, hlen0]
      have hqb : (natListBitEnc q.2.1.1).length + (natListBitEnc q.2.2).length ≤ 2 * L + 4 * L ^ 2 := by omega
      change (rwWiresStEnc q).length + 1 ≤ 50 * L ^ 2
      simp only [rwWiresStEnc, pairBitEnc_length, h1]; omega⟩
  exact (((PTM2.fst nat2Enc peX).pair ((PTM2.snd nat2Enc peX).pair (PTM2.listNil _ natEnc))).comp lp).weaken
    (fun p => by simp [rwWiresLoopFn_eq])

private noncomputable def tmRawRewriteWires := ptmRawRewriteWires.spec
private lemma polyTM2_rawRewriteWires : PolyTM2 tmRawRewriteWires := ptmRawRewriteWires.poly
attribute [irreducible] tmRawRewriteWires

private def rwGatesLoopFn (w wNew : ℕ) : List RawGate → ℕ → List RawGate → List RawGate × ℕ
  | [], seen, acc => (acc.reverse, seen)
  | g :: gs, seen, acc =>
    let rw1 := CircuitDesc.rewriteWiresFromThird w wNew g.2 seen
    rwGatesLoopFn w wNew gs rw1.2 ((g.1, rw1.1) :: acc)

private lemma rwGatesLoopFn_eq (w wNew : ℕ) (gs : List RawGate) (seen : ℕ) (acc : List RawGate) :
    rwGatesLoopFn w wNew gs seen acc =
      (acc.reverse ++ (rawRewriteGates w wNew gs seen).1, (rawRewriteGates w wNew gs seen).2) := by
  induction gs generalizing seen acc with
  | nil => simp [rwGatesLoopFn, rawRewriteGates]
  | cons g gs ih =>
    simp only [rwGatesLoopFn, rawRewriteGates, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma rewriteWiresFromThird_bitlen_le (w wNew : ℕ) (xs : List ℕ) (seen : ℕ) :
    (natListBitEnc (CircuitDesc.rewriteWiresFromThird w wNew xs seen).1).length ≤
      (natListBitEnc xs).length + 2 * ((natEnc w).length + (natEnc wNew).length + 2) * xs.length := by
  induction xs generalizing seen with
  | nil => simp [CircuitDesc.rewriteWiresFromThird, natListBitEnc, listBitEnc]
  | cons x xs ih =>
    simp only [CircuitDesc.rewriteWiresFromThird, List.length_cons]
    have hih := ih (seen + 1); have hih0 := ih seen
    have hmul : 2 * ((natEnc w).length + (natEnc wNew).length + 2) * (xs.length + 1) =
        2 * ((natEnc w).length + (natEnc wNew).length + 2) * xs.length +
          2 * ((natEnc w).length + (natEnc wNew).length + 2) := by ring
    by_cases hxw : x = w
    · simp only [hxw, ↓reduceIte, natListBitEnc, listBitEnc_cons_len] at hih ⊢
      split_ifs <;> omega
    · simp only [hxw, ↓reduceIte, natListBitEnc, listBitEnc_cons_len] at hih0 ⊢; omega

private abbrev rwGatesSt := (ℕ × ℕ) × ((List RawGate × ℕ) × List RawGate)
private abbrev rwGatesStEnc : rwGatesSt → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc (pairBitEnc rawGateListEnc natEnc) rawGateListEnc)

private noncomputable def ptmRwGatesStep :
    PTM2 rwGatesStEnc (sumBitEnc rwGatesStEnc (pairBitEnc rawGateListEnc natEnc))
      (fun s => if s.2.1.1.isEmpty then .inr (s.2.2.reverse, s.2.1.2)
        else
          let g := s.2.1.1.headD dummyRawGate
          let rw1 := CircuitDesc.rewriteWiresFromThird s.1.1 s.1.2 g.2 s.2.1.2
          .inl (s.1, ((s.2.1.1.tail, rw1.2), (g.1, rw1.1) :: s.2.2))) :=
  let peG := pairBitEnc rawGateListEnc natEnc; let pe2 := pairBitEnc peG rawGateListEnc
  let m1 := PTM2.fst nat2Enc pe2; let m2 := PTM2.snd nat2Enc pe2
  let mGS := m2.comp (PTM2.fst peG rawGateListEnc); let mAcc := m2.comp (PTM2.snd peG rawGateListEnc)
  let mGs := mGS.comp (PTM2.fst rawGateListEnc natEnc); let mSn := mGS.comp (PTM2.snd rawGateListEnc natEnc)
  let mHd := mGs.comp (PTM2.listHeadD rawGateEnc dummyRawGate)
  let mTl := mGs.comp (PTM2.listTail rawGateEnc dummyRawGate)
  let mK := mHd.comp (PTM2.fst (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mW := mHd.comp (PTM2.snd (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mRw := (m1.pair (mW.pair mSn)).comp ⟨tmRawRewriteWires, polyTM2_rawRewriteWires⟩
  let mG' := mK.pair (mRw.comp (PTM2.fst natListBitEnc natEnc))
  let mSn' := mRw.comp (PTM2.snd natListBitEnc natEnc)
  let mAcc' := (mG'.pair mAcc).comp (PTM2.listCons rawGateEnc)
  ((mGs.comp (PTM2.listIsNil rawGateEnc)).cond
    (((mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate)).pair mSn).comp (PTM2.inr rwGatesStEnc peG))
    ((m1.pair ((mTl.pair mSn').pair mAcc')).comp (PTM2.inl rwGatesStEnc peG))).weaken (fun _ => rfl)

private noncomputable def tmRwGatesStep := ptmRwGatesStep.spec
private lemma polyTM2_rwGatesStep : PolyTM2 tmRwGatesStep := ptmRwGatesStep.poly
attribute [irreducible] tmRwGatesStep

private noncomputable def ptmRawRewriteGates :
    PTM2 (pairBitEnc nat2Enc (pairBitEnc rawGateListEnc natEnc)) (pairBitEnc rawGateListEnc natEnc)
      (fun p => rawRewriteGates p.1.1 p.1.2 p.2.1 p.2.2) := by
  let peG := pairBitEnc rawGateListEnc natEnc
  let lp := PTM2.loop (fun s : rwGatesSt => rwGatesLoopFn s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2)
    ⟨tmRwGatesStep, polyTM2_rwGatesStep⟩
    (fun s0 q => q.1 = s0.1 ∧
      rwGatesLoopFn q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2 = rwGatesLoopFn s0.1.1 s0.1.2 s0.2.1.1 s0.2.1.2 s0.2.2 ∧
      (q.2.1.1.map (fun g => g.2.length)).sum ≤ (s0.2.1.1.map (fun g => g.2.length)).sum ∧
      q.2.1.2 ≤ s0.2.1.2 + ((s0.2.1.1.map (fun g => g.2.length)).sum - (q.2.1.1.map (fun g => g.2.length)).sum) ∧
      (rawGateListEnc q.2.1.1).length + (rawGateListEnc q.2.2).length +
          4 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (q.2.1.1.map (fun g => g.2.length)).sum ≤
        (rawGateListEnc s0.2.1.1).length + (rawGateListEnc s0.2.2).length +
          4 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (s0.2.1.1.map (fun g => g.2.length)).sum)
    (fun _ q => q.2.1.1.length) (fun _ => ⟨rfl, rfl, le_rfl, by omega, le_rfl⟩)
    (fun s0 q ⟨h1, hinv, hsum, hsn, hbits⟩ => by
      cases hq : q.2.1.1 with
      | nil => simp; simpa [hq, rwGatesLoopFn] using hinv
      | cons g gs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [rawGateListEnc, hq, List.map_cons, List.sum_cons, listBitEnc_cons_len] at hsum hsn hbits
        have hseen := CircuitDesc.rewriteWiresFromThird_seen q.1.1 q.1.2 g.2 q.2.1.2
        have hcnt := List.count_le_length (a := q.1.1) (l := g.2)
        have hwl := rewriteWiresFromThird_bitlen_le q.1.1 q.1.2 g.2 q.2.1.2
        refine ⟨⟨h1, by simpa [hq, rwGatesLoopFn] using hinv, by omega, by omega, ?_⟩, by simp⟩
        simp only [rawGateListEnc, listBitEnc_cons_len, rawGateEnc_len]
        have hrg := rawGateEnc_len g
        have hq1 : q.1.1 = s0.1.1 := congrArg Prod.fst h1
        have hq2 : q.1.2 = s0.1.2 := congrArg Prod.snd h1
        simp only [hq1, hq2] at hwl ⊢
        have hmul : 4 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (g.2.length + (gs.map (fun g => g.2.length)).sum) =
            2 * (2 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * g.2.length) +
              4 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (gs.map (fun g => g.2.length)).sum := by ring
        omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul rawGateEnc s0.2.1.1
      simp only [rwGatesStEnc, rawGateListEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨80, 2, fun s0 q ⟨h1, _, hsum, hsn, hbits⟩ => by
      set L := (rwGatesStEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc s0.1.1).length + (natEnc s0.1.2).length + (rawGateListEnc s0.2.1.1).length +
          (natEnc s0.2.1.2).length + (rawGateListEnc s0.2.2).length + 4 ≤ 2 * L := by
        simp only [L, rwGatesStEnc, pairBitEnc_length]; omega
      have hedg : (s0.2.1.1.map (fun g => g.2.length)).sum ≤ L := by have := rawEdgeCount_le_listBitEnc s0.2.1.1; omega
      have hsnL : (natEnc q.2.1.2).length ≤ 2 * L := by
        have := natEnc_length_mono (show q.2.1.2 ≤ s0.2.1.2 + (s0.2.1.1.map (fun g => g.2.length)).sum by omega)
        have := natEnc_length_add_le s0.2.1.2 (s0.2.1.1.map (fun g => g.2.length)).sum
        have := natEnc_length_le_self (s0.2.1.1.map (fun g => g.2.length)).sum; omega
      have hprod : 4 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) * (s0.2.1.1.map (fun g => g.2.length)).sum ≤ 8 * L ^ 2 := by
        have hB : (natEnc s0.1.1).length + (natEnc s0.1.2).length + 2 ≤ 2 * L := by omega
        nlinarith only [hB, hedg]
      have hqb : (rawGateListEnc q.2.1.1).length + (rawGateListEnc q.2.2).length ≤ 2 * L + 8 * L ^ 2 := by omega
      change (rwGatesStEnc q).length + 1 ≤ 80 * L ^ 2
      simp only [rwGatesStEnc, pairBitEnc_length, h1]; omega⟩
  exact (((PTM2.fst nat2Enc peG).pair ((PTM2.snd nat2Enc peG).pair (PTM2.listNil _ rawGateEnc))).comp lp).weaken
    (fun p => by simp [rwGatesLoopFn_eq])

private noncomputable def tmRawRewriteGates := ptmRawRewriteGates.spec
private lemma polyTM2_rawRewriteGates : PolyTM2 tmRawRewriteGates := ptmRawRewriteGates.poly
attribute [irreducible] tmRawRewriteGates

private noncomputable def ptmRawSplitWireOnce :
    PTM2 (pairBitEnc rawCircuitEnc natEnc) rawCircuitEnc (fun p => rawSplitWireOnce p.1 p.2) :=
  let mC := PTM2.fst rawCircuitEnc natEnc; let mW := PTM2.snd rawCircuitEnc natEnc
  let mPN := mC.comp (PTM2.fst nat2Enc rawGateListEnc); let mGs := mC.comp (PTM2.snd nat2Enc rawGateListEnc)
  let mP := mPN.comp (PTM2.fst natEnc natEnc); let mN := mPN.comp (PTM2.snd natEnc natEnc)
  let mRw := ((mW.pair mN).pair (mGs.pair (PTM2.const _ natEnc 0))).comp ⟨tmRawRewriteGates, polyTM2_rawRewriteGates⟩
  let mEqGate := (PTM2.const (pairBitEnc rawCircuitEnc natEnc) (pairBitEnc natEnc natListBitEnc) (2, [])).pair
    ((mW.pair ((mN.pair (PTM2.listNil _ natEnc)).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))
  let mTail := (mEqGate.pair (PTM2.listNil _ rawGateEnc)).comp (PTM2.listCons rawGateEnc)
  (mP.pair (mN.comp (PTM2.addConst 1))).pair
    (((mRw.comp (PTM2.fst rawGateListEnc natEnc)).pair mTail).comp (PTM2.listAppend rawGateEnc dummyRawGate))

private noncomputable def tmRawSplitWireOnce := ptmRawSplitWireOnce.spec
private lemma polyTM2_rawSplitWireOnce : PolyTM2 tmRawSplitWireOnce := ptmRawSplitWireOnce.poly
attribute [irreducible] tmRawSplitWireOnce

/-! ## Section 3: Compiled `tmNormalizeFanout` -/

private lemma circuitDescEnc_splitWireOnce_le (D : CircuitDesc) (w : ℕ) (hw : w < D.nWires) :
    (circuitDescEnc (D.splitWireOnce w hw)).length ≤
      (circuitDescEnc D).length + 10 * ((natEnc D.nWires).length + 4) * (D.edgeCount + 2) := by
  have hrew : ∀ (gs : List GateSpec) (seen : ℕ),
      (rawGateListEnc ((CircuitDesc.rewriteGatesFromThird w D.nWires gs seen).1.map gateSpecToRaw)).length ≤
        (rawGateListEnc (gs.map gateSpecToRaw)).length +
          4 * ((natEnc w).length + (natEnc D.nWires).length + 2) * (gs.map (fun g => g.wires.length)).sum := by
    intro gs; induction gs with
    | nil => intro _; simp [CircuitDesc.rewriteGatesFromThird, rawGateListEnc, listBitEnc]
    | cons g gs ih =>
      intro seen
      simp only [CircuitDesc.rewriteGatesFromThird, rawGateListEnc, List.map_cons, listBitEnc_cons_len, List.sum_cons] at ih ⊢
      have hih := ih (CircuitDesc.rewriteWiresFromThird w D.nWires g.wires seen).2
      have hwl := rewriteWiresFromThird_bitlen_le w D.nWires g.wires seen
      have hrg1 := rawGateEnc_len (gateSpecToRaw ⟨g.kind, (CircuitDesc.rewriteWiresFromThird w D.nWires g.wires seen).1⟩)
      have hrg2 := rawGateEnc_len (gateSpecToRaw g)
      dsimp only [gateSpecToRaw] at hrg1 hrg2 ⊢
      have hmul : 4 * ((natEnc w).length + (natEnc D.nWires).length + 2) * (g.wires.length + (gs.map (fun g => g.wires.length)).sum) =
          2 * (2 * ((natEnc w).length + (natEnc D.nWires).length + 2) * g.wires.length) +
            4 * ((natEnc w).length + (natEnc D.nWires).length + 2) * (gs.map (fun g => g.wires.length)).sum := by ring
      omega
  have hwn : (natEnc w).length ≤ (natEnc D.nWires).length := natEnc_length_mono (le_of_lt hw)
  have hns : (natEnc (D.nWires + 1)).length ≤ (natEnc D.nWires).length + 1 := natEnc_length_succ_le D.nWires
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len, CircuitDesc.splitWireOnce,
    rawGateListEnc, List.map_append, List.map_singleton, listBitEnc_append_len, listBitEnc_cons_len, listBitEnc_nil_len]
  have h1 := hrew D.gates 0; simp only [rawGateListEnc] at h1
  have heq_len : (rawGateEnc (gateSpecToRaw ⟨.eq2, [w, D.nWires]⟩)).length ≤ 18 + 4 * (natEnc D.nWires).length := by
    rw [rawGateEnc_len]; simp only [gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
      natListBitEnc, listBitEnc_cons_len, listBitEnc_nil_len]
    have : (natEnc 2).length = 2 := rfl; omega
  unfold CircuitDesc.edgeCount
  have h0 : 0 ≤ (D.gates.map (fun g => g.wires.length)).sum := Nat.zero_le _
  have hwn0 : 0 ≤ (natEnc D.nWires).length := Nat.zero_le _
  nlinarith only [h1, heq_len, hwn, hns, h0, hwn0]

private noncomputable def ptmNormStepRaw :
    PTM2 rawCircuitEnc (sumBitEnc rawCircuitEnc rawCircuitEnc)
      (fun C => let r := rawFindHighFanout C.1.2 C.2; if r.1 then .inl (rawSplitWireOnce C r.2) else .inr C) :=
  let mFind := (((PTM2.fst nat2Enc rawGateListEnc).comp (PTM2.snd natEnc natEnc)).pair
    (PTM2.snd nat2Enc rawGateListEnc)).comp ⟨tmRawFindHighFanout, polyTM2_rawFindHighFanout⟩
  let mSplit : PTM2 _ _ _ := ⟨tmRawSplitWireOnce, polyTM2_rawSplitWireOnce⟩
  ((mFind.comp (PTM2.fst boolBitEnc natEnc)).cond
    ((((PTM2.id rawCircuitEnc).pair (mFind.comp (PTM2.snd boolBitEnc natEnc))).comp mSplit).comp
      (PTM2.inl rawCircuitEnc rawCircuitEnc))
    ((PTM2.id rawCircuitEnc).comp (PTM2.inr rawCircuitEnc rawCircuitEnc))).weaken (fun _ => rfl)

private noncomputable def tmNormStepRaw := ptmNormStepRaw.spec
private lemma polyTM2_normStepRaw : PolyTM2 tmNormStepRaw := ptmNormStepRaw.poly
attribute [irreducible] tmNormStepRaw

private noncomputable def ptmNormalizeFanout :
    PTM2 circuitDescEnc circuitDescEnc CircuitDesc.normalizeFanout := by
  let stepCD : CircuitDesc → CircuitDesc ⊕ CircuitDesc := fun D =>
    match D.findHighFanoutWire with
    | none => .inr D
    | some ⟨w, hw, _⟩ => .inl (D.splitWireOnce w hw)
  let mStepCD : PTM2 circuitDescEnc (sumBitEnc circuitDescEnc circuitDescEnc) stepCD :=
    ⟨{ tm := tmNormStepRaw.tm, inputAlphabet := tmNormStepRaw.inputAlphabet,
       outputAlphabet := tmNormStepRaw.outputAlphabet,
       timeOf := fun D => tmNormStepRaw.timeOf (circuitDescToRaw D),
       spaceOf := fun D => tmNormStepRaw.spaceOf (circuitDescToRaw D),
       runs := fun D => by
         have hr := tmNormStepRaw.runs (circuitDescToRaw D)
         have heq : (let r := rawFindHighFanout D.nWires (D.gates.map gateSpecToRaw);
             if r.1 then Sum.inl (rawSplitWireOnce (circuitDescToRaw D) r.2) else Sum.inr (circuitDescToRaw D)) =
             Sum.map circuitDescToRaw circuitDescToRaw (stepCD D) := by
           dsimp only [stepCD]; rw [rawFindHighFanout_eq D]
           cases h : D.findHighFanoutWire with
           | none => rfl
           | some x => rcases x with ⟨w, hw, h4⟩; simp [rawSplitWireOnce_eq D w hw]
         have henc : sumBitEnc rawCircuitEnc rawCircuitEnc (Sum.map circuitDescToRaw circuitDescToRaw (stepCD D)) =
             sumBitEnc circuitDescEnc circuitDescEnc (stepCD D) := by cases stepCD D <;> rfl
         rw [← henc, ← heq]; exact hr },
     by rcases polyTM2_normStepRaw with ⟨C, d, h⟩; exact ⟨C, d, fun D => h (circuitDescToRaw D)⟩⟩
  let I : CircuitDesc → CircuitDesc → Prop := fun D0 D =>
    D.normalizeFanout = D0.normalizeFanout ∧
    D.totalExcessFanout ≤ D0.totalExcessFanout ∧
    D.nWires = D0.nWires + (D0.totalExcessFanout - D.totalExcessFanout) ∧
    D.edgeCount = D0.edgeCount + 2 * (D0.totalExcessFanout - D.totalExcessFanout) ∧
    (circuitDescEnc D).length ≤ (circuitDescEnc D0).length +
      (D0.totalExcessFanout - D.totalExcessFanout) *
        (10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4) * (3 * D0.edgeCount + 2))
  exact PTM2.loop CircuitDesc.normalizeFanout mStepCD I (fun _ D => D.totalExcessFanout)
    (fun D0 => ⟨rfl, le_rfl, by omega, by omega, by simp⟩)
    (fun D0 D ⟨hnorm, hex, hnW, hedg, hlen⟩ => by
      dsimp only [stepCD]
      cases hf : D.findHighFanoutWire with
      | none =>
        have hfix : D.normalizeFanout = D := by
          conv_lhs => rw [CircuitDesc.normalizeFanout]
          split
          · rfl
          · rename_i _ _ _ h'; simp [hf] at h'
        rw [← hnorm, hfix]
      | some x =>
        rcases x with ⟨w, hw, h4⟩
        have hdec := D.splitWireOnce_totalExcessFanout hw h4
        have hstep_n : (D.splitWireOnce w hw).normalizeFanout = D.normalizeFanout := by
          conv_rhs => rw [CircuitDesc.normalizeFanout]
          split
          · rename_i h'; simp [hf] at h'
          · rename_i w' hw' _ h'
            have hweq : w' = w := by
              have := h'.symm.trans hf; injection this with hsub; exact congrArg Subtype.val hsub
            subst hweq; rfl
        have hle_n : (natEnc D.nWires).length ≤ (natEnc (D0.nWires + D0.totalExcessFanout)).length :=
          natEnc_length_mono (by omega)
        have hle_e : D.edgeCount ≤ 3 * D0.edgeCount := by have := totalExcessFanout_le_edgeCount D0; omega
        have hsp := circuitDescEnc_splitWireOnce_le D w hw
        have hstep_len : 10 * ((natEnc D.nWires).length + 4) * (D.edgeCount + 2) ≤
            10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4) * (3 * D0.edgeCount + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
        have hsub : D0.totalExcessFanout - (D.splitWireOnce w hw).totalExcessFanout =
            (D0.totalExcessFanout - D.totalExcessFanout) + 1 := by omega
        refine ⟨⟨hstep_n.trans hnorm, by omega, by change D.nWires + 1 = _; omega,
          by rw [D.splitWireOnce_edgeCount]; omega, ?_⟩, by omega⟩
        rw [hsub, Nat.add_mul, Nat.one_mul]; omega)
    ⟨1, 1, fun D0 => by
      have := totalExcessFanout_le_edgeCount D0; have := edgeCount_le_circuitDescEnc D0
      simp only [one_mul, pow_one]; omega⟩
    ⟨120, 3, fun D0 D ⟨_, hex, _, _, hlen⟩ => by
      set L := (circuitDescEnc D0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
      have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
      have hedg2 : 2 * D0.edgeCount ≤ L := by have := edgeCount_le_circuitDescEnc D0; omega
      have hex2 : 2 * D0.totalExcessFanout ≤ L := by have := totalExcessFanout_le_edgeCount D0; omega
      have hsub2 : 2 * (D0.totalExcessFanout - D.totalExcessFanout) ≤ L := by omega
      have hnW : (natEnc (D0.nWires + D0.totalExcessFanout)).length ≤ L + 1 := by
        have := natEnc_nWires_le_circuitDescEnc D0
        have := natEnc_length_add_le D0.nWires D0.totalExcessFanout
        have := natEnc_length_le_self D0.totalExcessFanout; omega
      have hb1 : 10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4) ≤ 60 * L := by omega
      have hb2 : 2 * (3 * D0.edgeCount + 2) ≤ 7 * L := by omega
      have h5 : (10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4)) * (2 * (3 * D0.edgeCount + 2)) ≤
          420 * L ^ 2 := by nlinarith only [hb1, hb2]
      have h6 : (2 * (D0.totalExcessFanout - D.totalExcessFanout)) *
          ((10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4)) * (2 * (3 * D0.edgeCount + 2))) ≤
          420 * L ^ 3 := by nlinarith only [hsub2, h5]
      have h4 : 4 * ((D0.totalExcessFanout - D.totalExcessFanout) *
          (10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4) * (3 * D0.edgeCount + 2))) =
          (2 * (D0.totalExcessFanout - D.totalExcessFanout)) *
            ((10 * ((natEnc (D0.nWires + D0.totalExcessFanout)).length + 4)) * (2 * (3 * D0.edgeCount + 2))) := by ring
      omega⟩

noncomputable def tmNormalizeFanout :
    TM2Spec circuitDescEnc circuitDescEnc CircuitDesc.normalizeFanout := ptmNormalizeFanout.spec

theorem polyTM2_normalizeFanout : PolyTM2 tmNormalizeFanout := ptmNormalizeFanout.poly

attribute [irreducible] tmNormalizeFanout

end PrimeDirichletTM2.TM2.BTNEngine
