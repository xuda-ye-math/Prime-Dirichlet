import PrimeDirichletTM2.BTNMath.CircuitIR
import PrimeDirichletTM2.BTNEngine.PolyTM2

/-!
# Canonical Binary Encoding of `CircuitDesc` and `tmGraphNatList`

Defines the lossless binary encoding `circuitDescEnc : CircuitDesc → List Bool` covering every
`GateKind` constructor (including `matrixBlockStep`), proves explicit lower and upper encoding
length bounds, and compiles `tmGraphNatList : TM2Spec circuitDescEnc natListBitEnc (fun D =>
D.toConcreteBTN.graphNatList)` (`attribute [irreducible]`) in polynomial time and space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: Lossless Canonical Encoding of `CircuitDesc` -/

/-- Flat 9-element list encoding of a `MatrixChainStepSpec`. -/
def matrixStepToNats (s : MatrixChainStepSpec) : List ℕ :=
  [s.wire, s.u00, s.u01, s.u10, s.u11, s.v00, s.v01, s.v10, s.v11]

lemma matrixStepToNats_injective : Function.Injective matrixStepToNats := by
  intro a b h; cases a; cases b
  simp only [matrixStepToNats, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Constructor tag (`0..11`) of `GateKind`. -/
def gateKindTag : GateKind → ℕ
  | .constBit _ => 0
  | .constZero => 1
  | .eq2 => 2
  | .eq3 => 3
  | .fullAdder => 4
  | .orderStep _ => 5
  | .linearModEq _ _ _ => 6
  | .mulModEq _ _ => 7
  | .dftModEq _ _ _ _ _ _ => 8
  | .matrixChainStep _ _ _ _ _ _ _ _ => 9
  | .matrixBlockStep _ _ => 10
  | .chainBoundary _ _ => 11

/-- Flat numeric parameter list of `GateKind`. -/
def gateKindParams : GateKind → List ℕ
  | .constBit val => [val.toNat]
  | .constZero => []
  | .eq2 => []
  | .eq3 => []
  | .fullAdder => []
  | .orderStep strict => [strict.toNat]
  | .linearModEq p coeffs rhs => p :: rhs :: coeffs
  | .mulModEq p b => [p, b]
  | .dftModEq p R wIn wOut ω scale => [p, R, wIn, wOut, ω, scale]
  | .matrixChainStep u00 u01 u10 u11 v00 v01 v10 v11 => [u00, u01, u10, u11, v00, v01, v10, v11]
  | .matrixBlockStep q steps => q :: steps.flatMap matrixStepToNats
  | .chainBoundary val0 val1 => [val0, val1]

private lemma flatMap_matrixStepToNats_injective :
    Function.Injective (fun steps : List MatrixChainStepSpec => steps.flatMap matrixStepToNats) := by
  intro s₁; induction s₁ with
  | nil => intro s₂ h; cases s₂ with | nil => rfl | cons _ _ => simp [matrixStepToNats] at h
  | cons a as ih =>
    intro s₂ h; cases s₂ with
    | nil => simp [matrixStepToNats] at h
    | cons b bs =>
      simp only [List.flatMap_cons, matrixStepToNats, List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hrest⟩
      have hab : a = b := matrixStepToNats_injective (by simp [matrixStepToNats, h1, h2, h3, h4, h5, h6, h7, h8, h9])
      rw [hab, ih hrest]

abbrev RawGate := (ℕ × List ℕ) × List ℕ
abbrev RawCircuit := (ℕ × ℕ) × List RawGate

def gateKindToRaw (k : GateKind) : ℕ × List ℕ := (gateKindTag k, gateKindParams k)
def gateSpecToRaw (g : GateSpec) : RawGate := (gateKindToRaw g.kind, g.wires)
def circuitDescToRaw (D : CircuitDesc) : RawCircuit := ((D.P, D.nWires), D.gates.map gateSpecToRaw)

lemma gateKindToRaw_injective : Function.Injective gateKindToRaw := by
  intro k₁ k₂ h; rcases Prod.mk.inj h with ⟨htag, hpar⟩
  cases k₁ <;> cases k₂ <;> simp only [gateKindTag, gateKindParams] at htag hpar <;>
    try (first | omega | cases htag)
  · simp only [List.cons.injEq, and_true] at hpar; congr; cases ‹Bool› <;> cases ‹Bool› <;> simp_all
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.cons.injEq, and_true] at hpar; congr; cases ‹Bool› <;> cases ‹Bool› <;> simp_all
  · simp only [List.cons.injEq] at hpar; rcases hpar with ⟨rfl, rfl, rfl⟩; rfl
  · simp only [List.cons.injEq, and_true] at hpar; rcases hpar with ⟨rfl, rfl⟩; rfl
  · simp only [List.cons.injEq, and_true] at hpar; rcases hpar with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · simp only [List.cons.injEq, and_true] at hpar
    rcases hpar with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · simp only [List.cons.injEq] at hpar; rw [hpar.1, flatMap_matrixStepToNats_injective hpar.2]
  · simp only [List.cons.injEq, and_true] at hpar; rcases hpar with ⟨rfl, rfl⟩; rfl

lemma gateSpecToRaw_injective : Function.Injective gateSpecToRaw := by
  intro g₁ g₂ h; cases g₁; cases g₂; rcases Prod.mk.inj h with ⟨hk, hw⟩
  dsimp only at hk hw; rw [gateKindToRaw_injective hk, hw]

lemma circuitDescToRaw_injective : Function.Injective circuitDescToRaw := by
  intro D₁ D₂ h; cases D₁; cases D₂; rcases Prod.mk.inj h with ⟨hPN, hG⟩
  rcases Prod.mk.inj hPN with ⟨rfl, rfl⟩
  have hgs := List.map_injective_iff.mpr gateSpecToRaw_injective hG; subst hgs; rfl

def rawGateEnc : RawGate → List Bool :=
  pairBitEnc (pairBitEnc natEnc natListBitEnc) natListBitEnc

abbrev rawGateListEnc : List RawGate → List Bool := listBitEnc rawGateEnc

def rawCircuitEnc : RawCircuit → List Bool :=
  pairBitEnc nat2Enc rawGateListEnc

def circuitDescEnc (D : CircuitDesc) : List Bool :=
  rawCircuitEnc (circuitDescToRaw D)

def dummyRawGate : RawGate := ((0, []), [])

lemma rawGateEnc_len (g : RawGate) :
    (rawGateEnc g).length =
      4 * (natEnc g.1.1).length + 2 * (natListBitEnc g.1.2).length + 6 + (natListBitEnc g.2).length := by
  simp only [rawGateEnc, pairBitEnc_length]; omega

lemma rawCircuitEnc_len (C : RawCircuit) :
    (rawCircuitEnc C).length =
      4 * (natEnc C.1.1).length + 2 * (natEnc C.1.2).length + 6 + (rawGateListEnc C.2).length := by
  simp only [rawCircuitEnc, nat2Enc, pairBitEnc_length]; omega

lemma natEnc_P_le_circuitDescEnc (D : CircuitDesc) :
    (natEnc D.P).length ≤ (circuitDescEnc D).length := by
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len]; omega

lemma natEnc_nWires_le_circuitDescEnc (D : CircuitDesc) :
    (natEnc D.nWires).length ≤ (circuitDescEnc D).length := by
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len]; omega

lemma gates_length_le_circuitDescEnc (D : CircuitDesc) :
    2 * D.gates.length ≤ (circuitDescEnc D).length := by
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len, rawGateListEnc]
  have h := listBitEnc_length_ge_two_mul rawGateEnc (D.gates.map gateSpecToRaw)
  rw [List.length_map] at h; omega

lemma rawEdgeCount_le_listBitEnc (gs : List RawGate) :
    2 * (gs.map (fun g => g.2.length)).sum ≤ (rawGateListEnc gs).length := by
  induction gs with
  | nil => simp [rawGateListEnc, listBitEnc]
  | cons g gs ih =>
    simp only [rawGateListEnc, listBitEnc_cons_len, List.map_cons, List.sum_cons, rawGateEnc_len] at ih ⊢
    have := listBitEnc_length_ge_two_mul natEnc g.2
    simp only [natListBitEnc] at *; omega

lemma edgeCount_le_circuitDescEnc (D : CircuitDesc) :
    2 * D.edgeCount ≤ (circuitDescEnc D).length := by
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len]
  have h := rawEdgeCount_le_listBitEnc (D.gates.map gateSpecToRaw)
  have hmap : (D.gates.map gateSpecToRaw).map (fun g => g.2.length) =
      D.gates.map (fun g => g.wires.length) := by rw [List.map_map]; rfl
  rw [hmap] at h; unfold CircuitDesc.edgeCount; omega

lemma totalExcessFanout_le_edgeCount (D : CircuitDesc) : D.totalExcessFanout ≤ D.edgeCount := by
  rw [← D.sum_wireFanout_eq_edgeCount]; unfold CircuitDesc.totalExcessFanout
  have hle : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  exact hle _ _ _ (fun _ _ => Nat.sub_le _ _)

/-- Explicit polynomial upper bound on `(circuitDescEnc D).length` in terms of `D.P`, `D.nWires`,
`D.gates.length`, `D.edgeCount`, and per-gate parameter lengths and bit-widths. -/
theorem circuitDescEnc_length_le (D : CircuitDesc) (W P_max : ℕ)
    (hP : (natEnc D.P).length ≤ W) (hN : (natEnc D.nWires).length ≤ W)
    (hParamLen : ∀ g ∈ D.gates, (gateKindParams g.kind).length ≤ P_max)
    (hParamBits : ∀ g ∈ D.gates, ∀ x ∈ gateKindParams g.kind, (natEnc x).length ≤ W) :
    (circuitDescEnc D).length ≤
      6 * W + 6 + D.gates.length * (48 + 4 * P_max * (2 * W + 2)) + D.edgeCount * (4 * W + 4) := by
  have hlist : ∀ gs : List GateSpec,
      (∀ g ∈ gs, ∀ w ∈ g.wires, w < D.nWires) →
      (∀ g ∈ gs, (gateKindParams g.kind).length ≤ P_max) →
      (∀ g ∈ gs, ∀ x ∈ gateKindParams g.kind, (natEnc x).length ≤ W) →
      (rawGateListEnc (gs.map gateSpecToRaw)).length ≤
        gs.length * (48 + 4 * P_max * (2 * W + 2)) +
          (gs.map (fun g => g.wires.length)).sum * (4 * W + 4) := by
    intro gs hB hPL hPB; induction gs with
    | nil => simp [rawGateListEnc, listBitEnc]
    | cons g gs ih =>
      simp only [rawGateListEnc, List.map_cons, listBitEnc_cons_len, List.length_cons, List.sum_cons] at ih ⊢
      have hih := ih (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hPL g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hPB g' (List.mem_cons_of_mem _ hg'))
      have htag : (natEnc (gateKindTag g.kind)).length ≤ 4 := by
        have hle : gateKindTag g.kind ≤ 11 := by cases g.kind <;> simp [gateKindTag]
        exact le_trans (natEnc_length_mono hle) (by decide)
      have hbl : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ W) →
          (natListBitEnc xs).length ≤ xs.length * (2 * W + 2) := by
        intro xs hx; induction xs with
        | nil => simp [natListBitEnc, listBitEnc]
        | cons a as iha =>
          simp only [natListBitEnc, listBitEnc_cons_len, List.length_cons, Nat.succ_mul] at iha ⊢
          have := hx a (List.mem_cons_self ..)
          have := iha (fun y hy => hx y (List.mem_cons_of_mem _ hy)); omega
      have hpar := le_trans (hbl _ (hPB g (List.mem_cons_self ..)))
        (Nat.mul_le_mul_right _ (hPL g (List.mem_cons_self ..)))
      have hwir := hbl _ (fun w hw => le_trans (natEnc_length_mono (le_of_lt (hB g (List.mem_cons_self ..) w hw))) hN)
      have hrg : (rawGateEnc (gateSpecToRaw g)).length ≤
          16 + 2 * (P_max * (2 * W + 2)) + 6 + g.wires.length * (2 * W + 2) := by
        rw [rawGateEnc_len]; dsimp only [gateSpecToRaw, gateKindToRaw]; omega
      have h1 : (gs.length + 1) * (48 + 4 * P_max * (2 * W + 2)) =
          gs.length * (48 + 4 * P_max * (2 * W + 2)) + (48 + 4 * P_max * (2 * W + 2)) := by ring
      have h2 : (g.wires.length + (gs.map (fun g => g.wires.length)).sum) * (4 * W + 4) =
          g.wires.length * (4 * W + 4) + (gs.map (fun g => g.wires.length)).sum * (4 * W + 4) := by ring
      have h3 : 2 * (g.wires.length * (2 * W + 2)) = g.wires.length * (4 * W + 4) := by ring
      have h4 : 2 * (2 * (P_max * (2 * W + 2))) = 4 * P_max * (2 * W + 2) := by ring
      omega
  simp only [circuitDescEnc, circuitDescToRaw, rawCircuitEnc_len]
  have := hlist D.gates D.hBounds hParamLen hParamBits; unfold CircuitDesc.edgeCount; omega

/-! ## Section 2: Compiled `tmGraphNatList` -/

private def emitGateEdgesRev (gIdx : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => emitGateEdgesRev gIdx ws (gIdx :: w :: acc)

private lemma emitGateEdgesRev_eq (gIdx : ℕ) (ws acc : List ℕ) :
    emitGateEdgesRev gIdx ws acc = (ws.flatMap (fun w => [w, gIdx])).reverse ++ acc := by
  induction ws generalizing acc with
  | nil => simp [emitGateEdgesRev]
  | cons w ws ih =>
    simp only [emitGateEdgesRev, ih, List.flatMap_cons, List.reverse_cons,
      List.nil_append, List.append_assoc, List.cons_append]

private def emitAllEdgesRev : List RawGate → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], _, eCnt, acc => (eCnt, acc.reverse)
  | g :: gs, gIdx, eCnt, acc =>
    emitAllEdgesRev gs (gIdx + 1) (eCnt + g.2.length) (emitGateEdgesRev gIdx g.2 acc)

private lemma emitAllEdgesRev_eq (gs : List RawGate) (gIdx eCnt : ℕ) (acc : List ℕ) :
    emitAllEdgesRev gs gIdx eCnt acc =
      (eCnt + (gs.map (fun g => g.2.length)).sum,
       acc.reverse ++ (List.finRange gs.length).flatMap (fun i =>
         (gs.get i).2.flatMap (fun w => [w, gIdx + i.val]))) := by
  induction gs generalizing gIdx eCnt acc with
  | nil => simp [emitAllEdgesRev]
  | cons g gs ih =>
    simp only [emitAllEdgesRev, ih, emitGateEdgesRev_eq, List.map_cons, List.sum_cons,
      List.reverse_append, List.reverse_reverse, List.append_assoc]
    refine Prod.ext (by dsimp only; omega) ?_
    dsimp only; congr 1
    simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero]
    congr 1
    apply List.flatMap_congr; intro i _
    simp only [Fin.val_succ, List.getElem_cons_succ]
    apply List.flatMap_congr; intro w _; congr 2; omega

lemma rawGraphNatList_eq (D : CircuitDesc) :
    let res := emitAllEdgesRev (D.gates.map gateSpecToRaw) 0 0 []
    [D.P, D.nWires, D.gates.length, res.1] ++ res.2 = (D.toConcreteBTN).graphNatList := by
  simp only [emitAllEdgesRev_eq, zero_add, List.reverse_nil, List.nil_append]
  unfold Model.ConcreteBTN.graphNatList CircuitDesc.toConcreteBTN
  dsimp only
  have hlen : D.edgeEndpoints.length = (D.gates.map (fun g => g.wires.length)).sum := D.edgeEndpoints_length
  have hsum : ((D.gates.map gateSpecToRaw).map (fun g => g.2.length)).sum =
      (D.gates.map (fun g => g.wires.length)).sum := by rw [List.map_map]; rfl
  rw [hsum, ← hlen]
  congr 1
  have hflat : (List.finRange D.edgeEndpoints.length).flatMap
      (fun e => [(D.edgeEndpoints.get e).1.val, (D.edgeEndpoints.get e).2.val]) =
      D.edgeEndpoints.flatMap (fun p => [p.1.val, p.2.val]) := by
    have hl : D.edgeEndpoints = (List.finRange D.edgeEndpoints.length).map D.edgeEndpoints.get :=
      List.ext_getElem (by simp) (by intro i _ _; simp)
    conv_rhs => rw [hl]
    rw [List.flatMap_map]
  rw [hflat]; unfold CircuitDesc.edgeEndpoints
  rw [List.flatMap_assoc]
  have hl2 : (D.gates.map gateSpecToRaw).length = D.gates.length := List.length_map _
  have hfr : List.finRange (D.gates.map gateSpecToRaw).length =
      (List.finRange D.gates.length).map (Fin.cast hl2.symm) := by
    apply List.ext_getElem <;> simp
  rw [hfr, List.flatMap_map]
  apply List.flatMap_congr; intro g _
  simp only [List.flatMap_map]
  have hat : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < D.nWires),
      l.attach.flatMap (fun x => [x.1, g.val]) = l.flatMap (fun w => [w, g.val]) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl; simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      congr 1; exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hget : ((D.gates.map gateSpecToRaw).get (Fin.cast hl2.symm g)).2 = (D.gates.get g).wires := by
    simp [List.get_eq_getElem, gateSpecToRaw]
  change ((D.gates.map gateSpecToRaw).get (Fin.cast hl2.symm g)).2.flatMap (fun w => [w, (Fin.cast hl2.symm g).val]) =
    (D.gates.get g).wires.attach.flatMap (fun x => [x.1, g.val])
  rw [hget, Fin.val_cast]
  exact (hat _ (D.hBounds _ (List.get_mem _ _))).symm

private noncomputable def ptmEmitGateEdges :
    PTM2 (pairBitEnc natEnc (pairBitEnc natListBitEnc natListBitEnc)) natListBitEnc
      (fun p => emitGateEdgesRev p.1 p.2.1 p.2.2) := by
  let se := pairBitEnc natEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mG := PTM2.fst natEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mR := PTM2.snd natEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mWs := mR.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mAcc := mR.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mAcc' := (mG.pair (((mWs.comp (PTM2.listHeadD natEnc 0)).pair mAcc).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc)
  let mStep := (mWs.comp (PTM2.listIsNil natEnc)).cond (mAcc.comp (PTM2.inr se natListBitEnc))
    ((mG.pair ((mWs.comp (PTM2.listTail natEnc 0)).pair mAcc')).comp (PTM2.inl se natListBitEnc))
  exact PTM2.loop (fun p : ℕ × (List ℕ × List ℕ) => emitGateEdgesRev p.1 p.2.1 p.2.2) mStep
    (fun p0 q => q.1 = p0.1 ∧ emitGateEdgesRev q.1 q.2.1 q.2.2 = emitGateEdgesRev p0.1 p0.2.1 p0.2.2 ∧
      (natListBitEnc q.2.1).length + (natListBitEnc q.2.2).length + 2 * ((natEnc p0.1).length + 1) * q.2.1.length ≤
        (natListBitEnc p0.2.1).length + (natListBitEnc p0.2.2).length + 2 * ((natEnc p0.1).length + 1) * p0.2.1.length)
    (fun _ q => q.2.1.length) (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨h1, hinv, hbits⟩ => by
      cases hq : q.2.1 with
      | nil => simp; simpa [hq, emitGateEdgesRev] using hinv
      | cons w ws =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [natListBitEnc, hq, listBitEnc_cons_len, List.length_cons] at hbits
        refine ⟨⟨h1, by simpa [hq, emitGateEdgesRev] using hinv, ?_⟩, by simp⟩
        simp only [natListBitEnc, listBitEnc_cons_len, h1]
        have hmul : 2 * ((natEnc p0.1).length + 1) * (ws.length + 1) =
            2 * ((natEnc p0.1).length + 1) * ws.length + 2 * ((natEnc p0.1).length + 1) := by ring
        omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.2.1
      simp only [natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨10, 2, fun p0 q ⟨h1, _, hbits⟩ => by
      set L := (se p0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc p0.1).length + (natListBitEnc p0.2.1).length + (natListBitEnc p0.2.2).length + 2 ≤ L := by
        simp only [L, se, pairBitEnc_length]; omega
      have hlen : p0.2.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc p0.2.1
        simp only [natListBitEnc] at h0; omega
      have hprod : 2 * ((natEnc p0.1).length + 1) * p0.2.1.length ≤ 2 * L ^ 2 := by nlinarith only [h0, hlen]
      simp only [pairBitEnc_length, h1]; nlinarith only [h0, hbits, hprod, hLsq]⟩

private noncomputable def tmEmitGateEdges := ptmEmitGateEdges.spec
private lemma polyTM2_emitGateEdges : PolyTM2 tmEmitGateEdges := ptmEmitGateEdges.poly
attribute [irreducible] tmEmitGateEdges

private abbrev emitAllSt := List RawGate × ((ℕ × ℕ) × List ℕ)
private abbrev emitAllStEnc : emitAllSt → List Bool :=
  pairBitEnc rawGateListEnc (pairBitEnc nat2Enc natListBitEnc)

private noncomputable def ptmEmitAllStep :
    PTM2 emitAllStEnc (sumBitEnc emitAllStEnc (pairBitEnc natEnc natListBitEnc))
      (fun s => if s.1.isEmpty then .inr (s.2.1.2, s.2.2.reverse)
        else .inl (s.1.tail, ((s.2.1.1 + 1, s.2.1.2 + (s.1.headD dummyRawGate).2.length),
          emitGateEdgesRev s.2.1.1 (s.1.headD dummyRawGate).2 s.2.2))) :=
  let pe2 := pairBitEnc nat2Enc natListBitEnc
  let mGs := PTM2.fst rawGateListEnc pe2; let mR := PTM2.snd rawGateListEnc pe2
  let mIdxE := mR.comp (PTM2.fst nat2Enc natListBitEnc)
  let mAcc := mR.comp (PTM2.snd nat2Enc natListBitEnc)
  let mIdx := mIdxE.comp (PTM2.fst natEnc natEnc)
  let mE := mIdxE.comp (PTM2.snd natEnc natEnc)
  let mW := (mGs.comp (PTM2.listHeadD rawGateEnc dummyRawGate)).comp
    (PTM2.snd (pairBitEnc natEnc natListBitEnc) natListBitEnc)
  let mEmit : PTM2 _ _ _ := ⟨tmEmitGateEdges, polyTM2_emitGateEdges⟩
  ((mGs.comp (PTM2.listIsNil rawGateEnc)).cond
    ((mE.pair (mAcc.comp (PTM2.listRev natEnc 0))).comp (PTM2.inr emitAllStEnc (pairBitEnc natEnc natListBitEnc)))
    (((mGs.comp (PTM2.listTail rawGateEnc dummyRawGate)).pair
      (((mIdx.comp (PTM2.addConst 1)).pair ((mE.pair (mW.comp (PTM2.listLength natEnc 0))).comp PTM2.natAdd)).pair
        ((mIdx.pair (mW.pair mAcc)).comp mEmit))).comp
      (PTM2.inl emitAllStEnc (pairBitEnc natEnc natListBitEnc)))).weaken (fun _ => rfl)

private noncomputable def tmEmitAllStep := ptmEmitAllStep.spec
private lemma polyTM2_emitAllStep : PolyTM2 tmEmitAllStep := ptmEmitAllStep.poly
attribute [irreducible] tmEmitAllStep

private noncomputable def ptmEmitAllEdges :
    PTM2 emitAllStEnc (pairBitEnc natEnc natListBitEnc)
      (fun s => emitAllEdgesRev s.1 s.2.1.1 s.2.1.2 s.2.2) :=
  PTM2.loop (fun s : emitAllSt => emitAllEdgesRev s.1 s.2.1.1 s.2.1.2 s.2.2)
    ⟨tmEmitAllStep, polyTM2_emitAllStep⟩
    (fun s0 q =>
      emitAllEdgesRev q.1 q.2.1.1 q.2.1.2 q.2.2 = emitAllEdgesRev s0.1 s0.2.1.1 s0.2.1.2 s0.2.2 ∧
      q.1.length ≤ s0.1.length ∧
      q.2.1.1 = s0.2.1.1 + (s0.1.length - q.1.length) ∧
      (q.1.map (fun g => g.2.length)).sum ≤ (s0.1.map (fun g => g.2.length)).sum ∧
      q.2.1.2 = s0.2.1.2 + ((s0.1.map (fun g => g.2.length)).sum - (q.1.map (fun g => g.2.length)).sum) ∧
      (rawGateListEnc q.1).length + (natListBitEnc q.2.2).length +
          2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * (q.1.map (fun g => g.2.length)).sum ≤
        (rawGateListEnc s0.1).length + (natListBitEnc s0.2.2).length +
          2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * (s0.1.map (fun g => g.2.length)).sum)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl, by omega, le_rfl, by omega, le_rfl⟩)
    (fun s0 q ⟨hinv, hlen, hidx, hsum, hec, hbits⟩ => by
      cases hq : q.1 with
      | nil => simp; simpa [hq, emitAllEdgesRev] using hinv
      | cons g gs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [rawGateListEnc, natListBitEnc, hq, List.length_cons, List.map_cons, List.sum_cons,
          listBitEnc_cons_len, rawGateEnc_len] at hlen hidx hsum hec hbits
        have hem : (natListBitEnc (emitGateEdgesRev q.2.1.1 g.2 q.2.2)).length ≤
            (natListBitEnc g.2).length + (natListBitEnc q.2.2).length +
              2 * ((natEnc q.2.1.1).length + 1) * g.2.length := by
          have hgo : ∀ (ws acc : List ℕ),
              (natListBitEnc (emitGateEdgesRev q.2.1.1 ws acc)).length ≤
                (natListBitEnc ws).length + (natListBitEnc acc).length +
                  2 * ((natEnc q.2.1.1).length + 1) * ws.length := by
            intro ws; induction ws with
            | nil => intro acc; simp [emitGateEdgesRev, natListBitEnc, listBitEnc]
            | cons w ws ih =>
              intro acc; simp only [emitGateEdgesRev, natListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
              have h1 := ih (q.2.1.1 :: w :: acc)
              simp only [listBitEnc_cons_len] at h1
              have hmul : 2 * ((natEnc q.2.1.1).length + 1) * (ws.length + 1) =
                  2 * ((natEnc q.2.1.1).length + 1) * ws.length + 2 * ((natEnc q.2.1.1).length + 1) := by ring
              omega
          exact hgo g.2 q.2.2
        have hidxL : (natEnc q.2.1.1).length ≤ (natEnc (s0.2.1.1 + s0.1.length)).length :=
          natEnc_length_mono (by omega)
        have hmul1 : 2 * ((natEnc q.2.1.1).length + 1) * g.2.length ≤
            2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * g.2.length :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul2 : 2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * (g.2.length + (gs.map (fun g => g.2.length)).sum) =
            2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * g.2.length +
              2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * (gs.map (fun g => g.2.length)).sum := by ring
        simp only [rawGateListEnc, natListBitEnc] at hem ⊢
        refine ⟨⟨by simpa [hq, emitAllEdgesRev] using hinv, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul rawGateEnc s0.1
      simp only [emitAllStEnc, rawGateListEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨30, 2, fun s0 q ⟨_, hlen, hidx, hsum, hec, hbits⟩ => by
      set L := (emitAllStEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (rawGateListEnc s0.1).length + (natEnc s0.2.1.1).length + (natEnc s0.2.1.2).length +
          (natListBitEnc s0.2.2).length + 4 ≤ 2 * L := by
        simp only [L, emitAllStEnc, pairBitEnc_length]; omega
      have hgl : s0.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul rawGateEnc s0.1; simp only [rawGateListEnc] at h0; omega
      have hedg : (s0.1.map (fun g => g.2.length)).sum ≤ L := by have := rawEdgeCount_le_listBitEnc s0.1; omega
      have hidxM : (natEnc (s0.2.1.1 + s0.1.length)).length ≤ 2 * L := by
        have := natEnc_length_add_le s0.2.1.1 s0.1.length; have := natEnc_length_le_self s0.1.length; omega
      have hqidx : (natEnc q.2.1.1).length ≤ 2 * L := le_trans (natEnc_length_mono (by omega)) hidxM
      have hqe : (natEnc q.2.1.2).length ≤ 2 * L := by
        have := natEnc_length_mono (show q.2.1.2 ≤ s0.2.1.2 + (s0.1.map (fun g => g.2.length)).sum by omega)
        have := natEnc_length_add_le s0.2.1.2 (s0.1.map (fun g => g.2.length)).sum
        have := natEnc_length_le_self (s0.1.map (fun g => g.2.length)).sum; omega
      have hprod : 2 * ((natEnc (s0.2.1.1 + s0.1.length)).length + 1) * (s0.1.map (fun g => g.2.length)).sum ≤ 6 * L ^ 2 := by
        nlinarith only [hidxM, hedg, hL1]
      have hqbits : (rawGateListEnc q.1).length + (natListBitEnc q.2.2).length ≤ 2 * L + 6 * L ^ 2 := by
        omega
      change (emitAllStEnc q).length + 1 ≤ 30 * L ^ 2
      simp only [emitAllStEnc, pairBitEnc_length]; omega⟩

private noncomputable def tmEmitAllEdges := ptmEmitAllEdges.spec
private lemma polyTM2_emitAllEdges : PolyTM2 tmEmitAllEdges := ptmEmitAllEdges.poly
attribute [irreducible] tmEmitAllEdges

private noncomputable def ptmGraphNatList :
    PTM2 circuitDescEnc natListBitEnc (fun D => (D.toConcreteBTN).graphNatList) :=
  let pe2 := pairBitEnc nat2Enc natListBitEnc
  let mPN := PTM2.fst nat2Enc rawGateListEnc; let mG := PTM2.snd nat2Enc rawGateListEnc
  let mP := mPN.comp (PTM2.fst natEnc natEnc); let mN := mPN.comp (PTM2.snd natEnc natEnc)
  let mEmit := (mG.pair (PTM2.const rawCircuitEnc pe2 ((0, 0), []))).comp ⟨tmEmitAllEdges, polyTM2_emitAllEdges⟩
  let mNR := mG.comp (PTM2.listLength rawGateEnc dummyRawGate)
  let mTail := mEmit.comp (PTM2.listCons natEnc)
  let mRaw := (mP.pair ((mN.pair ((mNR.pair mTail).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc)
  mRaw.pullback circuitDescToRaw (fun D => (D.toConcreteBTN).graphNatList) (fun D => by
    change D.P :: D.nWires :: (D.gates.map gateSpecToRaw).length ::
        (emitAllEdgesRev (D.gates.map gateSpecToRaw) 0 0 []).1 ::
        (emitAllEdgesRev (D.gates.map gateSpecToRaw) 0 0 []).2 = (D.toConcreteBTN).graphNatList
    rw [List.length_map]; exact rawGraphNatList_eq D)

noncomputable def tmGraphNatList :
    TM2Spec circuitDescEnc natListBitEnc (fun D => (D.toConcreteBTN).graphNatList) := ptmGraphNatList.spec

theorem polyTM2_graphNatList : PolyTM2 tmGraphNatList := ptmGraphNatList.poly

attribute [irreducible] tmGraphNatList

end PrimeDirichletTM2.TM2.BTNEngine
