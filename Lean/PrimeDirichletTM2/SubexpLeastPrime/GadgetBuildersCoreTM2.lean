import PrimeDirichletTM2.BTNMath.BasicGadgets
import PrimeDirichletTM2.BTNMath.CircuitIRHelpers
import PrimeDirichletTM2.BTNEngine.GateEvalPrimitives

/-!
# Core Raw-Circuit State, `StateGood` Invariant, and Helper `PTM2`s (`GadgetBuildersCoreTM2`)

Foundational definitions shared across all concrete BTN circuit builders in `SubexpLeastPrime`:
1. `StateGood s` (`AllWiresUsed` + every gate has arity `≥ 1`) and preservation through Lemma 1
   basic gadgets (`clampConstGadget`, `eqBusGadget`, `addCarryGadget`, `addGadget`, `orderGadget`,
   `rangeGadget`, `affineShiftGadget`).
2. `RawState := ℕ × List RawGate`, `rawStateEnc`, `stateToRaw`, `ptmLtTwoPow`,
   `ptmRangeFromLike`, `ptmRangeFromBool`, `ptmSingleton`, `ptmList2`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: `StateGood` (`AllWiresUsed` + Positive Gate Arity) for Basic Gadgets -/

/-- Every wire `< s.nWires` appears in some gate of `s`, and every gate has arity `≥ 1`. -/
def StateGood (s : CircuitState) : Prop :=
  (∀ w < s.nWires, ∃ g ∈ s.gates, w ∈ g.wires) ∧
  (∀ g ∈ s.gates, 1 ≤ g.wires.length)

lemma stateGood_toCircuitDesc_allWiresUsed {s : CircuitState} (hs : StateGood s) (P : ℕ) :
    (s.toCircuitDesc P).AllWiresUsed := by
  intro w hw
  rcases hs.1 w hw with ⟨g, hg, hwg⟩
  unfold CircuitDesc.wireFanout CircuitState.toCircuitDesc
  have hmem : g.wires.count w ∈ s.gates.map (fun g' => g'.wires.count w) :=
    List.mem_map.mpr ⟨g, hg, rfl⟩
  have hle : g.wires.count w ≤ (s.gates.map (fun g' => g'.wires.count w)).sum :=
    List.le_sum_of_mem hmem
  have hpos : 1 ≤ g.wires.count w := List.count_pos_iff.mpr hwg
  exact le_trans hpos hle

lemma stateGood_toCircuitDesc_gates_le {s : CircuitState} (hs : StateGood s) (P : ℕ) :
    (s.toCircuitDesc P).gates.length ≤ (s.toCircuitDesc P).edgeCount :=
  CircuitDesc.gates_length_le_edgeCount (s.toCircuitDesc P) hs.2

lemma stateGood_toCircuitDesc_nWires_le {s : CircuitState} (hs : StateGood s) (P : ℕ) :
    (s.toCircuitDesc P).nWires ≤ (s.toCircuitDesc P).edgeCount :=
  CircuitDesc.nWires_le_edgeCount (s.toCircuitDesc P) (stateGood_toCircuitDesc_allWiresUsed hs P)

lemma stateGood_of_extend {s s' : CircuitState} {gs : List GateSpec}
    (hs : StateGood s) (_hnw : s.nWires ≤ s'.nWires) (hgs : s'.gates = s.gates ++ gs)
    (hcov : ∀ w, s.nWires ≤ w → w < s'.nWires → ∃ g ∈ gs, w ∈ g.wires)
    (hpos : ∀ g ∈ gs, 1 ≤ g.wires.length) :
    StateGood s' := by
  refine ⟨fun w hw => ?_, fun g hg => ?_⟩
  · by_cases hlt : w < s.nWires
    · rcases hs.1 w hlt with ⟨g, hg, hwg⟩
      exact ⟨g, by rw [hgs]; exact List.mem_append_left _ hg, hwg⟩
    · rcases hcov w (by omega) hw with ⟨g, hg, hwg⟩
      exact ⟨g, by rw [hgs]; exact List.mem_append_right _ hg, hwg⟩
  · rw [hgs, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact hs.2 g h1
    · exact hpos g h2

lemma stateGood_clampConst {s : CircuitState} (hs : StateGood s)
    (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (a : ℕ) :
    StateGood (clampConstGadget s xs hxs a) := by
  unfold clampConstGadget
  split_ifs with ha
  · refine stateGood_of_extend hs le_rfl rfl (fun w h1 h2 => by change w < s.nWires at h2; omega) ?_
    intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp
  · refine stateGood_of_extend hs (Nat.le_succ _) rfl ?_ ?_
    · intro w h1 h2
      have hw : w = s.nWires := by change w < s.nWires + 1 at h2; omega
      exact ⟨⟨.constZero, [s.nWires]⟩, List.mem_singleton_self _, by simp [hw]⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; simp

lemma stateGood_allocClamp {s : CircuitState} (hs : StateGood s) (W a : ℕ) (ha : a < 2 ^ W) :
    let bus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    StateGood (clampConstGadget s1 bus (fun w hw => (allocBus_bounds W s w hw).2) a) := by
  dsimp only
  set bus := (s.allocBus W).1
  set s1 := (s.allocBus W).2
  have hlen : bus.length = W := allocBus_length W s
  have ha' : a < 2 ^ bus.length := by rwa [hlen]
  unfold clampConstGadget
  rw [ite_eq_left ha']
  refine stateGood_of_extend hs (Nat.le_add_right s.nWires W) rfl ?_ ?_
  · intro w h1 h2
    have hj : w - s.nWires < W := by change w < s.nWires + W at h2; omega
    have hidx : bus[w - s.nWires]'(by omega) = w := by
      rw [allocBus_getElem W s (w - s.nWires) hj]; omega
    refine ⟨⟨.constBit (a.testBit (w - s.nWires)), [bus[w - s.nWires]'(by omega)]⟩, ?_, by simp [hidx]⟩
    exact List.mem_map.mpr ⟨⟨w - s.nWires, List.mem_range.mpr (by rw [allocBus_length]; exact hj)⟩,
      List.mem_attach _ _, rfl⟩
  · intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp

lemma stateGood_eqBus {s : CircuitState} (hs : StateGood s)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    StateGood (eqBusGadget s xs ys hlen hxs hys) := by
  unfold eqBusGadget
  refine stateGood_of_extend hs le_rfl rfl (fun w h1 h2 => by change w < s.nWires at h2; omega) ?_
  intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp

lemma stateGood_addCarry {s : CircuitState} (hs : StateGood s)
    (xs ys zs : List ℕ) (γ : ℕ) (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) (hγ : γ < s.nWires) :
    StateGood (addCarryGadget s xs ys zs γ hxy hxz hxs hys hzs hγ) := by
  unfold addCarryGadget
  set W := xs.length
  set cs := (s.allocBus (W + 1)).1
  have hcs_len : cs.length = W + 1 := allocBus_length (W + 1) s
  refine stateGood_of_extend hs (Nat.le_add_right s.nWires (W + 1)) rfl ?_ ?_
  · intro w h1 h2
    have hj : w - s.nWires < W + 1 := by change w < s.nWires + (W + 1) at h2; omega
    have hidx : cs[w - s.nWires]'(by omega) = w := by
      rw [allocBus_getElem (W + 1) s (w - s.nWires) hj]; omega
    by_cases h0 : w - s.nWires = 0
    · refine ⟨⟨.constBit false, [cs[0]'(by omega)]⟩, List.mem_append_left _ (List.mem_cons_self ..), ?_⟩
      simp only [List.mem_singleton]; simpa [h0] using hidx.symm
    · have hjW : w - s.nWires - 1 < W := by omega
      have hsucc : w - s.nWires - 1 + 1 = w - s.nWires := by omega
      refine ⟨⟨.fullAdder, [xs[w - s.nWires - 1]'hjW, ys[w - s.nWires - 1]'(hxy ▸ hjW),
          cs[w - s.nWires - 1]'(by omega), zs[w - s.nWires - 1]'(hxz ▸ hjW),
          cs[w - s.nWires - 1 + 1]'(by omega)]⟩,
        List.mem_append_right _ (List.mem_map.mpr ⟨⟨w - s.nWires - 1, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      right; right; right; right
      simpa [hsucc] using hidx.symm
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; simp

lemma stateGood_add {s : CircuitState} (hs : StateGood s)
    (xs ys zs : List ℕ) (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateGood (addGadget s xs ys zs hxy hxz hxs hys hzs) := by
  unfold addGadget
  have hs2 : StateGood ((s.allocWire.2).addGate ⟨.constBit false, [s.allocWire.1]⟩
      (by simp [GateKind.arity])
      (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)) := by
    refine stateGood_of_extend hs (Nat.le_succ _) rfl ?_ ?_
    · intro w h1 h2
      have hw : w = s.nWires := by change w < s.nWires + 1 at h2; omega
      exact ⟨⟨.constBit false, [s.nWires]⟩, List.mem_singleton_self _, by simp [hw]⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; simp
  exact stateGood_addCarry hs2 xs ys zs _ hxy hxz _ _ _ _

lemma stateGood_order {s : CircuitState} (hs : StateGood s) (strict : Bool)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    StateGood (orderGadget strict s xs ys hlen hxs hys) := by
  unfold orderGadget
  set W := xs.length
  set es := (s.allocBus (W + 1)).1
  set s1 := (s.allocBus (W + 1)).2
  set ls := (s1.allocBus (W + 1)).1
  have hes_len : es.length = W + 1 := allocBus_length (W + 1) s
  have hls_len : ls.length = W + 1 := allocBus_length (W + 1) s1
  refine stateGood_of_extend hs (by change s.nWires ≤ s.nWires + (W + 1) + (W + 1); omega) rfl ?_ ?_
  · intro w h1 h2
    change w < s.nWires + (W + 1) + (W + 1) at h2
    by_cases he : w < s.nWires + (W + 1)
    · have hj : w - s.nWires < W + 1 := by omega
      have hidx : es[w - s.nWires]'(by omega) = w := by
        rw [allocBus_getElem (W + 1) s (w - s.nWires) hj]; omega
      by_cases htop : w - s.nWires = W
      · refine ⟨⟨.constBit true, [es[W]'(by omega)]⟩, List.mem_append_left _ (List.mem_cons_self ..), ?_⟩
        simp only [List.mem_singleton]; simpa [htop] using hidx.symm
      · have hjW : w - s.nWires < W := by omega
        refine ⟨⟨.orderStep strict,
            [xs[w - s.nWires]'hjW, ys[w - s.nWires]'(hlen ▸ hjW),
             es[w - s.nWires + 1]'(by omega), ls[w - s.nWires + 1]'(by omega),
             es[w - s.nWires]'(by omega), ls[w - s.nWires]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨w - s.nWires, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; left; exact hidx.symm
    · have hj : w - (s.nWires + (W + 1)) < W + 1 := by omega
      have hidx : ls[w - (s.nWires + (W + 1))]'(by omega) = w := by
        have h1' := allocBus_getElem (W + 1) s1 (w - (s.nWires + (W + 1))) hj
        rw [h1']; change s.nWires + (W + 1) + (w - (s.nWires + (W + 1))) = w; omega
      by_cases htop : w - (s.nWires + (W + 1)) = W
      · refine ⟨⟨.constBit (!strict), [ls[W]'(by omega)]⟩,
          List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
        simp only [List.mem_singleton]; simpa [htop] using hidx.symm
      · have hjW : w - (s.nWires + (W + 1)) < W := by omega
        refine ⟨⟨.orderStep strict,
            [xs[w - (s.nWires + (W + 1))]'hjW, ys[w - (s.nWires + (W + 1))]'(hlen ▸ hjW),
             es[w - (s.nWires + (W + 1)) + 1]'(by omega), ls[w - (s.nWires + (W + 1)) + 1]'(by omega),
             es[w - (s.nWires + (W + 1))]'(by omega), ls[w - (s.nWires + (W + 1))]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨w - (s.nWires + (W + 1)), List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; right; exact hidx.symm
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;> simp
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; simp

lemma stateGood_range {s : CircuitState} (hs : StateGood s)
    (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (A B : ℕ) :
    StateGood (rangeGadget s xs hxs A B) := by
  unfold rangeGadget
  dsimp only
  split_ifs with hAB hB
  · exact stateGood_order
      (stateGood_allocClamp
        (stateGood_order (stateGood_allocClamp hs xs.length A hAB.2) false _ _ _ _ _)
        xs.length B hB)
      false _ _ _ _ _
  · exact stateGood_order (stateGood_allocClamp hs xs.length A hAB.2) false _ _ _ _ _
  · refine stateGood_of_extend hs (Nat.le_succ _) rfl ?_ ?_
    · intro w h1 h2
      have hw : w = s.nWires := by change w < s.nWires + 1 at h2; omega
      exact ⟨⟨.constZero, [s.nWires]⟩, List.mem_singleton_self _, by simp [hw]⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; simp

lemma stateGood_affineShift {s : CircuitState} (hs : StateGood s)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (b : ℤ) :
    StateGood (affineShiftGadget s xs ys hlen hxs hys b) := by
  unfold affineShiftGadget
  dsimp only
  split_ifs with hb hsign
  · have hs2 := stateGood_allocClamp hs xs.length b.natAbs hb
    exact stateGood_add hs2 _ _ _ _ _ _ _ _
  · have hs2 := stateGood_allocClamp hs xs.length b.natAbs hb
    exact stateGood_add hs2 _ _ _ _ _ _ _ _
  · refine stateGood_of_extend hs (Nat.le_succ _) rfl ?_ ?_
    · intro w h1 h2
      have hw : w = s.nWires := by change w < s.nWires + 1 at h2; omega
      exact ⟨⟨.constZero, [s.nWires]⟩, List.mem_singleton_self _, by simp [hw]⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; simp

/-! ## Section 2: `RawState` Mirror & Core Helper `PTM2`s -/

abbrev RawState := ℕ × List RawGate
abbrev rawStateEnc : RawState → List Bool := pairBitEnc natEnc rawGateListEnc

def stateToRaw (s : CircuitState) : RawState :=
  (s.nWires, s.gates.map gateSpecToRaw)

lemma stateToRaw_empty : stateToRaw CircuitState.empty = (0, []) := rfl

lemma stateToRaw_allocBus (s : CircuitState) (W : ℕ) :
    stateToRaw (s.allocBus W).2 = (s.nWires + W, s.gates.map gateSpecToRaw) := rfl

lemma stateToRaw_toCircuitDesc (s : CircuitState) (P : ℕ) :
    circuitDescToRaw (s.toCircuitDesc P) = ((P, (stateToRaw s).1), (stateToRaw s).2) := rfl

/-- Exact binary check for `a < 2 ^ W` without forming `2 ^ W`. -/
def ltTwoPowBool (a W : ℕ) : Bool :=
  decide (a = 0) || decide (Nat.log 2 a < W)

lemma ltTwoPowBool_eq_decide (a W : ℕ) : ltTwoPowBool a W = decide (a < 2 ^ W) := by
  unfold ltTwoPowBool
  by_cases ha : a = 0
  · subst ha; simp [Nat.two_pow_pos W]
  · simp only [ha, decide_false, Bool.false_or]
    by_cases hlt : Nat.log 2 a < W
    · simp only [hlt, decide_true]
      have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have h2 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hlt
      exact (decide_eq_true (lt_of_lt_of_le h1 h2)).symm
    · simp only [hlt, decide_false]
      have h1 : 2 ^ W ≤ 2 ^ Nat.log 2 a := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha
      exact (decide_eq_false (by omega)).symm

noncomputable def ptmLtTwoPow : PTM2 nat2Enc boolBitEnc (fun p => ltTwoPowBool p.1 p.2) :=
  (((PTM2.fst natEnc natEnc).comp PTM2.isZero).pair
    ((((PTM2.fst natEnc natEnc).comp PTM2.natLog2).pair (PTM2.snd natEnc natEnc)).comp PTM2.natLt)).comp
    PTM2.boolOr
attribute [irreducible] ptmLtTwoPow

/-- Helper: `List.range xs.length |>.map (fun i => start + i)` built by walking `xs`. -/
def rangeFromLikeAux (start : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | _ :: xs, acc => rangeFromLikeAux (start + 1) xs (start :: acc)

lemma rangeFromLikeAux_eq (start : ℕ) (xs acc : List ℕ) :
    rangeFromLikeAux start xs acc = acc.reverse ++ (List.range xs.length).map (fun i => start + i) := by
  induction xs generalizing start acc with
  | nil => simp [rangeFromLikeAux]
  | cons _ xs ih =>
    simp only [rangeFromLikeAux, ih, List.reverse_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, add_zero, List.append_assoc,
      List.singleton_append]
    congr 2; apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; omega

private abbrev rflSt := ℕ × (List ℕ × List ℕ)
private abbrev rflStEnc : rflSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc natListBitEnc natListBitEnc)

private noncomputable def ptmRangeFromLikeAux :
    PTM2 rflStEnc natListBitEnc (fun p => rangeFromLikeAux p.1 p.2.1 p.2.2) := by
  let mS := PTM2.fst natEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mR := PTM2.snd natEnc (pairBitEnc natListBitEnc natListBitEnc)
  let mXs := mR.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mAcc := mR.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mStep := (mXs.comp (PTM2.listIsNil natEnc)).cond
    ((mAcc.comp (PTM2.listRev natEnc 0)).comp (PTM2.inr rflStEnc natListBitEnc))
    (((mS.comp (PTM2.addConst 1)).pair
      ((mXs.comp (PTM2.listTail natEnc 0)).pair ((mS.pair mAcc).comp (PTM2.listCons natEnc)))).comp
      (PTM2.inl rflStEnc natListBitEnc))
  exact PTM2.loop (fun p : rflSt => rangeFromLikeAux p.1 p.2.1 p.2.2) mStep
    (fun p0 q => rangeFromLikeAux q.1 q.2.1 q.2.2 = rangeFromLikeAux p0.1 p0.2.1 p0.2.2 ∧
      q.1 + q.2.1.length = p0.1 + p0.2.1.length ∧
      q.2.1.length ≤ p0.2.1.length ∧
      (natListBitEnc q.2.1).length ≤ (natListBitEnc p0.2.1).length ∧
      (natListBitEnc q.2.2).length ≤ (natListBitEnc p0.2.2).length +
        (p0.2.1.length - q.2.1.length) * (2 * ((natEnc (p0.1 + p0.2.1.length)).length) + 2))
    (fun _ q => q.2.1.length)
    (fun _ => ⟨rfl, rfl, le_rfl, le_rfl, by simp⟩)
    (fun p0 q ⟨hinv, hsum, hleLen, hxs, hacc⟩ => by
      cases hq : q.2.1 with
      | nil => simp; simpa [hq, rangeFromLikeAux] using hinv
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [hq, List.length_cons] at hsum hleLen hacc
        rw [hq, natListBitEnc, listBitEnc_cons_len] at hxs
        have hq1 : (natEnc q.1).length ≤ (natEnc (p0.1 + p0.2.1.length)).length :=
          natEnc_length_mono (by omega)
        have hsub : p0.2.1.length - xs.length = (p0.2.1.length - (xs.length + 1)) + 1 := by omega
        refine ⟨⟨by simpa [hq, rangeFromLikeAux] using hinv, by omega, by omega,
          by simp only [natListBitEnc] at hxs ⊢; omega, ?_⟩, by simp⟩
        simp only [natListBitEnc] at hacc ⊢
        rw [listBitEnc_cons_len, hsub, Nat.add_mul, one_mul]; omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.2.1
      simp only [rflStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨12, 2, fun p0 q ⟨_, hsum, _, hxs, hacc⟩ => by
      set L := (rflStEnc p0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc p0.1).length + (natListBitEnc p0.2.1).length + (natListBitEnc p0.2.2).length + 2 ≤ L := by
        simp only [L, rflStEnc, pairBitEnc_length]; omega
      have hlen : p0.2.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc p0.2.1; simp only [natListBitEnc] at h0; omega
      have hadd : (natEnc (p0.1 + p0.2.1.length)).length ≤ 2 * L := by
        have h1 := natEnc_length_add_le p0.1 p0.2.1.length
        have h2 := natEnc_length_le_self p0.2.1.length
        omega
      have hq1 : (natEnc q.1).length ≤ 2 * L :=
        le_trans (natEnc_length_mono (by omega)) hadd
      have hprod : (p0.2.1.length - q.2.1.length) * (2 * (natEnc (p0.1 + p0.2.1.length)).length + 2) ≤ 6 * L ^ 2 := by
        have : p0.2.1.length - q.2.1.length ≤ L := by omega
        nlinarith only [this, hadd, hL1, hL2]
      simp only [rflStEnc, pairBitEnc_length]; nlinarith only [h0, hxs, hacc, hq1, hprod, hL1, hL2]⟩
attribute [irreducible] ptmRangeFromLikeAux

/-- Build `[start, start + 1, ..., start + xs.length - 1]` in `PTM2`. -/
noncomputable def ptmRangeFromLike :
    PTM2 (pairBitEnc natEnc natListBitEnc) natListBitEnc
      (fun p => (List.range p.2.length).map (fun i => p.1 + i)) :=
  (((PTM2.fst natEnc natListBitEnc).pair
    ((PTM2.snd natEnc natListBitEnc).pair (PTM2.listNil (pairBitEnc natEnc natListBitEnc) natEnc))).comp
    ptmRangeFromLikeAux).weaken (fun p => by simp [rangeFromLikeAux_eq])
attribute [irreducible] ptmRangeFromLike

/-- Build `[start, start + 1, ..., start + bs.length - 1]` from a `List Bool` length witness. -/
def rangeFromBoolAux (start : ℕ) : List Bool → List ℕ → List ℕ
  | [], acc => acc.reverse
  | _ :: bs, acc => rangeFromBoolAux (start + 1) bs (start :: acc)

lemma rangeFromBoolAux_eq (start : ℕ) (bs : List Bool) (acc : List ℕ) :
    rangeFromBoolAux start bs acc = acc.reverse ++ (List.range bs.length).map (fun i => start + i) := by
  induction bs generalizing start acc with
  | nil => simp [rangeFromBoolAux]
  | cons _ bs ih =>
    simp only [rangeFromBoolAux, ih, List.reverse_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, add_zero, List.append_assoc,
      List.singleton_append]
    congr 2; apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; omega

private abbrev rfbSt := ℕ × (List Bool × List ℕ)
private abbrev rfbStEnc : rfbSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc boolListBitEnc natListBitEnc)

private noncomputable def ptmRangeFromBoolAux :
    PTM2 rfbStEnc natListBitEnc (fun p => rangeFromBoolAux p.1 p.2.1 p.2.2) := by
  let mS := PTM2.fst natEnc (pairBitEnc boolListBitEnc natListBitEnc)
  let mR := PTM2.snd natEnc (pairBitEnc boolListBitEnc natListBitEnc)
  let mBs := mR.comp (PTM2.fst boolListBitEnc natListBitEnc)
  let mAcc := mR.comp (PTM2.snd boolListBitEnc natListBitEnc)
  let mStep := (mBs.comp (PTM2.listIsNil boolBitEnc)).cond
    ((mAcc.comp (PTM2.listRev natEnc 0)).comp (PTM2.inr rfbStEnc natListBitEnc))
    (((mS.comp (PTM2.addConst 1)).pair
      ((mBs.comp (PTM2.listTail boolBitEnc false)).pair ((mS.pair mAcc).comp (PTM2.listCons natEnc)))).comp
      (PTM2.inl rfbStEnc natListBitEnc))
  exact PTM2.loop (fun p : rfbSt => rangeFromBoolAux p.1 p.2.1 p.2.2) mStep
    (fun p0 q => rangeFromBoolAux q.1 q.2.1 q.2.2 = rangeFromBoolAux p0.1 p0.2.1 p0.2.2 ∧
      q.1 + q.2.1.length = p0.1 + p0.2.1.length ∧
      q.2.1.length ≤ p0.2.1.length ∧
      (boolListBitEnc q.2.1).length ≤ (boolListBitEnc p0.2.1).length ∧
      (natListBitEnc q.2.2).length ≤ (natListBitEnc p0.2.2).length +
        (p0.2.1.length - q.2.1.length) * (2 * ((natEnc (p0.1 + p0.2.1.length)).length) + 2))
    (fun _ q => q.2.1.length)
    (fun _ => ⟨rfl, rfl, le_rfl, le_rfl, by simp⟩)
    (fun p0 q ⟨hinv, hsum, hleLen, hbs, hacc⟩ => by
      cases hq : q.2.1 with
      | nil => simp; simpa [hq, rangeFromBoolAux] using hinv
      | cons _ bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [hq, List.length_cons] at hsum hleLen hacc
        rw [hq, boolListBitEnc, listBitEnc_cons_len] at hbs
        have hq1 : (natEnc q.1).length ≤ (natEnc (p0.1 + p0.2.1.length)).length :=
          natEnc_length_mono (by omega)
        have hsub : p0.2.1.length - bs.length = (p0.2.1.length - (bs.length + 1)) + 1 := by omega
        refine ⟨⟨by simpa [hq, rangeFromBoolAux] using hinv, by omega, by omega,
          by simp only [boolListBitEnc] at hbs ⊢; omega, ?_⟩, by simp⟩
        simp only [natListBitEnc] at hacc ⊢
        rw [listBitEnc_cons_len, hsub, Nat.add_mul, one_mul]; omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul boolBitEnc p0.2.1
      simp only [rfbStEnc, boolListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨12, 2, fun p0 q ⟨_, hsum, _, hbs, hacc⟩ => by
      set L := (rfbStEnc p0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc p0.1).length + (boolListBitEnc p0.2.1).length + (natListBitEnc p0.2.2).length + 2 ≤ L := by
        simp only [L, rfbStEnc, pairBitEnc_length]; omega
      have hlen : p0.2.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul boolBitEnc p0.2.1; simp only [boolListBitEnc] at h0; omega
      have hadd : (natEnc (p0.1 + p0.2.1.length)).length ≤ 2 * L := by
        have h1 := natEnc_length_add_le p0.1 p0.2.1.length
        have h2 := natEnc_length_le_self p0.2.1.length
        omega
      have hq1 : (natEnc q.1).length ≤ 2 * L :=
        le_trans (natEnc_length_mono (by omega)) hadd
      have hprod : (p0.2.1.length - q.2.1.length) * (2 * (natEnc (p0.1 + p0.2.1.length)).length + 2) ≤ 6 * L ^ 2 := by
        have : p0.2.1.length - q.2.1.length ≤ L := by omega
        nlinarith only [this, hadd, hL1, hL2]
      simp only [rfbStEnc, pairBitEnc_length]; nlinarith only [h0, hbs, hacc, hq1, hprod, hL1, hL2]⟩
attribute [irreducible] ptmRangeFromBoolAux

noncomputable def ptmRangeFromBool :
    PTM2 (pairBitEnc natEnc boolListBitEnc) natListBitEnc
      (fun p => (List.range p.2.length).map (fun i => p.1 + i)) :=
  (((PTM2.fst natEnc boolListBitEnc).pair
    ((PTM2.snd natEnc boolListBitEnc).pair (PTM2.listNil (pairBitEnc natEnc boolListBitEnc) natEnc))).comp
    ptmRangeFromBoolAux).weaken (fun p => by simp [rangeFromBoolAux_eq])
attribute [irreducible] ptmRangeFromBool

/-- Helper: build a 1-element list `[x]` in `PTM2`. -/
noncomputable def ptmSingleton {α : Type} (ea : α → List Bool) :
    PTM2 ea (listBitEnc ea) (fun x => [x]) :=
  ((PTM2.id ea).pair (PTM2.listNil ea ea)).comp (PTM2.listCons ea)

/-- Helper: build a 2-element list `[x, y]` in `PTM2`. -/
noncomputable def ptmList2 {α : Type} (ea : α → List Bool) :
    PTM2 (pairBitEnc ea ea) (listBitEnc ea) (fun p => [p.1, p.2]) :=
  ((PTM2.fst ea ea).pair ((PTM2.snd ea ea).comp (ptmSingleton ea))).comp (PTM2.listCons ea)

end PrimeDirichletTM2.TM2.SubexpLeastPrime
