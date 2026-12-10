import PrimeDirichletTM2.BTNMath.FFTMulLayers

/-!
# FFT Multiplication Construction (`FFTMulConstruction`)

Schoolbook small-width multiplication (`schoolbookMulGadget`), carry-propagation chain
(`carryChainAux`), and modular six-layer Cooley–Tukey stages (`fftPadStage`,
`fftForwardStage`, `fftMulInvStage`, `fftCarryStage`, `fftMulGadget`, `mulGadget`).
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-! ### 4.2 Schoolbook Multiplication (`schoolbookMulGadget`) for Small `W < 16` -/

/-- Exact schoolbook shift-and-add multiplication gadget for arbitrary width `W` (used for `W < 16`
so `mulGadget` is completely uniform for all `W ≥ 1`):
computes `busVal xs val * busVal ys val = busVal zs val` using `O(W ^ 2)` edges and max arity `5`. -/
def schoolbookMulGadget (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) : CircuitState :=
  let W := xs.length
  let xPad := (s.allocBus W).1
  let s1 := (s.allocBus W).2
  let yPad := (s1.allocBus W).1
  let s2 := (s1.allocBus W).2
  have hxPad_lt : ∀ w ∈ xPad, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
  have hyPad_lt : ∀ w ∈ yPad, w < s2.nWires := fun w hw => (allocBus_bounds W s1 w hw).2
  let s3 := clampConstGadget s2 xPad hxPad_lt 0
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 xPad hxPad_lt 0).1.1
  let s4 := clampConstGadget s3 yPad (fun w hw => lt_of_lt_of_le (hyPad_lt w hw) hs23) 0
  have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 yPad _ 0).1.1
  let wires := (xs ++ xPad) ++ (ys ++ yPad) ++ zs
  have hlen : wires.length = 3 * (2 * W) := by
    simp only [wires, xPad, yPad, List.length_append, allocBus_length]
    omega
  s4.addGate ⟨.mulModEq (2 ^ (2 * W)) (2 * W), wires⟩ hlen (by
    intro w hw
    have hs04 : s.nWires ≤ s4.nWires :=
      le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hs23 hs34)
    simp only [wires, List.mem_append] at hw
    rcases hw with ((h1 | h2) | (h3 | h4)) | h5
    · exact lt_of_lt_of_le (hxs w h1) hs04
    · exact lt_of_lt_of_le (hxPad_lt w h2) (le_trans hs23 hs34)
    · exact lt_of_lt_of_le (hys w h3) hs04
    · exact lt_of_lt_of_le (hyPad_lt w h4) (le_trans hs23 hs34)
    · exact lt_of_lt_of_le (hzs w h5) hs04)

private lemma bitsToNatList_replicate_false (n : ℕ) :
    bitsToNatList (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNatList, ih]

theorem schoolbookMulGadget_spec (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    ExtendsUniquely s (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs)
      (fun val => busVal xs val * busVal ys val = busVal zs val) ∧
    (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs).edgeCount ≤ s.edgeCount + 8 * xs.length + 2 ∧
    (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity ≤ max s.maxGateArity (6 * xs.length) := by
  set W := xs.length
  unfold schoolbookMulGadget
  dsimp only
  set xPad := (s.allocBus W).1
  set s1 := (s.allocBus W).2
  set yPad := (s1.allocBus W).1
  set s2 := (s1.allocBus W).2
  have hxPad_len : xPad.length = W := allocBus_length W s
  have hyPad_len : yPad.length = W := allocBus_length W s1
  have hxPad_lt : ∀ w ∈ xPad, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
  have hyPad_lt : ∀ w ∈ yPad, w < s2.nWires := fun w hw => (allocBus_bounds W s1 w hw).2
  set s3 := clampConstGadget s2 xPad hxPad_lt 0
  have hclX := clampConstGadget_spec s2 xPad hxPad_lt 0
  set s4 := clampConstGadget s3 yPad (fun w hw => lt_of_lt_of_le (hyPad_lt w hw) hclX.1.1) 0
  have hclY := clampConstGadget_spec s3 yPad (fun w hw => lt_of_lt_of_le (hyPad_lt w hw) hclX.1.1) 0
  set wires := (xs ++ xPad) ++ (ys ++ yPad) ++ zs
  have hmul_pred : ∀ val,
      gatePred (.mulModEq (2 ^ (2 * W)) (2 * W)) (wires.map val) ↔
        (busVal xs val + 2 ^ W * busVal xPad val) * (busVal ys val + 2 ^ W * busVal yPad val) % 2 ^ (2 * W) =
          busVal zs val := by
    intro val
    have hL1 : (xs ++ xPad).length = 2 * W := by simp [hxPad_len]; omega
    have hL2 : (ys ++ yPad).length = 2 * W := by simp [hyPad_len]; omega
    have htake : (wires.map val).take (2 * W) = (xs ++ xPad).map val := by
      have hlen1 : ((xs ++ xPad).map val).length = 2 * W := by rw [List.length_map, hL1]
      change (((xs ++ xPad) ++ (ys ++ yPad) ++ zs).map val).take (2 * W) = (xs ++ xPad).map val
      rw [List.map_append, List.map_append, List.append_assoc, List.take_append,
          List.take_of_length_le (le_of_eq hlen1), hlen1, Nat.sub_self, List.take_zero, List.append_nil]
    have hmid : ((wires.map val).drop (2 * W)).take (2 * W) = (ys ++ yPad).map val := by
      have hlen1 : ((xs ++ xPad).map val).length = 2 * W := by rw [List.length_map, hL1]
      have hlen2 : ((ys ++ yPad).map val).length = 2 * W := by rw [List.length_map, hL2]
      change ((((xs ++ xPad) ++ (ys ++ yPad) ++ zs).map val).drop (2 * W)).take (2 * W) = (ys ++ yPad).map val
      rw [List.map_append, List.map_append, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (le_of_eq hlen1), List.nil_append, hlen1, Nat.sub_self, List.drop_zero,
          List.take_append, List.take_of_length_le (le_of_eq hlen2), hlen2, Nat.sub_self,
          List.take_zero, List.append_nil]
    have hlast : (wires.map val).drop (2 * (2 * W)) = zs.map val := by
      have hlen12 : (((xs ++ xPad) ++ (ys ++ yPad)).map val).length = 2 * (2 * W) := by
        rw [List.length_map, List.length_append, hL1, hL2]; omega
      change (((xs ++ xPad) ++ (ys ++ yPad) ++ zs).map val).drop (2 * (2 * W)) = zs.map val
      rw [List.map_append, List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen12),
          List.nil_append, hlen12, Nat.sub_self, List.drop_zero]
    unfold gatePred
    dsimp only
    rw [htake, hmid, hlast]
    have hlt1 : bitsToNatList ((xs ++ xPad).map val) < 2 ^ (2 * W) := by
      have := bitsToNatList_lt ((xs ++ xPad).map val)
      rwa [List.length_map, hL1] at this
    have hlt2 : bitsToNatList ((ys ++ yPad).map val) < 2 ^ (2 * W) := by
      have := bitsToNatList_lt ((ys ++ yPad).map val)
      rwa [List.length_map, hL2] at this
    have hlt3 : bitsToNatList (zs.map val) < 2 ^ (2 * W) := by
      have := bitsToNatList_lt (zs.map val)
      rwa [List.length_map, ← hxz] at this
    have hlenW : (wires.map val).length = 3 * (2 * W) := by
      simp [wires, hxPad_len, hyPad_len]; omega
    have hb1 : bitsToNatList ((xs ++ xPad).map val) = busVal xs val + 2 ^ W * busVal xPad val := by
      simpa [busVal] using busVal_append xs xPad val
    have hb2 : bitsToNatList ((ys ++ yPad).map val) = busVal ys val + 2 ^ W * busVal yPad val := by
      have h := busVal_append ys yPad val
      rw [← hxy] at h
      simpa [busVal] using h
    rw [hb1] at hlt1
    rw [hb2] at hlt2
    rw [hb1, hb2]
    simp only [hlenW, hlt1, hlt2, hlt3, true_and]
    rfl
  rcases hclX.1 with ⟨hw23, gX, hgX, hindX, hexX, huniqX⟩
  rcases hclY.1 with ⟨hw34, gY, hgY, hindY, hexY, huniqY⟩
  set gMul : GateSpec := ⟨.mulModEq (2 ^ (2 * W)) (2 * W), wires⟩
  have hs04 : s.nWires ≤ s4.nWires :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hw23 hw34)
  refine ⟨⟨hs04, gX ++ gY ++ [gMul], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change s4.gates ++ [gMul] = s.gates ++ (gX ++ gY ++ [gMul])
    rw [hgY, hgX]; change s.gates ++ gX ++ gY ++ [gMul] = _; simp [List.append_assoc]
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (h1 | h2) | rfl
    · exact hindX g h1
    · exact hindY g h2
    · rfl
  · intro val
    constructor
    · intro hmul
      let v2 : ℕ → Bool := fun i => if i < s.nWires then val i else false
      have hv2_old : ∀ i < s.nWires, v2 i = val i := fun i hi => by simp [v2, hi]
      have hv2_xPad : busVal xPad v2 = 0 := by
        have hmap : xPad.map v2 = List.replicate W false := by
          apply List.ext_getElem; · simp [hxPad_len]
          · intro j hj1 hj2
            have hjW : j < W := by simpa [hxPad_len] using hj1
            simp only [List.getElem_map, List.getElem_replicate]
            rw [allocBus_getElem W s j hjW]; simp [v2]
        unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false W
      have hv2_yPad : busVal yPad v2 = 0 := by
        have hmap : yPad.map v2 = List.replicate W false := by
          apply List.ext_getElem; · simp [hyPad_len]
          · intro j hj1 hj2
            have hjW : j < W := by simpa [hyPad_len] using hj1
            simp only [List.getElem_map, List.getElem_replicate]
            have hidx : yPad[j]'(by omega) = s.nWires + W + j := allocBus_getElem W s1 j hjW
            rw [hidx]; simp [v2, show ¬ (s.nWires + W + j < s.nWires) by omega]
        unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false W
      obtain ⟨v3, hv3_eq, hv3_sat⟩ := (hexX v2).mp hv2_xPad
      have hv3_yPad : busVal yPad v3 = 0 := by
        rw [busVal_congr (fun w hw => hv3_eq w (hyPad_lt w hw))]; exact hv2_yPad
      obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hexY v3).mp hv3_yPad
      have hv4_old : ∀ i < s.nWires, v4 i = val i := fun i hi =>
        (hv4_eq i (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hi (Nat.le_add_right _ _))
          (Nat.le_add_right _ _)) hw23)).trans
        ((hv3_eq i (lt_of_lt_of_le (lt_of_lt_of_le hi (Nat.le_add_right _ _)) (Nat.le_add_right _ _))).trans
          (hv2_old i hi))
      refine ⟨v4, hv4_old, ?_⟩
      rw [gatesSat_append, gatesSat_append]
      refine ⟨⟨?_, hv4_sat⟩, ?_⟩
      · intro g hg
        have hmap : g.wires.map v4 = g.wires.map v3 :=
          List.map_congr_left (fun w hw => hv4_eq w (s3.hBounds g (by rw [hgX]; exact List.mem_append_right _ hg) w hw))
        rw [hmap]; exact hv3_sat g hg
      · intro g hg; rw [List.mem_singleton] at hg; subst hg
        rw [hmul_pred]
        have hx0 : busVal xPad v4 = 0 := by
          rw [busVal_congr (fun w hw => hv4_eq w (lt_of_lt_of_le (hxPad_lt w hw) hw23)),
              busVal_congr (fun w hw => hv3_eq w (hxPad_lt w hw))]
          exact hv2_xPad
        have hy0 : busVal yPad v4 = 0 := by
          rw [busVal_congr (fun w hw => hv4_eq w (lt_of_lt_of_le (hyPad_lt w hw) hw23))]
          exact hv3_yPad
        rw [hx0, hy0, busVal_congr (fun w hw => hv4_old w (hxs w hw)),
            busVal_congr (fun w hw => hv4_old w (hys w hw)),
            busVal_congr (fun w hw => hv4_old w (hzs w hw))]
        simp only [mul_zero, add_zero]
        have hlt_prod : busVal xs val * busVal ys val < 2 ^ (2 * W) := by
          rw [two_mul, pow_add]
          exact Nat.mul_lt_mul'' (busVal_lt xs val) (by simpa [hxy] using busVal_lt ys val)
        rw [Nat.mod_eq_of_lt hlt_prod]
        exact hmul
    · rintro ⟨v4, hv4_old, hsat⟩
      rw [gatesSat_append, gatesSat_append] at hsat
      have hx0 : busVal xPad v4 = 0 := (hexX v4).mpr ⟨v4, fun _ _ => rfl, hsat.1.1⟩
      have hy0 : busVal yPad v4 = 0 := (hexY v4).mpr ⟨v4, fun _ _ => rfl, hsat.1.2⟩
      have hm := (hmul_pred v4).mp (hsat.2 gMul (List.mem_singleton_self _))
      rw [hx0, hy0, busVal_congr (fun w hw => hv4_old w (hxs w hw)),
          busVal_congr (fun w hw => hv4_old w (hys w hw)),
          busVal_congr (fun w hw => hv4_old w (hzs w hw))] at hm
      simp only [mul_zero, add_zero] at hm
      have hlt_prod : busVal xs val * busVal ys val < 2 ^ (2 * W) := by
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul'' (busVal_lt xs val) (by simpa [hxy] using busVal_lt ys val)
      rwa [Nat.mod_eq_of_lt hlt_prod] at hm
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
    have hx1 : busVal xPad v₁ = 0 := (hexX v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1⟩
    have hx2 : busVal xPad v₂ = 0 := (hexX v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1⟩
    have hy1 : busVal yPad v₁ = 0 := (hexY v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.2⟩
    have hy2 : busVal yPad v₂ = 0 := (hexY v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.2⟩
    have h12 : ∀ j < s2.nWires, v₁ j = v₂ j := by
      intro j hj
      change j < s.nWires + W + W at hj
      by_cases h1 : j < s.nWires
      · exact heq j h1
      · by_cases h2 : j < s.nWires + W
        · have hjW : j - s.nWires < W := by omega
          have hjeq : j = xPad[j - s.nWires]'(by omega) := by
            rw [allocBus_getElem W s (j - s.nWires) hjW]; omega
          rw [hjeq]
          rw [busVal_eq_bitsToNat] at hx1 hx2
          have := congrFun (bitsToNat_injective xPad.length (hx1.trans hx2.symm)) ⟨j - s.nWires, by omega⟩
          simpa [List.get_eq_getElem] using this
        · have hjW : j - (s.nWires + W) < W := by omega
          have hjeq : j = yPad[j - (s.nWires + W)]'(by omega) := by
            rw [allocBus_getElem W s1 (j - (s.nWires + W)) hjW]
            change j = s.nWires + W + (j - (s.nWires + W))
            omega
          rw [hjeq]
          rw [busVal_eq_bitsToNat] at hy1 hy2
          have := congrFun (bitsToNat_injective yPad.length (hy1.trans hy2.symm)) ⟨j - (s.nWires + W), by omega⟩
          simpa [List.get_eq_getElem] using this
    have h13 := huniqX v₁ v₂ h12 hsat1.1.1 hsat2.1.1
    exact huniqY v₁ v₂ h13 hsat1.1.2 hsat2.1.2 i hi
  · simp only [addGate, edgeCount, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : s3.edgeCount ≤ s.edgeCount + W + 1 := by
      simpa [s3, s2, s1, allocBus_edgeCount, hxPad_len] using hclX.2.1
    have h2 : s4.edgeCount ≤ s3.edgeCount + W + 1 := by
      simpa [s4, hyPad_len] using hclY.2.1
    have hlw : wires.length = 6 * W := by simp [wires, hxPad_len, hyPad_len]; omega
    change s4.edgeCount + wires.length ≤ s.edgeCount + 8 * W + 2
    omega
  · apply addGate_maxGateArity_le _ _ _ _
    · have h1 : s3.maxGateArity ≤ max s.maxGateArity 1 := by
        simpa [s3, s2, s1, allocBus_maxGateArity] using hclX.2.2
      have h2 : s4.maxGateArity ≤ max s3.maxGateArity 1 := by
        simpa [s4] using hclY.2.2
      by_cases hW0 : W = 0
      · have hs4eq : s4.maxGateArity = s.maxGateArity := by
          have hxlen0 : xPad.length = 0 := by omega
          have hylen0 : yPad.length = 0 := by omega
          have hcl_nil : ∀ (t : CircuitState) (l : List ℕ) (hl : ∀ w ∈ l, w < t.nWires),
              l.length = 0 → (clampConstGadget t l hl 0).maxGateArity = t.maxGateArity := by
            intro t l hl hl0
            have hnil : l = [] := List.eq_nil_of_length_eq_zero hl0
            subst hnil
            simp [clampConstGadget, addGates, maxGateArity]
          have hs3eq : s3.maxGateArity = s2.maxGateArity := hcl_nil s2 xPad hxPad_lt hxlen0
          have hs4eq' : s4.maxGateArity = s3.maxGateArity := hcl_nil s3 yPad _ hylen0
          rw [hs4eq', hs3eq]; simp [s2, s1, allocBus_maxGateArity]
        rw [hs4eq]; exact le_max_left _ _
      · have h16 : 1 ≤ 6 * W := by omega
        exact le_trans h2 (max_le (le_trans h1 (max_le (le_max_left _ _) (le_trans h16 (le_max_right _ _))))
          (le_trans h16 (le_max_right _ _)))
    · have hlw : gMul.wires.length = 6 * W := by simp [gMul, wires, hxPad_len, hyPad_len]; omega
      change wires.length ≤ max s.maxGateArity (6 * W)
      rw [show wires.length = 6 * W from hlw]; exact le_max_right _ _


/-- Helper: structurally-recursive carry-propagation chain over `j = 0, ..., L - 1`. -/
def carryChainAux (w b : ℕ) (cBus zBus carryBus : ℕ → List ℕ)
    (hcLen : ∀ j, (cBus j).length = w) (hzLen : ∀ j, (zBus j).length = b)
    (hcarLen : ∀ j, (carryBus j).length = w) (s : CircuitState) :
    (L : ℕ) →
    (hcBnd : ∀ j < L, ∀ u ∈ cBus j, u < s.nWires) →
    (hzBnd : ∀ j < L, ∀ u ∈ zBus j, u < s.nWires) →
    (hcarBnd : ∀ j ≤ L, ∀ u ∈ carryBus j, u < s.nWires) →
    { s' : CircuitState // s.nWires ≤ s'.nWires }
  | 0, _, _, _ => ⟨s, le_rfl⟩
  | L + 1, hcBnd, hzBnd, hcarBnd =>
    let prev := carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L
      (fun j hj => hcBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hzBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hcarBnd j (by omega))
    let s1 := prev.val
    have hs01 : s.nWires ≤ s1.nWires := prev.property
    let pad1 := (s1.allocBus b).1
    let s2 := (s1.allocBus b).2
    let pad2 := (s2.allocBus b).1
    let s3 := (s2.allocBus b).2
    have hp1_lt : ∀ u ∈ pad1, u < s3.nWires := fun u hu =>
      lt_of_lt_of_le (allocBus_bounds b s1 u hu).2 (Nat.le_add_right _ _)
    have hp2_lt : ∀ u ∈ pad2, u < s3.nWires := fun u hu => (allocBus_bounds b s2 u hu).2
    let s4 := clampConstGadget s3 pad1 hp1_lt 0
    have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 pad1 hp1_lt 0).1.1
    let s5 := clampConstGadget s4 pad2 (fun u hu => lt_of_lt_of_le (hp2_lt u hu) hs34) 0
    have hs45 : s4.nWires ≤ s5.nWires := (clampConstGadget_spec s4 pad2 _ 0).1.1
    have hs05 : s.nWires ≤ s5.nWires :=
      le_trans (le_trans (le_trans hs01 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (le_trans hs34 hs45)
    let lhs1 := cBus L ++ pad1
    let lhs2 := carryBus L ++ pad2
    let rhs := zBus L ++ carryBus (L + 1)
    have hL12 : lhs1.length = lhs2.length := by simp [lhs1, lhs2, pad1, pad2, hcLen, hcarLen, allocBus_length]
    have hL1r : lhs1.length = rhs.length := by simp [lhs1, rhs, pad1, hcLen, hzLen, hcarLen, allocBus_length]; omega
    have hB1 : ∀ u ∈ lhs1, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hcBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hp1_lt u h) (le_trans hs34 hs45)
    have hB2 : ∀ u ∈ lhs2, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hcarBnd L (Nat.le_succ L) u h) hs05
      · exact lt_of_lt_of_le (hp2_lt u h) (le_trans hs34 hs45)
    have hBr : ∀ u ∈ rhs, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hzBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hcarBnd (L + 1) le_rfl u h) hs05
    let s6 := addGadget s5 lhs1 lhs2 rhs hL12 hL1r hB1 hB2 hBr
    ⟨s6, le_trans hs05 (addGadget_spec s5 lhs1 lhs2 rhs hL12 hL1r hB1 hB2 hBr).1.1⟩

theorem carryChainAux_spec (w b : ℕ) (cBus zBus carryBus : ℕ → List ℕ)
    (hcLen : ∀ j, (cBus j).length = w) (hzLen : ∀ j, (zBus j).length = b)
    (hcarLen : ∀ j, (carryBus j).length = w) (s : CircuitState) (L : ℕ)
    (hcBnd : ∀ j < L, ∀ u ∈ cBus j, u < s.nWires)
    (hzBnd : ∀ j < L, ∀ u ∈ zBus j, u < s.nWires)
    (hcarBnd : ∀ j ≤ L, ∀ u ∈ carryBus j, u < s.nWires) :
    let s' := (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val
    s'.edgeCount ≤ s.edgeCount + L * (7 * (w + b) + 6) ∧
    s'.maxGateArity ≤ max s.maxGateArity 5 ∧
    ExtendsUniquely s s' (fun val => ∀ j < L,
      busVal (cBus j) val + busVal (carryBus j) val =
        busVal (zBus j) val + 2 ^ b * busVal (carryBus (j + 1)) val) := by
  induction L with
  | zero =>
    refine ⟨by simp [carryChainAux], by simp [carryChainAux], ?_⟩
    have hT : (fun val : ℕ → Bool => ∀ j < 0,
        busVal (cBus j) val + busVal (carryBus j) val =
          busVal (zBus j) val + 2 ^ b * busVal (carryBus (j + 1)) val) = (fun _ => True) := by
      funext _; exact propext ⟨fun _ => trivial, fun _ j hj => by omega⟩
    rw [hT]; exact ExtendsUniquely.refl s
  | succ L ih =>
    have ih' := ih (fun j hj => hcBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hzBnd j (Nat.lt_succ_of_lt hj)) (fun j hj => hcarBnd j (by omega))
    dsimp only [carryChainAux]
    set prev := carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L
      (fun j hj => hcBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hzBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hcarBnd j (by omega))
    set s1 := prev.val
    have hs01 : s.nWires ≤ s1.nWires := prev.property
    set pad1 := (s1.allocBus b).1
    set s2 := (s1.allocBus b).2
    set pad2 := (s2.allocBus b).1
    set s3 := (s2.allocBus b).2
    have hp1_lt : ∀ u ∈ pad1, u < s3.nWires := fun u hu =>
      lt_of_lt_of_le (allocBus_bounds b s1 u hu).2 (Nat.le_add_right _ _)
    have hp2_lt : ∀ u ∈ pad2, u < s3.nWires := fun u hu => (allocBus_bounds b s2 u hu).2
    set s4 := clampConstGadget s3 pad1 hp1_lt 0
    have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 pad1 hp1_lt 0).1.1
    set s5 := clampConstGadget s4 pad2 (fun u hu => lt_of_lt_of_le (hp2_lt u hu) hs34) 0
    set lhs1 := cBus L ++ pad1
    set lhs2 := carryBus L ++ pad2
    set rhs := zBus L ++ carryBus (L + 1)
    have hcl1 := clampConstGadget_spec s3 pad1 hp1_lt 0
    have hcl2 := clampConstGadget_spec s4 pad2 (fun u hu => lt_of_lt_of_le (hp2_lt u hu) hs34) 0
    have hs45 : s4.nWires ≤ s5.nWires := hcl2.1.1
    have hs05 : s.nWires ≤ s5.nWires :=
      le_trans (le_trans (le_trans hs01 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (le_trans hs34 hs45)
    have hL12 : lhs1.length = lhs2.length := by simp [lhs1, lhs2, pad1, pad2, hcLen, hcarLen, allocBus_length]
    have hL1r : lhs1.length = rhs.length := by simp [lhs1, rhs, pad1, hcLen, hzLen, hcarLen, allocBus_length]; omega
    have hB1 : ∀ u ∈ lhs1, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hcBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hp1_lt u h) (le_trans hs34 hs45)
    have hB2 : ∀ u ∈ lhs2, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hcarBnd L (Nat.le_succ L) u h) hs05
      · exact lt_of_lt_of_le (hp2_lt u h) (le_trans hs34 hs45)
    have hBr : ∀ u ∈ rhs, u < s5.nWires := by
      intro u hu; rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hzBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hcarBnd (L + 1) le_rfl u h) hs05
    have hadd := addGadget_spec s5 lhs1 lhs2 rhs hL12 hL1r hB1 hB2 hBr
    set s6 := addGadget s5 lhs1 lhs2 rhs hL12 hL1r hB1 hB2 hBr
    have hstep : ExtendsUniquely s1 s6 (fun val =>
        busVal (cBus L) val + busVal (carryBus L) val =
          busVal (zBus L) val + 2 ^ b * busVal (carryBus (L + 1)) val) := by
      rcases hcl1.1 with ⟨hw34, g1, hg1, hind1, hex1, huniq1⟩
      rcases hcl2.1 with ⟨hw45, g2, hg2, hind2, hex2, huniq2⟩
      rcases hadd.1 with ⟨hw56, g3, hg3, hind3, hex3, huniq3⟩
      have hs16 : s1.nWires ≤ s6.nWires :=
        le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hw34 (le_trans hw45 hw56))
      refine ⟨hs16, g1 ++ g2 ++ g3, by rw [hg3, hg2, hg1]; change s1.gates ++ g1 ++ g2 ++ g3 = _; simp [List.append_assoc], ?_, ?_, ?_⟩
      · intro g hg; simp only [List.mem_append] at hg
        rcases hg with (h | h) | h; exact hind1 g h; exact hind2 g h; exact hind3 g h
      · intro val
        constructor
        · intro heqL
          let v3 : ℕ → Bool := fun i => if i < s1.nWires then val i else false
          have hv3_old : ∀ i < s1.nWires, v3 i = val i := fun i hi => by simp [v3, hi]
          have hv3_p1 : busVal pad1 v3 = 0 := by
            have hmap : pad1.map v3 = List.replicate b false := by
              apply List.ext_getElem; · simp [pad1, allocBus_length]
              · intro r hr1 hr2; have hr : r < b := by simpa [pad1, allocBus_length] using hr1
                simp only [List.getElem_map, List.getElem_replicate]
                rw [allocBus_getElem b s1 r hr]; simp [v3]
            unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false b
          have hv3_p2 : busVal pad2 v3 = 0 := by
            have hmap : pad2.map v3 = List.replicate b false := by
              apply List.ext_getElem; · simp [pad2, allocBus_length]
              · intro r hr1 hr2; have hr : r < b := by simpa [pad2, allocBus_length] using hr1
                simp only [List.getElem_map, List.getElem_replicate]
                have hidx : pad2[r]'(by rw [allocBus_length]; exact hr) = s1.nWires + b + r :=
                  allocBus_getElem b s2 r hr
                rw [hidx]; simp [v3, show ¬ (s1.nWires + b + r < s1.nWires) by omega]
            unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false b
          obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex1 v3).mp hv3_p1
          have hv4_p2 : busVal pad2 v4 = 0 := by
            rw [busVal_congr (fun u hu => hv4_eq u (hp2_lt u hu))]; exact hv3_p2
          obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hex2 v4).mp hv4_p2
          have hv5_old : ∀ i < s1.nWires, v5 i = val i := fun i hi =>
            (hv5_eq i (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hi (Nat.le_add_right _ _))
              (Nat.le_add_right _ _)) hw34)).trans
            ((hv4_eq i (lt_of_lt_of_le (lt_of_lt_of_le hi (Nat.le_add_right _ _)) (Nat.le_add_right _ _))).trans
              (hv3_old i hi))
          have hadd_v5 : busVal lhs1 v5 + busVal lhs2 v5 = busVal rhs v5 := by
            have hp1 : busVal pad1 v5 = 0 := by
              rw [busVal_congr (fun u hu => hv5_eq u (lt_of_lt_of_le (hp1_lt u hu) hw34)),
                  busVal_congr (fun u hu => hv4_eq u (hp1_lt u hu))]
              exact hv3_p1
            have hp2 : busVal pad2 v5 = 0 := by
              rw [busVal_congr (fun u hu => hv5_eq u (lt_of_lt_of_le (hp2_lt u hu) hw34))]
              exact hv4_p2
            dsimp only [lhs1, lhs2, rhs]
            rw [busVal_append, busVal_append, busVal_append, hp1, hp2, hzLen L]
            simp only [mul_zero, add_zero]
            rw [busVal_congr (fun u hu => hv5_old u (lt_of_lt_of_le (hcBnd L (Nat.lt_succ_self L) u hu) hs01)),
                busVal_congr (fun u hu => hv5_old u (lt_of_lt_of_le (hcarBnd L (Nat.le_succ L) u hu) hs01)),
                busVal_congr (fun u hu => hv5_old u (lt_of_lt_of_le (hzBnd L (Nat.lt_succ_self L) u hu) hs01)),
                busVal_congr (fun u hu => hv5_old u (lt_of_lt_of_le (hcarBnd (L + 1) le_rfl u hu) hs01))]
            exact heqL
          obtain ⟨v6, hv6_eq, hv6_sat⟩ := (hex3 v5).mp hadd_v5
          refine ⟨v6, fun i hi => (hv6_eq i (lt_of_lt_of_le hi (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hw34 hw45)))).trans (hv5_old i hi), ?_⟩
          rw [gatesSat_append, gatesSat_append]
          refine ⟨⟨fun g hg => ?_, fun g hg => ?_⟩, hv6_sat⟩
          · have hmap : g.wires.map v6 = g.wires.map v4 :=
              List.map_congr_left (fun u hu =>
                (hv6_eq u (lt_of_lt_of_le (s4.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) u hu) hw45)).trans
                (hv5_eq u (s4.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) u hu)))
            rw [hmap]; exact hv4_sat g hg
          · have hmap : g.wires.map v6 = g.wires.map v5 :=
              List.map_congr_left (fun u hu => hv6_eq u (s5.hBounds g (by rw [hg2]; exact List.mem_append_right _ hg) u hu))
            rw [hmap]; exact hv5_sat g hg
        · rintro ⟨v6, hv6_old, hsat⟩
          rw [gatesSat_append, gatesSat_append] at hsat
          have hp1 : busVal pad1 v6 = 0 := (hex1 v6).mpr ⟨v6, fun _ _ => rfl, hsat.1.1⟩
          have hp2 : busVal pad2 v6 = 0 := (hex2 v6).mpr ⟨v6, fun _ _ => rfl, hsat.1.2⟩
          have ha := (hex3 v6).mpr ⟨v6, fun _ _ => rfl, hsat.2⟩
          dsimp only [lhs1, lhs2, rhs] at ha
          rw [busVal_append, busVal_append, busVal_append, hp1, hp2, hzLen L] at ha
          simp only [mul_zero, add_zero] at ha
          rw [busVal_congr (fun u hu => hv6_old u (lt_of_lt_of_le (hcBnd L (Nat.lt_succ_self L) u hu) hs01)),
              busVal_congr (fun u hu => hv6_old u (lt_of_lt_of_le (hcarBnd L (Nat.le_succ L) u hu) hs01)),
              busVal_congr (fun u hu => hv6_old u (lt_of_lt_of_le (hzBnd L (Nat.lt_succ_self L) u hu) hs01)),
              busVal_congr (fun u hu => hv6_old u (lt_of_lt_of_le (hcarBnd (L + 1) le_rfl u hu) hs01))] at ha
          exact ha
      · intro v₁ v₂ heq hsat1 hsat2 i hi
        rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
        have hp1_1 : busVal pad1 v₁ = 0 := (hex1 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1⟩
        have hp1_2 : busVal pad1 v₂ = 0 := (hex1 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1⟩
        have hp2_1 : busVal pad2 v₁ = 0 := (hex2 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.2⟩
        have hp2_2 : busVal pad2 v₂ = 0 := (hex2 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.2⟩
        have h13 : ∀ j < s3.nWires, v₁ j = v₂ j := by
          intro j hj
          change j < s1.nWires + b + b at hj
          by_cases h1 : j < s1.nWires
          · exact heq j h1
          · by_cases h2 : j < s1.nWires + b
            · have hjb : j - s1.nWires < b := by omega
              have hjeq : j = pad1[j - s1.nWires]'(by rw [allocBus_length]; exact hjb) := by
                rw [allocBus_getElem b s1 (j - s1.nWires) hjb]; omega
              rw [hjeq]; rw [busVal_eq_bitsToNat] at hp1_1 hp1_2
              have := congrFun (bitsToNat_injective pad1.length (hp1_1.trans hp1_2.symm))
                ⟨j - s1.nWires, by rw [allocBus_length]; exact hjb⟩
              simpa [List.get_eq_getElem] using this
            · have hjb : j - (s1.nWires + b) < b := by omega
              have hjeq : j = pad2[j - (s1.nWires + b)]'(by rw [allocBus_length]; exact hjb) := by
                have := allocBus_getElem b s2 (j - (s1.nWires + b)) hjb
                change pad2[j - (s1.nWires + b)]'(by rw [allocBus_length]; exact hjb) =
                  s1.nWires + b + (j - (s1.nWires + b)) at this
                omega
              rw [hjeq]; rw [busVal_eq_bitsToNat] at hp2_1 hp2_2
              have := congrFun (bitsToNat_injective pad2.length (hp2_1.trans hp2_2.symm))
                ⟨j - (s1.nWires + b), by rw [allocBus_length]; exact hjb⟩
              simpa [List.get_eq_getElem] using this
        exact huniq3 v₁ v₂ (huniq2 v₁ v₂ (huniq1 v₁ v₂ h13 hsat1.1.1 hsat2.1.1) hsat1.1.2 hsat2.1.2)
          hsat1.2 hsat2.2 i hi
    have hdep : DependsBelow s.nWires (fun val =>
        busVal (cBus L) val + busVal (carryBus L) val =
          busVal (zBus L) val + 2 ^ b * busVal (carryBus (L + 1)) val) := by
      intro v₁ v₂ heq
      dsimp only
      rw [busVal_congr (fun u hu => heq u (hcBnd L (Nat.lt_succ_self L) u hu)),
          busVal_congr (fun u hu => heq u (hcarBnd L (Nat.le_succ L) u hu)),
          busVal_congr (fun u hu => heq u (hzBnd L (Nat.lt_succ_self L) u hu)),
          busVal_congr (fun u hu => heq u (hcarBnd (L + 1) le_rfl u hu))]
    have hcomb := ih'.2.2.trans hstep hdep
    have hequiv : (fun val => (∀ j < L, busVal (cBus j) val + busVal (carryBus j) val =
            busVal (zBus j) val + 2 ^ b * busVal (carryBus (j + 1)) val) ∧
          busVal (cBus L) val + busVal (carryBus L) val =
            busVal (zBus L) val + 2 ^ b * busVal (carryBus (L + 1)) val) =
        (fun val => ∀ j < L + 1, busVal (cBus j) val + busVal (carryBus j) val =
          busVal (zBus j) val + 2 ^ b * busVal (carryBus (j + 1)) val) := by
      funext val
      refine propext ⟨fun ⟨h1, h2⟩ j hj => ?_, fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h L (Nat.lt_succ_self L)⟩⟩
      by_cases hjL : j = L
      · subst hjL; exact h2
      · exact h1 j (by omega)
    rw [hequiv] at hcomb
    refine ⟨?_, ?_, hcomb⟩
    · have h1 := ih'.1
      have h2 : s4.edgeCount ≤ s1.edgeCount + b + 1 := by
        simpa [s4, s3, s2, pad1, allocBus_edgeCount, allocBus_length] using hcl1.2.1
      have h3 : s5.edgeCount ≤ s4.edgeCount + b + 1 := by
        simpa [s5, pad2, allocBus_length] using hcl2.2.1
      have h4 := hadd.2.1
      have hlen1 : lhs1.length = w + b := by simp [lhs1, pad1, hcLen, allocBus_length]
      rw [hlen1] at h4
      calc s6.edgeCount ≤ s1.edgeCount + (7 * (w + b) + 6) := by omega
        _ ≤ s.edgeCount + L * (7 * (w + b) + 6) + (7 * (w + b) + 6) := by omega
        _ = s.edgeCount + (L + 1) * (7 * (w + b) + 6) := by ring
    · have h1 := ih'.2.1
      have h2 : s4.maxGateArity ≤ max s1.maxGateArity 1 := by
        simpa [s4, s3, s2, allocBus_maxGateArity] using hcl1.2.2
      have h3 : s5.maxGateArity ≤ max s4.maxGateArity 1 := by
        simpa [s5] using hcl2.2.2
      have h4 := hadd.2.2
      omega

/-- Telescoping identity for carry propagation over `L` base-`2^b` words. -/
lemma carry_telescoping (L b : ℕ) (c z carry : ℕ → ℕ)
    (h0 : carry 0 = 0)
    (hstep : ∀ j < L, c j + carry j = z j + 2 ^ b * carry (j + 1)) :
    ∑ j : Fin L, c j.val * 2 ^ (b * j.val) =
      (∑ j : Fin L, z j.val * 2 ^ (b * j.val)) + carry L * 2 ^ (b * L) := by
  induction L with
  | zero => simp [h0]
  | succ L ih =>
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep L (Nat.lt_succ_self L)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul := congrArg (· * 2 ^ (b * L)) hlast
    have hpow : 2 ^ b * carry (L + 1) * 2 ^ (b * L) = carry (L + 1) * 2 ^ (b * (L + 1)) := by
      have : 2 ^ b * 2 ^ (b * L) = 2 ^ (b * (L + 1)) := by
        rw [← pow_add]; congr 1; ring
      linarith [show 2 ^ b * carry (L + 1) * 2 ^ (b * L) = carry (L + 1) * (2 ^ b * 2 ^ (b * L)) by ring,
        congrArg (carry (L + 1) * ·) this]
    linarith


/-- Helper: splitting a `K * b`-bit bus into `K` `b`-bit chunks recovers its unsigned value. -/
lemma busVal_eq_chunk_sum {L : List ℕ} {K b : ℕ} (hL : L.length = K * b) (val : ℕ → Bool) :
    busVal L val = ∑ j : Fin K, busVal ((L.drop (j.val * b)).take b) val * 2 ^ (b * j.val) := by
  induction K generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
    subst this; simp [busVal, bitsToNatList]
  | succ K ih =>
    have hsplit : L = L.take b ++ L.drop b := (List.take_append_drop b L).symm
    have hlen_take : (L.take b).length = b := by
      rw [List.length_take, hL, Nat.min_eq_left (by nlinarith)]
    have hlen_drop : (L.drop b).length = K * b := by
      rw [List.length_drop, hL]
      have : (K + 1) * b = K * b + b := by ring
      omega
    conv_lhs => rw [hsplit]
    rw [busVal_append, hlen_take, ih hlen_drop, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, mul_zero, List.drop_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [List.drop_drop]
    have h1 : b + j.val * b = (j.val + 1) * b := by ring
    have h2 : 2 ^ b * (busVal ((L.drop ((j.val + 1) * b)).take b) val * 2 ^ (b * j.val)) =
        busVal ((L.drop ((j.val + 1) * b)).take b) val * 2 ^ (b * (j.val + 1)) := by
      rw [mul_left_comm, ← pow_add]; congr 2; ring
    rw [h1, h2]



/-! ### Modular Six-Layer FFT Multiplication Stages (`fftMulGadget`, `mulGadget`) -/

/-- Output bundle of Stage 0 (`fftPadStage`): zero-padded input/output buses and resulting state. -/
structure FFTPadResult (s : CircuitState) (xs ys zs : List ℕ) (D K₀ b : ℕ) where
  xPad : List ℕ
  yPad : List ℕ
  zPad : List ℕ
  state : CircuitState
  hnWires : s.nWires ≤ state.nWires
  hxPadLen : xPad.length = D * b - xs.length
  hyPadLen : yPad.length = D * b - ys.length
  hzPadLen : zPad.length = 2 * K₀ * b - zs.length
  hxFullLen : (xs ++ xPad).length = D * b
  hyFullLen : (ys ++ yPad).length = D * b
  hzFullLen : (zs ++ zPad).length = 2 * K₀ * b
  hxFullBnd : ∀ u ∈ xs ++ xPad, u < state.nWires
  hyFullBnd : ∀ u ∈ ys ++ yPad, u < state.nWires
  hzFullBnd : ∀ u ∈ zs ++ zPad, u < state.nWires

/-- Stage 0: allocate zero-padded tails for `xs`, `ys` (to length `D * b`) and `zs`
(to length `2 * K₀ * b`) and clamp all pad wires to `0`. -/
def fftPadStage (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    FFTPadResult s xs ys zs (FFTParams xs.length).D (FFTParams xs.length).K₀ (FFTParams xs.length).b :=
  let W := xs.length
  let b := (FFTParams W).b
  let K₀ := (FFTParams W).K₀
  let D := (FFTParams W).D
  have hMK : W ≤ K₀ * b := FFTParams.M_le_K₀_mul_b hW
  have h2KD : 2 * K₀ ≤ D := FFTParams.two_mul_K₀_le_D W
  have hWD : W ≤ D * b := le_trans hMK (Nat.mul_le_mul_right b (by omega))
  have h2WK : 2 * W ≤ 2 * K₀ * b := by
    calc 2 * W ≤ 2 * (K₀ * b) := Nat.mul_le_mul_left 2 hMK
      _ = 2 * K₀ * b := by ring
  let p1 := s.allocBus (D * b - W); let xPad := p1.1; let s1 := p1.2
  let p2 := s1.allocBus (D * b - W); let yPad := p2.1; let s2 := p2.2
  let p3 := s2.allocBus (2 * K₀ * b - 2 * W); let zPad := p3.1; let s3 := p3.2
  have hxp_lt : ∀ u ∈ xPad, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s u hu).2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hyp_lt : ∀ u ∈ yPad, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s1 u hu).2 (Nat.le_add_right _ _)
  have hzp_lt : ∀ u ∈ zPad, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
  let s4 := clampConstGadget s3 xPad hxp_lt 0
  have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 xPad hxp_lt 0).1.1
  have hyp_lt4 : ∀ u ∈ yPad, u < s4.nWires := fun u hu => lt_of_lt_of_le (hyp_lt u hu) hs34
  let s5 := clampConstGadget s4 yPad hyp_lt4 0
  have hs45 : s4.nWires ≤ s5.nWires := (clampConstGadget_spec s4 yPad hyp_lt4 0).1.1
  have hzp_lt5 : ∀ u ∈ zPad, u < s5.nWires := fun u hu => lt_of_lt_of_le (hzp_lt u hu) (le_trans hs34 hs45)
  let s6 := clampConstGadget s5 zPad hzp_lt5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 zPad hzp_lt5 0).1.1
  have hs36 : s3.nWires ≤ s6.nWires := le_trans hs34 (le_trans hs45 hs56)
  have hs06 : s.nWires ≤ s6.nWires :=
    le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hs36
  { xPad := xPad
    yPad := yPad
    zPad := zPad
    state := s6
    hnWires := hs06
    hxPadLen := allocBus_length _ s
    hyPadLen := by rw [← hxy]; exact allocBus_length _ s1
    hzPadLen := by rw [← hxz]; exact allocBus_length _ s2
    hxFullLen := by
      simp only [List.length_append, xPad, p1, allocBus_length]
      dsimp only [W, D, b] at hWD ⊢; omega
    hyFullLen := by
      simp only [List.length_append, yPad, p2, allocBus_length, ← hxy]
      dsimp only [W, D, b] at hWD ⊢; omega
    hzFullLen := by
      simp only [List.length_append, zPad, p3, allocBus_length, ← hxz]
      dsimp only [W, K₀, b] at h2WK ⊢; omega
    hxFullBnd := fun u hu => by
      rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hxs u h) hs06
      · exact lt_of_lt_of_le (hxp_lt u h) hs36
    hyFullBnd := fun u hu => by
      rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hys u h) hs06
      · exact lt_of_lt_of_le (hyp_lt u h) hs36
    hzFullBnd := fun u hu => by
      rw [List.mem_append] at hu; rcases hu with h | h
      · exact lt_of_lt_of_le (hzs u h) hs06
      · exact lt_of_lt_of_le (hzp_lt u h) hs36 }

/-- Output bundle of a 2D bus grid produced by an FFT stage (`R_o × R_i` words of width `w`). -/
structure FFTGridResult (s : CircuitState) (R_o R_i w : ℕ) where
  grid : ℕ → ℕ → List ℕ
  state : CircuitState
  hnWires : s.nWires ≤ state.nWires
  hlen : ∀ o < R_o, ∀ i < R_i, (grid o i).length = w
  hbnd : ∀ o < R_o, ∀ i < R_i, ∀ u ∈ grid o i, u < state.nWires

/-- Helper: one `dftLoopAux` pass packaged as an `FFTGridResult` (prevents `whnf` expansion). -/
def runDftLoop (p R_o R_i wIn wOut ω scale : ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ o < R_o, ∀ i < R_i, (inBus o i).length = wIn)
    (hInBnd : ∀ o < R_o, ∀ i < R_i, ∀ u ∈ inBus o i, u < s.nWires) :
    FFTGridResult s R_o R_i wOut :=
  match dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd with
  | ⟨(g, s'), hnw, hlen, hbnd⟩ => ⟨g, s', hnw, hlen, hbnd⟩

/-- Helper: one full `twiddleLoopAux` pass packaged as an `FFTGridResult`. -/
def runTwiddleLoop (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    FFTGridResult s R₁ R₂ w :=
  have hlt : ∀ k₁ < R₁, ∀ j₂ < R₂, k₁ * R₂ + j₂ < R₁ * R₂ := fun k₁ hk₁ j₂ hj₂ => by
    have : (k₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hk₁
    nlinarith
  match twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl with
  | ⟨(g, s'), hnw, hlen, hbnd⟩ =>
    ⟨g, s', hnw,
     fun k₁ hk₁ j₂ hj₂ => hlen k₁ hk₁ j₂ hj₂ (hlt k₁ hk₁ j₂ hj₂),
     fun k₁ hk₁ j₂ hj₂ u hu => hbnd k₁ hk₁ j₂ hj₂ (hlt k₁ hk₁ j₂ hj₂) u hu⟩

/-- Helper: one full `pointwiseMulLoopAux` pass packaged as an `FFTGridResult`. -/
def runPointwiseMulLoop (p R₁ R₂ w : ℕ) (s : CircuitState)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    FFTGridResult s R₁ R₂ w :=
  have hlt : ∀ k₁ < R₁, ∀ k₂ < R₂, k₁ * R₂ + k₂ < R₁ * R₂ := fun k₁ hk₁ k₂ hk₂ => by
    have : (k₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hk₁
    nlinarith
  match pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl with
  | ⟨(g, s'), hnw, hlen, hbnd⟩ =>
    ⟨g, s', hnw,
     fun k₁ hk₁ k₂ hk₂ => hlen k₁ hk₁ k₂ hk₂ (hlt k₁ hk₁ k₂ hk₂),
     fun k₁ hk₁ k₂ hk₂ u hu => hbnd k₁ hk₁ k₂ hk₂ (hlt k₁ hk₁ k₂ hk₂) u hu⟩

/-- Core forward Cooley–Tukey NTT stage parameterized by abstract dimensions `(p, R₁, R₂, D, b, w)`
(keeps `FFTParams` / `Nat.clog` out of recursive elaboration and `whnf`). -/
def fftForwardCore (p R₁ R₂ D b w : ℕ) (ρ : ZMod p) (hR12 : R₁ * R₂ = D)
    (s : CircuitState) (inFull : List ℕ)
    (hLen : inFull.length = D * b) (hBnd : ∀ u ∈ inFull, u < s.nWires) :
    FFTGridResult s R₁ R₂ w :=
  let inWord : ℕ → ℕ → List ℕ := fun j₂ j₁ => (inFull.drop ((j₁ * R₂ + j₂) * b)).take b
  have hin_len : ∀ j₂ < R₂, ∀ j₁ < R₁, (inWord j₂ j₁).length = b := fun j₂ hj₂ j₁ hj₁ => by
    rw [List.length_take, List.length_drop, hLen]
    have h1 : j₁ * R₂ + j₂ < D := by
      have : (j₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hj₁
      nlinarith
    have : (j₁ * R₂ + j₂) * b + b ≤ D * b := by
      calc (j₁ * R₂ + j₂) * b + b = (j₁ * R₂ + j₂ + 1) * b := by ring
        _ ≤ D * b := Nat.mul_le_mul_right b h1
    omega
  have hin_bnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ inWord j₂ j₁, u < s.nWires := fun _ _ _ _ u hu =>
    hBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  let L1 := runDftLoop p R₂ R₁ b w ((ρ ^ R₂).val) 1 s inWord hin_len hin_bnd
  let L2 := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) L1.state
    (fun k₁ j₂ => L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => L1.hlen j₂ hj₂ k₁ hk₁)
    (fun k₁ hk₁ j₂ hj₂ u hu => L1.hbnd j₂ hj₂ k₁ hk₁ u hu)
  let L3 := runDftLoop p R₁ R₂ w w ((ρ ^ R₁).val) 1 L2.state L2.grid L2.hlen L2.hbnd
  ⟨L3.grid, L3.state, le_trans L1.hnWires (le_trans L2.hnWires L3.hnWires), L3.hlen, L3.hbnd⟩

/-- Stage 1 (Layers 1–3): forward Cooley–Tukey NTT (`R₁`-DFT, twiddle `ρ^(k₁ * j₂)`, `R₂`-DFT)
on a `D * b`-bit padded operand bus. Reusable for both `x` and `y`. -/
def fftForwardStage {W : ℕ} (F : FFTPrimeData W) (s : CircuitState) (inFull : List ℕ)
    (hLen : inFull.length = (FFTParams W).D * (FFTParams W).b)
    (hBnd : ∀ u ∈ inFull, u < s.nWires) :
    FFTGridResult s (FFTParams W).R₁ (FFTParams W).R₂ F.w :=
  fftForwardCore F.p (FFTParams W).R₁ (FFTParams W).R₂ (FFTParams W).D (FFTParams W).b F.w
    F.ρ (FFTParams.R₁_mul_R₂ W) s inFull hLen hBnd

/-- Core pointwise modular multiplication + inverse Cooley–Tukey NTT stage parameterized by abstract
dimensions `(p, R₁, R₂, w)`. -/
def fftMulInvCore (p R₁ R₂ w : ℕ) (η D_inv : ZMod p)
    (s : CircuitState) (xHat yHat : ℕ → ℕ → List ℕ)
    (hxLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (xHat k₁ k₂).length = w)
    (hyLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (yHat k₁ k₂).length = w)
    (hxBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ xHat k₁ k₂, u < s.nWires)
    (hyBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ yHat k₁ k₂, u < s.nWires) :
    FFTGridResult s R₂ R₁ w :=
  let L4 := runPointwiseMulLoop p R₁ R₂ w s xHat yHat hxLen hyLen hxBnd hyBnd
  let L5a := runDftLoop p R₁ R₂ w w ((η ^ R₁).val) 1 L4.state L4.grid L4.hlen L4.hbnd
  let L5b := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val)
    L5a.state L5a.grid L5a.hlen L5a.hbnd
  let L5c := runDftLoop p R₂ R₁ w w ((η ^ R₂).val) D_inv.val
    L5b.state (fun j₂ k₁ => L5b.grid k₁ j₂)
    (fun j₂ hj₂ k₁ hk₁ => L5b.hlen k₁ hk₁ j₂ hj₂)
    (fun j₂ hj₂ k₁ hk₁ u hu => L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  ⟨L5c.grid, L5c.state,
    le_trans L4.hnWires (le_trans L5a.hnWires (le_trans L5b.hnWires L5c.hnWires)),
    L5c.hlen, L5c.hbnd⟩

/-- Stage 2 (Layers 4–5c): pointwise modular multiplication followed by inverse Cooley–Tukey NTT
(`R₂`-IDFT, inverse twiddle `η^(k₁ * j₂)`, `R₁`-IDFT scaled by `D_inv`). -/
def fftMulInvStage {W : ℕ} (F : FFTPrimeData W) (s : CircuitState)
    (xHat yHat : ℕ → ℕ → List ℕ)
    (hxLen : ∀ k₁ < (FFTParams W).R₁, ∀ k₂ < (FFTParams W).R₂, (xHat k₁ k₂).length = F.w)
    (hyLen : ∀ k₁ < (FFTParams W).R₁, ∀ k₂ < (FFTParams W).R₂, (yHat k₁ k₂).length = F.w)
    (hxBnd : ∀ k₁ < (FFTParams W).R₁, ∀ k₂ < (FFTParams W).R₂, ∀ u ∈ xHat k₁ k₂, u < s.nWires)
    (hyBnd : ∀ k₁ < (FFTParams W).R₁, ∀ k₂ < (FFTParams W).R₂, ∀ u ∈ yHat k₁ k₂, u < s.nWires) :
    FFTGridResult s (FFTParams W).R₂ (FFTParams W).R₁ F.w :=
  haveI : Fact F.p.Prime := ⟨F.hp⟩
  fftMulInvCore F.p (FFTParams W).R₁ (FFTParams W).R₂ F.w F.ρ⁻¹ F.D_inv s xHat yHat
    hxLen hyLen hxBnd hyBnd

/-- Core Stage 3 (Layer 6): carry propagation across `j = 0, …, 2 * K₀ - 1` parameterized by
abstract dimensions `(K₀, D, R₁, R₂, b, w)`. -/
def fftCarryCore (K₀ D R₁ R₂ b w : ℕ) (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D) (hR₂pos : 0 < R₂)
    (s : CircuitState) (cGrid : ℕ → ℕ → List ℕ) (zFull : List ℕ)
    (hcLen : ∀ j₂ < R₂, ∀ j₁ < R₁, (cGrid j₂ j₁).length = w)
    (hcBnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ cGrid j₂ j₁, u < s.nWires)
    (hzLen : zFull.length = 2 * K₀ * b)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) : CircuitState :=
  let zWord : ℕ → List ℕ := fun j => (zFull.drop (j * b)).take b
  let cConv : ℕ → List ℕ := fun j => cGrid (j % R₂) (j / R₂)
  let p1 := s.allocBus ((2 * K₀ + 1) * w); let carryFlat := p1.1; let s1 := p1.2
  let carryBus : ℕ → List ℕ := fun j => (carryFlat.drop (j * w)).take w
  have hcarChunk := yFlat_eq_flatMap_chunks s (2 * K₀ + 1) w
  have hcar0_lt : ∀ u ∈ carryBus 0, u < s1.nWires := fun u hu => (hcarChunk.2.2 0 (by omega) u hu).2
  let s2 := clampConstGadget s1 (carryBus 0) hcar0_lt 0
  have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 (carryBus 0) hcar0_lt 0).1.1
  have hcarCL_lt : ∀ u ∈ carryBus (2 * K₀), u < s2.nWires :=
    fun u hu => lt_of_lt_of_le (hcarChunk.2.2 (2 * K₀) (by omega) u hu).2 hs12
  let s3 := clampConstGadget s2 (carryBus (2 * K₀)) hcarCL_lt 0
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 (carryBus (2 * K₀)) hcarCL_lt 0).1.1
  have hs03 : s.nWires ≤ s3.nWires := le_trans (Nat.le_add_right _ _) (le_trans hs12 hs23)
  (carryChainAux w b
    (fun j => if j < 2 * K₀ then cConv j else List.replicate w 0)
    (fun j => if j < 2 * K₀ then zWord j else List.replicate b 0)
    (fun j => if j ≤ 2 * K₀ then carryBus j else List.replicate w 0)
    (fun j => by
      split_ifs with hj
      · exact hcLen (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
          ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD))
      · simp)
    (fun j => by
      split_ifs with hj
      · rw [List.length_take, List.length_drop, hzLen]
        have : j * b + b ≤ 2 * K₀ * b := by
          calc j * b + b = (j + 1) * b := by ring
            _ ≤ 2 * K₀ * b := Nat.mul_le_mul_right b hj
        omega
      · simp)
    (fun j => by
      split_ifs with hj
      · exact hcarChunk.1 j (by omega)
      · simp)
    s3 (2 * K₀)
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcBnd (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
        ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD)) u hu) hs03)
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hzBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) hs03)
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcarChunk.2.2 j (by omega) u hu).2 (le_trans hs12 hs23))).val

/-- Stage 3 (Layer 6): carry propagation across `j = 0, …, 2 * K₀ - 1` linking convolution
words `cGrid (j % R₂) (j / R₂)` to base-`2 ^ b` output words of `zFull`. -/
def fftCarryStage {W : ℕ} (F : FFTPrimeData W) (s : CircuitState)
    (cGrid : ℕ → ℕ → List ℕ) (zFull : List ℕ)
    (hcLen : ∀ j₂ < (FFTParams W).R₂, ∀ j₁ < (FFTParams W).R₁, (cGrid j₂ j₁).length = F.w)
    (hcBnd : ∀ j₂ < (FFTParams W).R₂, ∀ j₁ < (FFTParams W).R₁, ∀ u ∈ cGrid j₂ j₁, u < s.nWires)
    (hzLen : zFull.length = 2 * (FFTParams W).K₀ * (FFTParams W).b)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) : CircuitState :=
  fftCarryCore (FFTParams W).K₀ (FFTParams W).D (FFTParams W).R₁ (FFTParams W).R₂
    (FFTParams W).b F.w (FFTParams.two_mul_K₀_le_D W) (FFTParams.R₁_mul_R₂ W)
    (FFTParams.R₂_pos W) s cGrid zFull hcLen hcBnd hzLen hzBnd

/-- Core composition of stages 1–3 with abstract parameters (prevents `FFTParams` unfolding). -/
def fftMulPipeline (p K₀ D R₁ R₂ b w : ℕ) (ρ η D_inv : ZMod p)
    (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D) (hR₂pos : 0 < R₂)
    (s : CircuitState) (xFull yFull zFull : List ℕ)
    (hxLen : xFull.length = D * b) (hyLen : yFull.length = D * b) (hzLen : zFull.length = 2 * K₀ * b)
    (hxBnd : ∀ u ∈ xFull, u < s.nWires) (hyBnd : ∀ u ∈ yFull, u < s.nWires)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) : CircuitState :=
  let fx := fftForwardCore p R₁ R₂ D b w ρ hR12 s xFull hxLen hxBnd
  let fy := fftForwardCore p R₁ R₂ D b w ρ hR12 fx.state yFull hyLen
    (fun u hu => lt_of_lt_of_le (hyBnd u hu) fx.hnWires)
  let inv := fftMulInvCore p R₁ R₂ w η D_inv fy.state fx.grid fy.grid fx.hlen fy.hlen
    (fun k₁ hk₁ k₂ hk₂ u hu => lt_of_lt_of_le (fx.hbnd k₁ hk₁ k₂ hk₂ u hu) fy.hnWires) fy.hbnd
  fftCarryCore K₀ D R₁ R₂ b w h2KD hR12 hR₂pos inv.state inv.grid zFull inv.hlen inv.hbnd hzLen
    (fun u hu => lt_of_lt_of_le (hzBnd u hu) (le_trans fx.hnWires (le_trans fy.hnWires inv.hnWires)))

/-- **Proposition 1 (`prop:fft-mul`) — Six-Layer Cooley–Tukey Linear-Edge FFT Multiplication Gadget**:
for `W = xs.length ≥ 16` and `F : FFTPrimeData W`, constructs a unit-multiplicity `CircuitState`
extension enforcing `busVal xs val * busVal ys val = busVal zs val` with `O(W)` edges and
`O(√(W log W))` max gate arity. -/
def fftMulGadget (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length) (F : FFTPrimeData xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) : CircuitState :=
  haveI : Fact F.p.Prime := ⟨F.hp⟩
  let pad := fftPadStage s xs ys zs hW hxy hxz hxs hys hzs
  fftMulPipeline F.p (FFTParams xs.length).K₀ (FFTParams xs.length).D
    (FFTParams xs.length).R₁ (FFTParams xs.length).R₂ (FFTParams xs.length).b F.w
    F.ρ F.ρ⁻¹ F.D_inv (FFTParams.two_mul_K₀_le_D xs.length) (FFTParams.R₁_mul_R₂ xs.length)
    (FFTParams.R₂_pos xs.length) pad.state (xs ++ pad.xPad) (ys ++ pad.yPad) (zs ++ pad.zPad)
    pad.hxFullLen pad.hyFullLen pad.hzFullLen pad.hxFullBnd pad.hyFullBnd pad.hzFullBnd

/-- Unified linear-edge integer multiplication gadget (`mulGadget`): uses `fftMulGadget` for
`W ≥ 16` (with `leastFFTPrimeData`) and `schoolbookMulGadget` for `W < 16`. -/
noncomputable def mulGadget (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) : CircuitState :=
  if hW : 16 ≤ xs.length then
    fftMulGadget s xs ys zs hW (leastFFTPrimeData hW) hxy hxz hxs hys hzs
  else
    schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs

end PrimeDirichletTM2.BTNMath
