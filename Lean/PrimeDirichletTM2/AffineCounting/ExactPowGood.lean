import PrimeDirichletTM2.BTNMath.ExactPowerGadget
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersModPowGood
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersBasicTM2
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith

/-!
# `StateExtGood` Lemmas, Signed Affine Shift, and Schoolbook Mul (`ExactPowGood`)

Lightweight foundation for Stage A2 (`FFTTableTM2`, `ExactPowBuilderTM2`, `CoupledBox*`,
`GoldbachBox*`):
1. `StateExtGood` lemmas for signed `affineShiftGadget`, `schoolbookMulGadget`,
   `mulGadget` (all `1 ≤ W`), `eqBusGadget_ext_both`, `exactPowerAux`, and `exactPowerGadget`.
2. Signed `rawAffineShift` / `ptmAffineShift` (`attribute [irreducible]`) matching
   `BTNMath.affineShiftGadget` for any `b : ℤ`.
3. `rawSchoolbookMul` / `ptmSchoolbookMul` (`attribute [irreducible]`) matching
   `BTNMath.schoolbookMulGadget` for `W < 16`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: `StateExtGood` Lemmas -/

lemma affineShiftGadget_signed_ext (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (b : ℤ) (hb : b.natAbs < 2 ^ xs.length) :
    StateExtGood s (affineShiftGadget s xs ys hlen hxs hys b) ∧
    (∀ u ∈ xs, ∃ g ∈ (affineShiftGadget s xs ys hlen hxs hys b).gates, u ∈ g.wires) ∧
    (∀ u ∈ ys, ∃ g ∈ (affineShiftGadget s xs ys hlen hxs hys b).gates, u ∈ g.wires) := by
  unfold affineShiftGadget; dsimp only
  rw [dite_eq_left hb]
  set s1 := (s.allocBus xs.length).2; set bBus := (s.allocBus xs.length).1
  have hb_len : bBus.length = xs.length := allocBus_length xs.length s
  have hb_lt : ∀ u ∈ bBus, u < s1.nWires := fun u hu => (allocBus_bounds xs.length s u hu).2
  have h12 := clampConstGadget_ext bBus hb_lt b.natAbs (by rw [hb_len]; exact hb)
  set s2 := clampConstGadget s1 bBus hb_lt b.natAbs
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  split_ifs with hsign
  · have h23 := addGadget_ext xs bBus ys hb_len.symm hlen
      (fun u hu => lt_of_lt_of_le (hxs u hu) h02.nw_le)
      (fun u hu => lt_of_lt_of_le (hb_lt u hu) h12.1.nw_le)
      (fun u hu => lt_of_lt_of_le (hys u hu) h02.nw_le)
    exact ⟨h02.trans h23.1, h23.2.1, h23.2.2⟩
  · have h23 := addGadget_ext ys bBus xs (hlen.symm.trans hb_len.symm) hlen.symm
      (fun u hu => lt_of_lt_of_le (hys u hu) h02.nw_le)
      (fun u hu => lt_of_lt_of_le (hb_lt u hu) h12.1.nw_le)
      (fun u hu => lt_of_lt_of_le (hxs u hu) h02.nw_le)
    exact ⟨h02.trans h23.1, h23.2.2, h23.2.1⟩

lemma schoolbookMulGadget_ext {s : CircuitState} (xs ys zs : List ℕ) (hW : 1 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateExtGood s (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs) ∧
    (∀ u ∈ xs, ∃ g ∈ (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) := by
  unfold schoolbookMulGadget; dsimp only
  set W := xs.length
  set xPad := (s.allocBus W).1; set s1 := (s.allocBus W).2
  set yPad := (s1.allocBus W).1; set s2 := (s1.allocBus W).2
  have hx_lt : ∀ w ∈ xPad, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
  have hy_lt : ∀ w ∈ yPad, w < s2.nWires := fun w hw => (allocBus_bounds W s1 w hw).2
  have h23 := clampConstGadget_ext xPad hx_lt 0 (Nat.two_pow_pos _)
  set s3 := clampConstGadget s2 xPad hx_lt 0
  have h34 := clampConstGadget_ext yPad (fun w hw => lt_of_lt_of_le (hy_lt w hw) h23.1.nw_le) 0 (Nat.two_pow_pos _)
  set s4 := clampConstGadget s3 yPad _ 0
  have h14 : StateExtGood s1 s4 := (h23.1.trans h34.1).of_allocBus_covered h34.2
  have h04 : StateExtGood s s4 := h14.of_allocBus_covered (fun u hu => by
    rcases h23.2 u hu with ⟨g, hg, hgu⟩; exact ⟨g, h34.1.gates_sub g hg, hgu⟩)
  refine ⟨h04.trans ⟨le_rfl, fun g hg => List.mem_append_left _ hg, fun g hg => ?_,
    fun u _ hu2 => by change u < s4.nWires at hu2; omega⟩, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl h1
    · rw [List.mem_singleton] at h2; subst h2
      exact Or.inr (by simp only [List.length_append, allocBus_length]; omega)
  · exact ⟨⟨.mulModEq (2 ^ (2 * W)) (2 * W), (xs ++ xPad) ++ (ys ++ yPad) ++ zs⟩,
      List.mem_append_right _ (List.mem_singleton_self _), by simp [hu]⟩

lemma mulGadget_ext {s : CircuitState} (xs ys zs : List ℕ) (hW : 1 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateExtGood s (mulGadget s xs ys zs hxy hxz hxs hys hzs) ∧
    (∀ u ∈ xs, ∃ g ∈ (mulGadget s xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) := by
  by_cases h16 : 16 ≤ xs.length
  · exact mulGadget_ge16_ext xs ys zs h16 hxy hxz hxs hys hzs
  · unfold mulGadget; rw [dite_eq_right h16]
    exact schoolbookMulGadget_ext xs ys zs hW hxy hxz hxs hys hzs

lemma eqBusGadget_ext_both {s : CircuitState} (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    StateExtGood s (eqBusGadget s xs ys hlen hxs hys) ∧
    (∀ u ∈ xs, ∃ g ∈ (eqBusGadget s xs ys hlen hxs hys).gates, u ∈ g.wires) ∧
    (∀ u ∈ ys, ∃ g ∈ (eqBusGadget s xs ys hlen hxs hys).gates, u ∈ g.wires) := by
  have h := eqBusGadget_ext xs ys hlen hxs hys
  refine ⟨h.1, fun u hu => ?_, h.2⟩
  rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
  exact ⟨⟨.eq2, [xs[j]'hj, ys[j]'(hlen ▸ hj)]⟩,
    List.mem_append_right _ (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩),
    by simp⟩

lemma exactPowerAux_ext (B e : ℕ) (hB : 1 ≤ B) (he : 1 ≤ e) (s : CircuitState)
    (yLow vs : List ℕ) (hyLen : yLow.length = B) (hvLen : vs.length = B * e)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires) :
    StateExtGood s (exactPowerAux B e hB he s yLow vs hyLen hvLen hyBnd hvBnd).val ∧
    (∀ u ∈ yLow, ∃ g ∈ (exactPowerAux B e hB he s yLow vs hyLen hvLen hyBnd hvBnd).val.gates, u ∈ g.wires) := by
  induction e using Nat.strong_induction_on generalizing s vs with
  | h e ih =>
    unfold exactPowerAux
    by_cases he1 : e = 1
    · rw [dite_eq_left he1]; dsimp only
      have h := eqBusGadget_ext_both yLow vs (by rw [hyLen, hvLen, he1, mul_one]) hyBnd hvBnd
      exact ⟨h.1, h.2.1⟩
    · rw [dite_eq_right he1]; dsimp only
      set k := e / 2
      have hk1 : 1 ≤ k := by omega
      have hke : k < e := by omega
      set prev := (s.allocBus (B * k)).1; set s1 := (s.allocBus (B * k)).2
      have hprevLen : prev.length = B * k := allocBus_length (B * k) s
      have hprevBnd : ∀ u ∈ prev, u < s1.nWires := fun u hu => (allocBus_bounds (B * k) s u hu).2
      have hrec := ih k hke hk1 s1 prev hprevLen
        (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      set rec1 := exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
        (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      set s2 := rec1.val
      have hBk_pos : 1 ≤ prev.length := by rw [hprevLen]; exact Nat.mul_pos hB hk1
      by_cases hpar : e % 2 = 0
      · rw [dite_eq_left hpar]; dsimp only
        have hv2 : 2 * prev.length = vs.length := by
          have he_eq : e = 2 * k := by omega
          rw [hprevLen, hvLen, he_eq]; ring
        have hm := mulGadget_ext (s := s2) prev prev vs hBk_pos rfl hv2
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) rec1.property)
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) rec1.property)
          (fun u hu => lt_of_lt_of_le (hvBnd u hu) (le_trans (Nat.le_add_right _ _) rec1.property))
        refine ⟨(hrec.1.trans hm.1).of_allocBus_covered hm.2, fun u hu => ?_⟩
        rcases hrec.2 u hu with ⟨g, hg, hgu⟩
        exact ⟨g, hm.1.gates_sub g hg, hgu⟩
      · rw [dite_eq_right hpar]; dsimp only
        set sq := (s2.allocBus (2 * (B * k))).1; set s3 := (s2.allocBus (2 * (B * k))).2
        have hsqLen : sq.length = 2 * (B * k) := allocBus_length _ s2
        have hsqBnd : ∀ u ∈ sq, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
        have hm1 := mulGadget_ext (s := s3) prev prev sq hBk_pos rfl (by rw [hprevLen, hsqLen])
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans rec1.property (Nat.le_add_right _ _)))
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans rec1.property (Nat.le_add_right _ _))) hsqBnd
        set s4 := mulGadget s3 prev prev sq rfl (by rw [hprevLen, hsqLen]) _ _ hsqBnd
        set padW := 2 * (B * k) - B
        set yPad := (s4.allocBus padW).1; set s5 := (s4.allocBus padW).2
        set vPad := (s5.allocBus padW).1; set s6 := (s5.allocBus padW).2
        have hypBnd : ∀ u ∈ yPad, u < s6.nWires := fun u hu =>
          lt_of_lt_of_le (allocBus_bounds padW s4 u hu).2 (Nat.le_add_right _ _)
        have hvpBnd : ∀ u ∈ vPad, u < s6.nWires := fun u hu => (allocBus_bounds padW s5 u hu).2
        have hclY := clampConstGadget_ext yPad hypBnd 0 (Nat.two_pow_pos _)
        set s7 := clampConstGadget s6 yPad hypBnd 0
        have hclV := clampConstGadget_ext vPad (fun u hu => lt_of_lt_of_le (hvpBnd u hu) hclY.1.nw_le) 0 (Nat.two_pow_pos _)
        set s8 := clampConstGadget s7 vPad _ 0
        have h58 : StateExtGood s5 s8 := (hclY.1.trans hclV.1).of_allocBus_covered hclV.2
        have h48 : StateExtGood s4 s8 := h58.of_allocBus_covered (fun u hu => by
          rcases hclY.2 u hu with ⟨g, hg, hgu⟩; exact ⟨g, hclV.1.gates_sub g hg, hgu⟩)
        have hB_le : B ≤ 2 * (B * k) := by nlinarith
        have hyExtLen : sq.length = (yLow ++ yPad).length := by
          simp only [List.length_append, hsqLen, hyLen, yPad, allocBus_length, padW]; omega
        have hvExtLen : 2 * sq.length = (vs ++ vPad).length := by
          have he_eq : e = 2 * k + 1 := by omega
          have hBe : B * e = 2 * (B * k) + B := by rw [he_eq]; ring
          simp only [List.length_append, hsqLen, hvLen, hBe, vPad, allocBus_length, padW]; omega
        have hm2 := mulGadget_ext (s := s8) sq (yLow ++ yPad) (vs ++ vPad)
          (by rw [hsqLen]; have := Nat.mul_pos hB hk1; omega) hyExtLen hvExtLen
          (fun u hu => lt_of_lt_of_le (hsqBnd u hu) (le_trans hm1.1.nw_le h48.nw_le))
          (fun u hu => by
            rcases List.mem_append.mp hu with h | h
            · exact lt_of_lt_of_le (hyBnd u h) (le_trans (Nat.le_add_right _ _) (le_trans rec1.property (le_trans (Nat.le_add_right _ _) (le_trans hm1.1.nw_le h48.nw_le))))
            · exact lt_of_lt_of_le (hypBnd u h) (le_trans hclY.1.nw_le hclV.1.nw_le))
          (fun u hu => by
            rcases List.mem_append.mp hu with h | h
            · exact lt_of_lt_of_le (hvBnd u h) (le_trans (Nat.le_add_right _ _) (le_trans rec1.property (le_trans (Nat.le_add_right _ _) (le_trans hm1.1.nw_le h48.nw_le))))
            · exact lt_of_lt_of_le (hvpBnd u h) (le_trans hclY.1.nw_le hclV.1.nw_le))
        have h39 : StateExtGood s3 _ := (hm1.1.trans h48).trans hm2.1
        have h29 : StateExtGood s2 _ := h39.of_allocBus_covered hm2.2
        have h19 : StateExtGood s1 _ := hrec.1.trans h29
        have h09 : StateExtGood s _ := h19.of_allocBus_covered (fun u hu => by
          rcases hm1.2 u hu with ⟨g, hg, hgu⟩; exact ⟨g, hm2.1.gates_sub g (h48.gates_sub g hg), hgu⟩)
        refine ⟨h09, fun u hu => ?_⟩
        rcases hrec.2 u hu with ⟨g, hg, hgu⟩
        exact ⟨g, h29.gates_sub g hg, hgu⟩

lemma exactPowerGadget_ext (j : ℕ) (hj1 : 1 ≤ j) (s : CircuitState) (ys zs : List ℕ)
    (hM : 2 ≤ ys.length) (hjM : j ≤ ys.length) (hlen : ys.length = zs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateExtGood s (exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs) ∧
    (∀ u ∈ ys, ∃ g ∈ (exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs).gates, u ∈ g.wires) ∧
    (∀ u ∈ zs, ∃ g ∈ (exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs).gates, u ∈ g.wires) := by
  unfold exactPowerGadget
  by_cases hj : j = 1
  · rw [dite_eq_left hj]; exact eqBusGadget_ext_both ys zs hlen hys hzs
  · rw [dite_eq_right hj]; dsimp only
    set M := ys.length; set B := M / j + 1
    have hB1 : 1 ≤ B := Nat.succ_pos _
    have hBM : B ≤ M := by have := Nat.div_lt_self (by omega : 0 < M) (by omega : 1 < j); dsimp only [B]; omega
    have hMBj : M < B * j := by
      have hdm := Nat.div_add_mod M j; have hmod := Nat.mod_lt M (by omega : 0 < j)
      have h1 : B * j = j * (M / j) + j := by dsimp [B]; ring
      omega
    set yLow := ys.take B; set yHigh := ys.drop B
    have hyLowLen : yLow.length = B := by rw [List.length_take, Nat.min_eq_left hBM]
    have hyHighBnd : ∀ u ∈ yHigh, u < s.nWires := fun u hu => hys u (List.mem_of_mem_drop hu)
    have h01 := clampConstGadget_ext yHigh hyHighBnd 0 (Nat.two_pow_pos _)
    set s1 := clampConstGadget s yHigh hyHighBnd 0
    set vFin := (s1.allocBus (B * j)).1; set s2 := (s1.allocBus (B * j)).2
    have hvFinLen : vFin.length = B * j := allocBus_length (B * j) s1
    have hvFinBnd : ∀ u ∈ vFin, u < s2.nWires := fun u hu => (allocBus_bounds (B * j) s1 u hu).2
    have h23 := exactPowerAux_ext B j hB1 hj1 s2 yLow vFin hyLowLen hvFinLen
      (fun u hu => lt_of_lt_of_le (hys u (List.mem_of_mem_take hu)) (le_trans h01.1.nw_le (Nat.le_add_right _ _))) hvFinBnd
    set recF := exactPowerAux B j hB1 hj1 s2 yLow vFin hyLowLen hvFinLen _ hvFinBnd
    set s3 := recF.val
    set vLo := vFin.take M; set vHi := vFin.drop M
    have hvLoLen : vLo.length = zs.length := by rw [List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj), hlen]
    have h34 := eqBusGadget_ext_both (s := s3) vLo zs hvLoLen
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_take hu)) recF.property)
      (fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans h01.1.nw_le (le_trans (Nat.le_add_right _ _) recF.property)))
    set s4 := eqBusGadget s3 vLo zs hvLoLen _ _
    have h45 := clampConstGadget_ext (s := s4) vHi
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_drop hu)) (le_trans recF.property h34.1.nw_le)) 0 (Nat.two_pow_pos _)
    have h25 : StateExtGood s2 _ := (h23.1.trans h34.1).trans h45.1
    have h15 : StateExtGood s1 _ := h25.of_allocBus_covered (fun u hu => by
      have hu' : u ∈ vLo ++ vHi := by rwa [List.take_append_drop]
      rcases List.mem_append.mp hu' with h | h
      · rcases h34.2.1 u h with ⟨g, hg, hgu⟩; exact ⟨g, h45.1.gates_sub g hg, hgu⟩
      · exact h45.2 u h)
    refine ⟨h01.1.trans h15, fun u hu => ?_, fun u hu => ?_⟩
    · have hu' : u ∈ yLow ++ yHigh := by rwa [List.take_append_drop]
      rcases List.mem_append.mp hu' with h | h
      · rcases h23.2 u h with ⟨g, hg, hgu⟩; exact ⟨g, h45.1.gates_sub g (h34.1.gates_sub g hg), hgu⟩
      · rcases h01.2 u h with ⟨g, hg, hgu⟩; exact ⟨g, h15.gates_sub g hg, hgu⟩
    · rcases h34.2.2 u hu with ⟨g, hg, hgu⟩; exact ⟨g, h45.1.gates_sub g hg, hgu⟩

lemma exactPowerGadget_nWires_le (j : ℕ) (hj1 : 1 ≤ j) (s : CircuitState) (ys zs : List ℕ)
    (hM : 2 ≤ ys.length) (hjM : j ≤ ys.length) (hlen : ys.length = zs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    s.nWires ≤ (exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs).nWires :=
  (exactPowerGadget_ext j hj1 s ys zs hM hjM hlen hys hzs).1.nw_le

/-! ## Section 2: Signed `rawAffineShift` & `ptmAffineShift` -/

def rawAffineShift (s : RawState) (xs ys : List ℕ) (b : ℤ) : RawState :=
  let W := xs.length
  if ltTwoPowBool b.natAbs W then
    let bBus := (List.range W).map (fun i => s.1 + i)
    let s1 : RawState := (s.1 + W, s.2)
    let s2 := rawClampConst s1 bBus b.natAbs
    if decide (b < 0) then rawAdd s2 ys bBus xs else rawAdd s2 xs bBus ys
  else (s.1 + 1, s.2 ++ [((1, []), [s.1])])

lemma rawAffineShift_eq (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (b : ℤ) :
    rawAffineShift (stateToRaw s) xs ys b =
      stateToRaw (affineShiftGadget s xs ys hlen hxs hys b) := by
  unfold rawAffineShift affineShiftGadget; dsimp only
  rw [ltTwoPowBool_eq_decide b.natAbs xs.length]
  by_cases hb : b.natAbs < 2 ^ xs.length
  · rw [ite_eq_left (decide_eq_true hb), dite_eq_left hb]
    set bBus := (s.allocBus xs.length).1; set s1 := (s.allocBus xs.length).2
    have hb_lt : ∀ w ∈ bBus, w < s1.nWires := fun w hw => (allocBus_bounds xs.length s w hw).2
    have hr1 : ((s.nWires + xs.length, s.gates.map gateSpecToRaw) : RawState) = stateToRaw s1 := rfl
    have hb_eq : (List.range xs.length).map (fun i => s.nWires + i) = bBus := rfl
    change (if decide (b < 0) = true then
      rawAdd (rawClampConst (s.nWires + xs.length, s.gates.map gateSpecToRaw)
        ((List.range xs.length).map (fun i => s.nWires + i)) b.natAbs) ys
        ((List.range xs.length).map (fun i => s.nWires + i)) xs
      else rawAdd (rawClampConst (s.nWires + xs.length, s.gates.map gateSpecToRaw)
        ((List.range xs.length).map (fun i => s.nWires + i)) b.natAbs) xs
        ((List.range xs.length).map (fun i => s.nWires + i)) ys) = _
    rw [hb_eq, hr1, rawClampConst_eq s1 bBus hb_lt b.natAbs]
    by_cases hneg : b < 0
    · rw [ite_eq_left (decide_eq_true hneg), ite_eq_right (by omega : ¬ (0 ≤ b))]
      exact rawAdd_eq _ ys bBus xs (hlen.symm.trans (allocBus_length xs.length s).symm) hlen.symm _ _ _
    · rw [ite_eq_right (by simp [hneg]), ite_eq_left (by omega : 0 ≤ b)]
      exact rawAdd_eq _ xs bBus ys (allocBus_length xs.length s).symm hlen _ _ _
  · rw [ite_eq_right (by simp [hb]), dite_eq_right hb]
    simp [stateToRaw, CircuitState.addGate, CircuitState.allocWire,
      gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]

private noncomputable def ptmIntIsNeg' : PTM2 intBitEnc boolBitEnc (fun z : ℤ => decide (z < 0)) where
  spec := ArithSubroutines.tmIntIsNeg
  poly := ⟨20, 1, fun z => by
    have hc := ArithSubroutines.tmIntIsNeg_cost z
    have hL : (intBitEnc z).length = (natEnc z.natAbs).length + 1 := by
      simp [intBitEnc]
    simp only [pow_one, hL]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntIsNeg'

private noncomputable def ptmIntNatAbs' : PTM2 intBitEnc natEnc Int.natAbs where
  spec := ArithSubroutines.tmIntNatAbs
  poly := ⟨20, 1, fun z => by
    have hc := ArithSubroutines.tmIntNatAbs_cost z
    have hL : (intBitEnc z).length = (natEnc z.natAbs).length + 1 := by
      simp [intBitEnc]
    simp only [pow_one, hL]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntNatAbs'

noncomputable def ptmAffineShift :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) intBitEnc))
      rawStateEnc (fun p => rawAffineShift p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let xyE := pairBitEnc natListBitEnc natListBitEnc
  let intE := intBitEnc
  let inE := pairBitEnc rawStateEnc (pairBitEnc xyE intE)
  let mS := PTM2.fst rawStateEnc (pairBitEnc xyE intE)
  let mR := PTM2.snd rawStateEnc (pairBitEnc xyE intE)
  let mXY := mR.comp (PTM2.fst xyE intE)
  let mB := mR.comp (PTM2.snd xyE intE)
  let mXs := mXY.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mYs := mXY.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let mBAbs := mB.comp ptmIntNatAbs'
  let mBNeg := mB.comp ptmIntIsNeg'
  let mBBus := (mNW.pair mXs).comp ptmRangeFromLike
  let mS1 := ((mNW.pair mW).comp PTM2.natAdd).pair mGs
  let mS2 := (mS1.pair (mBBus.pair mBAbs)).comp ptmClampConst
  let mNeg := (mS2.pair (mYs.pair (mBBus.pair mXs))).comp ptmAdd
  let mPos := (mS2.pair (mXs.pair (mBBus.pair mYs))).comp ptmAdd
  let mYes := mBNeg.cond mNeg mPos
  let mZeroGate : PTM2 inE rawGateEnc (fun p => ((1, []), [p.1.1])) :=
    (PTM2.const inE (pairBitEnc natEnc natListBitEnc) (1, [])).pair (mNW.comp (ptmSingleton natEnc))
  let mNo := (mNW.comp (PTM2.addConst 1)).pair
    ((mGs.pair (mZeroGate.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
  exact (((mBAbs.pair mW).comp ptmLtTwoPow).cond mYes mNo).weaken (fun _ => rfl)
attribute [irreducible] ptmAffineShift

/-! ## Section 3: `twoPowSmall`, `rawSchoolbookMul`, and `ptmSchoolbookMul` -/

/-- Exact `2 ^ k` for `k ≤ 32` (and `0` otherwise), used by `rawSchoolbookMul` (`2 * W ≤ 30`). -/
def twoPowSmall (k : ℕ) : ℕ :=
  if k ≤ 32 then 2 ^ k else 0

private noncomputable def ptmTwoPowSmall : PTM2 natEnc natEnc twoPowSmall := by
  let mK := PTM2.fst natEnc natEnc
  let mA := PTM2.snd natEnc natEnc
  let mStep := (mK.comp PTM2.isZero).cond
    (mA.comp (PTM2.inr nat2Enc natEnc))
    (((mK.comp (PTM2.subConst 1)).pair (mA.comp PTM2.natShiftL1)).comp (PTM2.inl nat2Enc natEnc))
  let mLim := PTM2.loop (fun p : ℕ × ℕ => if p.1 ≤ 32 then p.2 * 2 ^ p.1 else 0)
    ((mK.pair (PTM2.const nat2Enc natEnc 32)).comp PTM2.natLe |>.cond mStep
      ((PTM2.const nat2Enc natEnc 0).comp (PTM2.inr nat2Enc natEnc)))
    (fun p0 q =>
      (if q.1 ≤ 32 then q.2 * 2 ^ q.1 else 0) = (if p0.1 ≤ 32 then p0.2 * 2 ^ p0.1 else 0) ∧
      q.1 ≤ p0.1 ∧
      ((q.1 ≤ 32 ∧ (natEnc q.2).length + q.1 ≤ (natEnc p0.2).length + 32) ∨ q = p0))
    (fun _ q => if q.1 ≤ 32 then q.1 else 0)
    (fun _ => ⟨rfl, le_rfl, Or.inr rfl⟩)
    (fun p0 q ⟨hinv, hkle, hcap⟩ => by
      by_cases h32 : q.1 ≤ 32
      · simp only [h32, decide_true, ↓reduceIte]
        by_cases h0 : q.1 = 0
        · simp only [h0, decide_true, ↓reduceIte]; rw [h0] at hinv; simpa using hinv
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h32' : q.1 - 1 ≤ 32 := by omega
          have hmul : 2 * q.2 * 2 ^ (q.1 - 1) = q.2 * 2 ^ q.1 := by
            calc 2 * q.2 * 2 ^ (q.1 - 1) = q.2 * (2 ^ (q.1 - 1) * 2) := by ring
              _ = q.2 * 2 ^ (q.1 - 1 + 1) := by rw [← pow_succ]
              _ = q.2 * 2 ^ q.1 := by rw [Nat.sub_add_cancel (by omega)]
          have h2a : (natEnc (2 * q.2)).length ≤ (natEnc q.2).length + 1 := by
            have := natEnc_length_add_le q.2 q.2; rw [show 2 * q.2 = q.2 + q.2 by ring]; omega
          refine ⟨⟨by rw [ite_eq_left h32', hmul]; rwa [ite_eq_left h32] at hinv, by omega,
            Or.inl ⟨h32', by rcases hcap with ⟨_, ha⟩ | rfl <;> omega⟩⟩, by rw [ite_eq_left h32']; omega⟩
      · simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte]
        rwa [ite_eq_right h32] at hinv)
    ⟨33, 1, fun _ => by simp only [pow_one]; split_ifs <;> omega⟩
    ⟨40, 1, fun p0 q ⟨_, hkle, hcap⟩ => by
      have hkl : (natEnc q.1).length ≤ (natEnc p0.1).length := natEnc_length_mono hkle
      have hal : (natEnc q.2).length ≤ (natEnc p0.2).length + 32 := by rcases hcap with ⟨_, ha⟩ | rfl <;> omega
      simp only [pairBitEnc_length, pow_one]; omega⟩
  exact (((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 1)).comp mLim).weaken (fun k => by
    simp only [twoPowSmall, one_mul, id_eq])
attribute [irreducible] ptmTwoPowSmall

/-- Raw mirror of `schoolbookMulGadget` (exact for `xs.length < 16`). -/
def rawSchoolbookMul (s : RawState) (xs ys zs : List ℕ) : RawState :=
  let W := xs.length
  let xPad := (List.range W).map (fun i => s.1 + i)
  let yPad := (List.range W).map (fun i => s.1 + W + i)
  let s2 : RawState := (s.1 + W + W, s.2)
  let s3 := rawClampConst s2 xPad 0
  let s4 := rawClampConst s3 yPad 0
  let wires := (xs ++ xPad) ++ (ys ++ yPad) ++ zs
  (s4.1, s4.2 ++ [((7, [twoPowSmall (2 * W), 2 * W]), wires)])

lemma rawSchoolbookMul_eq (s : CircuitState) (xs ys zs : List ℕ) (hW : xs.length < 16)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    rawSchoolbookMul (stateToRaw s) xs ys zs =
      stateToRaw (schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs) := by
  unfold rawSchoolbookMul schoolbookMulGadget; dsimp only
  set W := xs.length
  set xPad := (s.allocBus W).1; set s1 := (s.allocBus W).2
  set yPad := (s1.allocBus W).1; set s2 := (s1.allocBus W).2
  have hx_eq : (List.range W).map (fun i => (stateToRaw s).1 + i) = xPad := rfl
  have hy_eq : (List.range W).map (fun i => (stateToRaw s).1 + W + i) = yPad := rfl
  have hs2_eq : (((stateToRaw s).1 + W + W, (stateToRaw s).2) : RawState) = stateToRaw s2 := rfl
  have hx_lt : ∀ w ∈ xPad, w < s2.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
  have hy_lt : ∀ w ∈ yPad, w < s2.nWires := fun w hw => (allocBus_bounds W s1 w hw).2
  rw [hx_eq, hy_eq, hs2_eq, rawClampConst_eq s2 xPad hx_lt 0]
  set s3 := clampConstGadget s2 xPad hx_lt 0
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 xPad hx_lt 0).1.1
  rw [rawClampConst_eq s3 yPad (fun w hw => lt_of_lt_of_le (hy_lt w hw) hs23) 0]
  have htp : twoPowSmall (2 * W) = 2 ^ (2 * W) := by unfold twoPowSmall; rw [ite_eq_left (by omega)]
  rw [htp]
  simp [stateToRaw, CircuitState.addGate, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
    W, xPad, yPad, s1, s2, s3]

noncomputable def ptmSchoolbookMul :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)))
      rawStateEnc (fun p => rawSchoolbookMul p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let inE := pairBitEnc rawStateEnc b3E
  let mS := PTM2.fst rawStateEnc b3E; let mB := PTM2.snd rawStateEnc b3E
  let mXs := mB.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mYZ := mB.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mYs := mYZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZs := mYZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc); let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mW := mXs.comp (PTM2.listLength natEnc 0)
  let m2W := mW.comp PTM2.natShiftL1
  let mXPad := (mNW.pair mXs).comp ptmRangeFromLike
  let mNW1 := (mNW.pair mW).comp PTM2.natAdd
  let mYPad := (mNW1.pair mXs).comp ptmRangeFromLike
  let mS2 := ((mNW1.pair mW).comp PTM2.natAdd).pair mGs
  let mZero := PTM2.const inE natEnc 0
  let mS3 := (mS2.pair (mXPad.pair mZero)).comp ptmClampConst
  let mS4 := (mS3.pair (mYPad.pair mZero)).comp ptmClampConst
  let mWires := ((((mXs.pair mXPad).comp (PTM2.listAppend natEnc 0)).pair
    ((mYs.pair mYPad).comp (PTM2.listAppend natEnc 0))).comp (PTM2.listAppend natEnc 0) |>.pair mZs).comp
    (PTM2.listAppend natEnc 0)
  let mKind := (PTM2.const inE natEnc 7).pair (((m2W.comp ptmTwoPowSmall).pair m2W).comp (ptmList2 natEnc))
  let mGate := (mKind.pair mWires).comp (ptmSingleton rawGateEnc)
  exact ((mS4.comp (PTM2.fst natEnc rawGateListEnc)).pair
    (((mS4.comp (PTM2.snd natEnc rawGateListEnc)).pair mGate).comp (PTM2.listAppend rawGateEnc dummyRawGate))).weaken
    (fun _ => rfl)
attribute [irreducible] ptmSchoolbookMul

end PrimeDirichletTM2.TM2.AffineCounting
