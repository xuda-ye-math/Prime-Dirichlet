import PrimeDirichletTM2.MultSummatory.SharedBezoutStage
import PrimeDirichletTM2.QuadratureMath.Remark1AndCorollaries

/-!
# Divisor Sum & Totient Sum BTN Circuits (`DivisorTotientCircuits`)

Concrete unweighted indicator BTN circuit specifications for Remark 1 (`rem:mult-summatory`):

1. **Divisor sum circuit (`divisorCircuitDesc`)**: unweighted indicator BTN over `(d, m)` enforcing
   `1 ≤ d ≤ N`, `1 ≤ m ≤ N`, `d * m ≤ N` at linear precision `P = 2 * M' + 1`, with exact
   contraction `(divisorCircuitDesc a).evalWireSum.val = divisorSum a.N`.
2. **Totient sum circuit (`totientCircuitDesc`)**: unweighted indicator BTN over `(d, h, u, v)`
   enforcing `2 ≤ d ≤ N`, `1 ≤ h < d`, and unique bounded Bézout witness `(u, v)` at linear
   precision `P = 2 * M' + 1`, with exact contraction
   `1 + (totientCircuitDesc a).evalWireSum.val = totientSum a.N`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Divisor Sum Unweighted BTN Circuit (`divisorCircuitDesc`) -/

/-- Validated `(N, M')` instance shared by Divisor Sum and Totient Sum circuits. -/
structure SummatoryInstance (M₀ : ℕ) where
  N : ℕ
  M' : ℕ
  hN2 : 2 ≤ N
  hN_lt : N < 2 ^ M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `SummatoryInstance M₀`. -/
def eSummatoryInst {M₀ : ℕ} (a : SummatoryInstance M₀) : List Bool :=
  pairBitEnc nat2Enc boolListBitEnc ((a.N, a.M'), List.replicate a.M' false)

lemma eSummatoryInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    a.M' ≤ (eSummatoryInst a).length ∧ (eSummatoryInst a).length ≤ 20 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNL : (natEnc a.N).length ≤ a.M' := by
    have h0 : a.N ≠ 0 := by have := a.hN2; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr a.hN_lt
    have h1 := natEnc_length_le_log2_add_one a.N; omega
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eSummatoryInst
  simp only [pairBitEnc_length, nat2Enc, hrep]
  omega

/-- Concrete `CircuitState` for `divisorSum a.N`: enforces `1 ≤ d ≤ N`, `1 ≤ m ≤ N`, `d * m ≤ N`. -/
noncomputable def divisorCircuitState {M₀ : ℕ} (a : SummatoryInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 2 M'
  let dBus := busAt M' 0
  let mBus := busAt M' 1
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := busAt_bounds (by decide)
  let s1 := rangeGadget s0 dBus hd0 1 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 dBus hd0 1 a.N).1.1
  let s2 := rangeGadget s1 mBus (fun w hw => lt_of_lt_of_le (hm0 w hw) hs01) 1 a.N
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 mBus _ 1 a.N).1.1
  let pBus := (s2.allocBus (2 * M')).1
  let s3 := (s2.allocBus (2 * M')).2
  have hs03 : s0.nWires ≤ s3.nWires := le_trans (le_trans hs01 hs12) (Nat.le_add_right _ _)
  have hp3 : ∀ w ∈ pBus, w < s3.nWires := fun w hw => (allocBus_bounds (2 * M') s2 w hw).2
  let s4 := mulGadget s3 dBus mBus pBus (by simp [dBus, mBus, busAt_length])
    (by simp [dBus, pBus, busAt_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs03)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs03) hp3
  have hs34 : s3.nWires ≤ s4.nWires := mulGadget_nWires_le s3 dBus mBus pBus _ _ _ _ _
  rangeGadget s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) hs34) 1 a.N

/-- Concrete `CircuitDesc` for `divisorSum a.N` with linear precision `P = 2 * M' + 1`. -/
noncomputable def divisorCircuitDesc {M₀ : ℕ} (a : SummatoryInstance M₀) : CircuitDesc :=
  (divisorCircuitState a).toCircuitDesc (2 * a.M' + 1)

lemma divisorCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    StateGood (divisorCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN1 : 1 ≤ a.N := by have := a.hN2; omega
  have h1lt : 1 < 2 ^ a.M' := Nat.one_lt_two_pow (by omega)
  have h1lt2 : 1 < 2 ^ (2 * a.M') := Nat.one_lt_two_pow (by omega)
  have hNlt2 : a.N < 2 ^ (2 * a.M') :=
    lt_of_lt_of_le a.hN_lt (Nat.pow_le_pow_right (by decide) (by omega))
  unfold divisorCircuitState; dsimp only
  set M' := a.M'; set s0 := initBusState 2 M'
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
  have h01 := rangeGadget_ext_covers_xs s0 (busAt M' 0) hd0 1 a.N hN1
    (by rw [busAt_length]; exact h1lt) (by rw [busAt_length]; exact a.hN_lt)
  set s1 := rangeGadget s0 (busAt M' 0) hd0 1 a.N
  have hm1 : ∀ w ∈ busAt M' 1, w < s1.nWires := fun w hw => lt_of_lt_of_le (hm0 w hw) h01.1.nw_le
  have h12 := rangeGadget_ext_covers_xs s1 (busAt M' 1) hm1 1 a.N hN1
    (by rw [busAt_length]; exact h1lt) (by rw [busAt_length]; exact a.hN_lt)
  set s2 := rangeGadget s1 (busAt M' 1) hm1 1 a.N
  set pBus := (s2.allocBus (2 * M')).1; set s3 := (s2.allocBus (2 * M')).2
  have hs03 : s0.nWires ≤ s3.nWires := le_trans (le_trans h01.1.nw_le h12.1.nw_le) (Nat.le_add_right _ _)
  have hp3 : ∀ w ∈ pBus, w < s3.nWires := fun w hw => (allocBus_bounds (2 * M') s2 w hw).2
  have h34 := mulGadget_ge16_ext (s := s3) (busAt M' 0) (busAt M' 1) pBus (by rw [busAt_length]; exact hM16)
    (by simp [busAt_length]) (by simp [pBus, busAt_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs03) (fun w hw => lt_of_lt_of_le (hm0 w hw) hs03) hp3
  set s4 := mulGadget s3 (busAt M' 0) (busAt M' 1) pBus _ _ _ _ _
  have h45 := rangeGadget_ext_covers_xs s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) h34.1.nw_le) 1 a.N hN1
    (by rw [allocBus_length]; exact h1lt2) (by rw [allocBus_length]; exact hNlt2)
  set s5 := rangeGadget s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) h34.1.nw_le) 1 a.N
  have h25 : StateExtGood s2 s5 := (h34.1.trans h45.1).of_allocBus_covered h45.2
  have hAll : StateExtGood s0 s5 := (h01.1.trans h12.1).trans h25
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [s0, initBusState])
    · exact h⟩
  by_cases hw0 : w < 2 * M'
  · by_cases c0 : w < M'
    · obtain ⟨g, hg, hgw⟩ := h01.2 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega))
      exact ⟨g, h25.gates_sub _ (h12.1.gates_sub _ hg), hgw⟩
    · obtain ⟨g, hg, hgw⟩ := h12.2 w (mem_busAt_of_bounds (b := 1) (by omega) (by omega))
      exact ⟨g, h25.gates_sub _ hg, hgw⟩
  · exact hAll.cov_new w (by change 2 * M' ≤ w; omega) hw

theorem divisorCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    (divisorCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (divisorCircuitState_stateGood hM₀ a) (2 * a.M' + 1)

theorem divisorCircuitDesc_nonempty {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    0 < (divisorCircuitDesc a).nWires ∨ 0 < (divisorCircuitDesc a).gates.length := by
  left
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hge : 2 * a.M' ≤ (divisorCircuitState a).nWires := by
    unfold divisorCircuitState; dsimp only
    set M' := a.M'; set s0 := initBusState 2 M'
    have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
    have hm0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
    have h1 := (rangeGadget_spec s0 (busAt M' 0) hd0 1 a.N).1.1
    set s1 := rangeGadget s0 (busAt M' 0) hd0 1 a.N
    have h2 := (rangeGadget_spec s1 (busAt M' 1) (fun w hw => lt_of_lt_of_le (hm0 w hw) h1) 1 a.N).1.1
    set s2 := rangeGadget s1 (busAt M' 1) _ 1 a.N
    set pBus := (s2.allocBus (2 * M')).1; set s3 := (s2.allocBus (2 * M')).2
    have h3 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
    have hs03 : s0.nWires ≤ s3.nWires := le_trans (le_trans h1 h2) h3
    have h4 := mulGadget_nWires_le s3 (busAt M' 0) (busAt M' 1) pBus (by simp [busAt_length])
      (by simp [pBus, busAt_length, allocBus_length])
      (fun w hw => lt_of_lt_of_le (hd0 w hw) hs03)
      (fun w hw => lt_of_lt_of_le (hm0 w hw) hs03)
      (fun w hw => (allocBus_bounds (2 * M') s2 w hw).2)
    exact le_trans hs03 (le_trans h4 (rangeGadget_spec ..).1.1)
  change 0 < (divisorCircuitState a).nWires; omega

theorem divisorCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SummatoryInstance M₀) :
    ExtendsUniquely (initBusState 2 a.M') (divisorCircuitState a) (fun val =>
      let d := busVal (busAt a.M' 0) val; let m := busVal (busAt a.M' 1) val
      1 ≤ d ∧ d ≤ a.N ∧ 1 ≤ m ∧ m ≤ a.N ∧ d * m ≤ a.N) := by
  obtain ⟨_, _, _, _, hmul⟩ := mulGadget_spec hL
  unfold divisorCircuitState; dsimp only
  set M' := a.M'; set s0 := initBusState 2 M'
  set dBus := busAt M' 0; set mBus := busAt M' 1
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := busAt_bounds (by decide)
  have h1 := (rangeGadget_spec s0 dBus hd0 1 a.N).1
  set s1 := rangeGadget s0 dBus hd0 1 a.N
  have hm1 : ∀ w ∈ mBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hm0 w hw) h1.1
  have h2 := (rangeGadget_spec s1 mBus hm1 1 a.N).1
  set s2 := rangeGadget s1 mBus hm1 1 a.N
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hm0 w hw))])
  set pBus := (s2.allocBus (2 * M')).1; set s3 := (s2.allocBus (2 * M')).2
  have hs02 : s0.nWires ≤ s2.nWires := h02.1
  have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hs03 : s0.nWires ≤ s3.nWires := le_trans hs02 hs23
  have hp3 : ∀ w ∈ pBus, w < s3.nWires := fun w hw => (allocBus_bounds (2 * M') s2 w hw).2
  have h4 := (hmul s3 dBus mBus pBus (by simp [dBus, mBus, busAt_length])
    (by simp [dBus, pBus, busAt_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs03)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs03) hp3).1
  set s4 := mulGadget s3 dBus mBus pBus _ _ _ _ _
  have h5 := (rangeGadget_spec s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) h4.1) 1 a.N).1
  set s5 := rangeGadget s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) h4.1) 1 a.N
  have h35 := h4.trans h5 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hp3 w hw))])
  have h25 : ExtendsUniquely s2 s5 (fun val =>
      1 ≤ busVal dBus val * busVal mBus val ∧ busVal dBus val * busVal mBus val ≤ a.N) := by
    rcases h35 with ⟨hw35, g3, hg3, hind3, hex3, huniq3⟩
    refine ⟨le_trans hs23 hw35, g3, hg3, hind3, fun val => ?_, fun v₁ v₂ heq hs1 hs2 i hi => ?_⟩
    · constructor
      · rintro ⟨hp1, hpN⟩
        set prod := busVal dBus val * busVal mBus val
        have hplt : prod < 2 ^ (2 * M') := by
          have ha : busVal dBus val < 2 ^ M' := by simpa [dBus, busAt_length] using busVal_lt dBus val
          have hb : busVal mBus val < 2 ^ M' := by simpa [mBus, busAt_length] using busVal_lt mBus val
          calc prod < 2 ^ M' * 2 ^ M' := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ (2 * M') := by rw [← pow_add, two_mul]
        let v3 : ℕ → Bool := fun i => if i < s2.nWires then val i else prod.testBit (i - s2.nWires)
        have hv3_old : ∀ i < s2.nWires, v3 i = val i := fun i hi => by simp [v3, hi]
        have hv3_p : busVal pBus v3 = prod := by
          have hmap : pBus.map v3 = (List.range (2 * M')).map (fun j => prod.testBit j) := by
            apply List.ext_getElem
            · simp [pBus, allocBus_length]
            · intro j hj1 _
              have hjW : j < 2 * M' := by simpa [pBus, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem (2 * M') s2 j hjW]; simp [v3]
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') prod hplt
        have hcond : busVal dBus v3 * busVal mBus v3 = busVal pBus v3 ∧
            (1 ≤ busVal pBus v3 ∧ busVal pBus v3 ≤ a.N) := by
          rw [hv3_p, busVal_congr (fun w hw => hv3_old w (lt_of_lt_of_le (hd0 w hw) hs02)),
              busVal_congr (fun w hw => hv3_old w (lt_of_lt_of_le (hm0 w hw) hs02))]
          exact ⟨rfl, hp1, hpN⟩
        obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hex3 v3).mp hcond
        exact ⟨v5, fun i hi => (hv5_eq i (lt_of_lt_of_le hi hs23)).trans (hv3_old i hi), hv5_sat⟩
      · rintro ⟨v5, hv5_eq, hv5_sat⟩
        have hcond := (hex3 v5).mpr ⟨v5, fun _ _ => rfl, hv5_sat⟩
        dsimp only at hcond
        rw [busVal_congr (fun w hw => hv5_eq w (lt_of_lt_of_le (hd0 w hw) hs02)),
            busVal_congr (fun w hw => hv5_eq w (lt_of_lt_of_le (hm0 w hw) hs02))] at hcond
        rw [hcond.1]; exact hcond.2
    · have hc1 := (hex3 v₁).mpr ⟨v₁, fun _ _ => rfl, hs1⟩
      have hc2 := (hex3 v₂).mpr ⟨v₂, fun _ _ => rfl, hs2⟩
      have hp_eq : busVal pBus v₁ = busVal pBus v₂ := by
        rw [← hc1.1, ← hc2.1,
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd0 w hw) hs02)),
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hm0 w hw) hs02))]
      have heq3 : ∀ j < s3.nWires, v₁ j = v₂ j := fun j hj => by
        by_cases hj2 : j < s2.nWires
        · exact heq j hj2
        · have hjW : j - s2.nWires < 2 * M' := by change j < s2.nWires + 2 * M' at hj; omega
          have hje : j = pBus[j - s2.nWires]'(by simp [pBus, allocBus_length]; omega) := by
            rw [allocBus_getElem (2 * M') s2 (j - s2.nWires) hjW]; omega
          rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hp_eq
          simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective pBus.length hp_eq)
            ⟨j - s2.nWires, by simp [pBus, allocBus_length]; omega⟩
      exact huniq3 v₁ v₂ heq3 hs1 hs2 i hi
  have h05 := h02.trans h25 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hd0 w hw)), busVal_congr (fun w hw => heq w (hm0 w hw))])
  rcases h05 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]
  dsimp only
  constructor
  · rintro ⟨hd1, hdN, hm1, hmN, hdm⟩
    exact ⟨⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, ⟨Nat.mul_pos hd1 hm1, hdm⟩⟩
  · rintro ⟨⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, ⟨_, hdm⟩⟩
    exact ⟨hd1, hdN, hm1, hmN, hdm⟩

/-- Exact unweighted contraction for `divisorCircuitDesc`: equals `divisorSum a.N` with zero wrap-around. -/
theorem divisorCircuitDesc_evalWireSum (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    (divisorCircuitDesc a).evalWireSum.val = divisorSum a.N := by
  have hCov := divisorCircuitDesc_allWiresUsed hM₀ a
  have hContr := (divisorCircuitDesc a).contraction_eq_wire_sum hCov
  have hCardZ := extendsUniquely_contraction_eq_card (P_mod := 2 * a.M' + 1)
    (divisorCircuitState_extends hL a) hCov
  rw [← hContr]
  change ((divisorCircuitState a).toCircuitDesc (2 * a.M' + 1)).toConcreteBTN.contraction.val = _
  rw [hCardZ, divisorSum_eq_card_pairs a.N]
  have hcard_lt :
      (((Finset.Icc 1 a.N) ×ˢ (Finset.Icc 1 a.N)).filter (fun p => p.1 * p.2 ≤ a.N)).card <
        2 ^ (2 * a.M' + 1) := by
    have h1 := Finset.card_filter_le ((Finset.Icc 1 a.N) ×ˢ (Finset.Icc 1 a.N)) (fun p => p.1 * p.2 ≤ a.N)
    have h2 : ((Finset.Icc 1 a.N) ×ˢ (Finset.Icc 1 a.N)).card = a.N * a.N := by simp
    have h3 : a.N * a.N < 2 ^ a.M' * 2 ^ a.M' := Nat.mul_lt_mul'' a.hN_lt a.hN_lt
    have h4 : 2 ^ a.M' * 2 ^ a.M' = 2 ^ (2 * a.M') := by rw [← pow_add, two_mul]
    have h5 : 2 ^ (2 * a.M') < 2 ^ (2 * a.M' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hbij : ∀ (inst : DecidablePred (fun w : Fin (2 * a.M') → Bool =>
      let val := fun i => if h : i < 2 * a.M' then w ⟨i, h⟩ else false
      1 ≤ busVal (busAt a.M' 0) val ∧ busVal (busAt a.M' 0) val ≤ a.N ∧
      1 ≤ busVal (busAt a.M' 1) val ∧ busVal (busAt a.M' 1) val ≤ a.N ∧
      busVal (busAt a.M' 0) val * busVal (busAt a.M' 1) val ≤ a.N)),
      (@Finset.filter _ _ inst Finset.univ).card =
        (((Finset.Icc 1 a.N) ×ˢ (Finset.Icc 1 a.N)).filter (fun p => p.1 * p.2 ≤ a.N)).card := by
    intro inst
    let e2 : (Fin (2 * a.M') → Bool) → (ℕ → Bool) := fun w i => if h : i < 2 * a.M' then w ⟨i, h⟩ else false
    apply Finset.card_bij (fun w _ => (busVal (busAt a.M' 0) (e2 w), busVal (busAt a.M' 1) (e2 w)))
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Icc] at hw ⊢
      exact ⟨⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2.1⟩⟩, hw.2.2.2.2⟩
    · intro w₁ _ w₂ _ hEq
      funext ⟨i, hi⟩
      by_cases hi0 : i < a.M'
      · have hd : busVal (busAt a.M' 0) (e2 w₁) = busVal (busAt a.M' 0) (e2 w₂) := congrArg Prod.fst hEq
        rw [busVal_busAt_of_fn (k := 2) le_rfl (by decide) w₁,
            busVal_busAt_of_fn (k := 2) le_rfl (by decide) w₂] at hd
        simpa using congrFun (bitsToNat_injective a.M' hd) ⟨i, hi0⟩
      · have hm : busVal (busAt a.M' 1) (e2 w₁) = busVal (busAt a.M' 1) (e2 w₂) := congrArg Prod.snd hEq
        rw [busVal_busAt_of_fn (k := 2) le_rfl (by decide) w₁,
            busVal_busAt_of_fn (k := 2) le_rfl (by decide) w₂] at hm
        have hbit := congrFun (bitsToNat_injective a.M' hm) ⟨i - a.M', by omega⟩
        dsimp only at hbit
        have hidx : (⟨1 * a.M' + (i - a.M'), by omega⟩ : Fin (2 * a.M')) = ⟨i, hi⟩ := by
          ext; dsimp only; omega
        rwa [hidx] at hbit
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, hdm⟩
      have hdlt : d < 2 ^ a.M' := lt_of_le_of_lt hdN a.hN_lt
      have hmlt : m < 2 ^ a.M' := lt_of_le_of_lt hmN a.hN_lt
      let w : Fin (2 * a.M') → Bool := fun i =>
        if i.val < a.M' then d.testBit i.val else m.testBit (i.val - a.M')
      have hbd : busVal (busAt a.M' 0) (e2 w) = d := by
        have hmap : (busAt a.M' 0).map (e2 w) = (List.range a.M').map (fun r => d.testBit r) := by
          apply List.ext_getElem
          · simp [busAt]
          · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
            have hr2' : r < 2 * a.M' := by omega
            simp [busAt, e2, w, hr, hr2']
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' d hdlt
      have hbm : busVal (busAt a.M' 1) (e2 w) = m := by
        have hmap : (busAt a.M' 1).map (e2 w) = (List.range a.M').map (fun r => m.testBit r) := by
          apply List.ext_getElem
          · simp [busAt]
          · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
            have hr2' : a.M' + r < 2 * a.M' := by omega
            have hge : ¬ (a.M' + r < a.M') := by omega
            simp [busAt, e2, w, hr2', hge]
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' m hmlt
      refine ⟨w, ?_, Prod.ext hbd hbm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change 1 ≤ busVal (busAt a.M' 0) (e2 w) ∧ _
      rw [hbd, hbm]; exact ⟨hd1, hdN, hm1, hmN, hdm⟩
  refine Eq.trans ?_ (ZMod.val_natCast_of_lt hcard_lt)
  exact congrArg (fun k : ℕ => (k : ZMod (2 ^ (2 * a.M' + 1))).val) (hbij _)

theorem divisorCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : SummatoryInstance M₀,
        (divisorCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (divisorCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (divisorCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (divisorCircuitDesc a).nWires + (divisorCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' := by
  obtain ⟨C_m, C_dm, hCm1, _, hmul⟩ := mulGadget_spec hL
  obtain ⟨M₀, hM₀, hdeg⟩ := exists_deg_threshold C_dm
  let C_edge := C_m + 100
  refine ⟨M₀, C_edge, hM₀, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hState : (divisorCircuitState a).edgeCount ≤ C_edge * a.M' ∧
      ((divisorCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((C_dm : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
    unfold divisorCircuitState; dsimp only
    set M' := a.M'; set s0 := initBusState 2 M'
    have h1 := rangeGadget_spec s0 (busAt M' 0) (busAt_bounds (by decide)) 1 a.N
    set s1 := rangeGadget s0 (busAt M' 0) _ 1 a.N
    have h2 := rangeGadget_spec s1 (busAt M' 1) (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1) 1 a.N
    set s2 := rangeGadget s1 (busAt M' 1) _ 1 a.N
    set pBus := (s2.allocBus (2 * M')).1; set s3 := (s2.allocBus (2 * M')).2
    have h4 := hmul s3 (busAt M' 0) (busAt M' 1) pBus (by simp [busAt_length])
      (by simp [pBus, busAt_length, allocBus_length])
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (le_trans (le_trans h1.1.1 h2.1.1) (Nat.le_add_right _ _)))
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (le_trans (le_trans h1.1.1 h2.1.1) (Nat.le_add_right _ _)))
      (fun w hw => (allocBus_bounds (2 * M') s2 w hw).2)
    set s4 := mulGadget s3 (busAt M' 0) (busAt M' 1) pBus _ _ _ _ _
    have h5 := rangeGadget_spec s4 pBus (fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s2 w hw).2 h4.1.1) 1 a.N
    set s5 := rangeGadget s4 pBus (fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s2 w hw).2 h4.1.1) 1 a.N
    constructor
    · have hs0e : s0.edgeCount = 0 := rfl
      have hs3e : s3.edgeCount = s2.edgeCount := allocBus_edgeCount (2 * M') s2
      have hpL : pBus.length = 2 * M' := allocBus_length (2 * M') s2
      have he1 : s1.edgeCount ≤ 14 * M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
      have he2 : s2.edgeCount ≤ s1.edgeCount + 14 * M' + 8 := by simpa [busAt_length] using h2.2.1
      have he4 : s4.edgeCount ≤ s3.edgeCount + C_m * M' + 30 := by simpa [busAt_length] using h4.2.1
      have he5 : s5.edgeCount ≤ s4.edgeCount + 14 * (2 * M') + 8 := by simpa [s5, hpL] using h5.2.1
      have hring : C_edge * M' = C_m * M' + 100 * M' := by dsimp only [C_edge]; ring
      change s5.edgeCount ≤ C_edge * M'
      omega
    · set R : ℝ := max 6 ((C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96)
      have ha0 : s0.maxGateArity = 0 := rfl
      have ha2 : s2.maxGateArity ≤ 6 := by have := h1.2.2; have := h2.2.2; omega
      have ha3 : s3.maxGateArity ≤ 6 := by rwa [allocBus_maxGateArity]
      have ha4 : (s4.maxGateArity : ℝ) ≤ R := by
        have h := h4.2.2; rw [busAt_length] at h
        have ha3r : (s3.maxGateArity : ℝ) ≤ 6 := by exact_mod_cast ha3
        exact le_trans h (max_le (le_trans ha3r (le_max_left _ _)) (le_max_right _ _))
      have ha5 : (s5.maxGateArity : ℝ) ≤ max (s4.maxGateArity : ℝ) 6 := by exact_mod_cast h5.2.2
      exact le_trans ha5 (max_le ha4 (le_max_left _ _))
  have hGood := divisorCircuitState_stateGood hM₀ a
  have hnw : (divisorCircuitDesc a).nWires ≤ (divisorCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M' + 1)
  have hgl : (divisorCircuitDesc a).gates.length ≤ (divisorCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M' + 1)
  refine ⟨hState.1, ?_,
    le_trans (divisorCircuitDesc a).normalizeFanout_maxDegree_le
      (hdeg a.M' a.hM' (divisorCircuitDesc a).maxGateArity hState.2), ?_⟩
  · have hne := (divisorCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (divisorCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 3 * (C_edge * a.M') = 3 * C_edge * a.M' := by ring
    omega
  · have hce : (divisorCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 2 * (C_edge * a.M') = 2 * C_edge * a.M' := by ring
    omega

/-! ## Section 2: Totient Sum Unweighted BTN Circuit (`totientCircuitDesc`) -/

/-- Concrete `CircuitState` for `∑_{2 ≤ d ≤ N} φ(d)`: enforces `2 ≤ d ≤ N` and bounded Bézout
witness `(h, u, v)` on `initBusState 4 M'`. -/
noncomputable def totientCircuitState {M₀ : ℕ} (a : SummatoryInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 4 M'
  let dBus := busAt M' 0; let hBus := busAt M' 1
  let uBus := busAt M' 2; let vBus := busAt M' 3
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ hBus, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ uBus, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ vBus, w < s0.nWires := busAt_bounds (by decide)
  let s1 := rangeGadget s0 dBus hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 dBus hd0 2 a.N).1.1
  bezoutStage s1 M' a.N dBus hBus uBus vBus
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs01)

/-- Concrete `CircuitDesc` for `∑_{2 ≤ d ≤ N} φ(d)` with linear precision `P = 2 * M' + 1`. -/
noncomputable def totientCircuitDesc {M₀ : ℕ} (a : SummatoryInstance M₀) : CircuitDesc :=
  (totientCircuitState a).toCircuitDesc (2 * a.M' + 1)

lemma totientCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    StateGood (totientCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have h2lt : 2 < 2 ^ a.M' := lt_of_le_of_lt a.hN2 a.hN_lt
  unfold totientCircuitState; dsimp only
  set M' := a.M'; set s0 := initBusState 4 M'
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt M' 3, w < s0.nWires := busAt_bounds (by decide)
  have h01 := rangeGadget_ext_covers_xs s0 (busAt M' 0) hd0 2 a.N a.hN2
    (by rw [busAt_length]; exact h2lt) (by rw [busAt_length]; exact a.hN_lt)
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have h12 := bezoutStage_ext s1 M' a.N hM16 (busAt M' 0) (busAt M' 1) (busAt M' 2) (busAt M' 3)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) h01.1.nw_le)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) h01.1.nw_le)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) h01.1.nw_le)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) h01.1.nw_le)
  have hAll : StateExtGood s0 (bezoutStage s1 M' a.N _ _ _ _ _ _ _ _ _ _ _ _) := h01.1.trans h12.1
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [s0, initBusState])
    · exact h⟩
  by_cases hw0 : w < 4 * M'
  · by_cases c0 : w < M'
    · obtain ⟨g, hg, hgw⟩ := h01.2 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega))
      exact ⟨g, h12.1.gates_sub _ hg, hgw⟩
    · by_cases c1 : w < 2 * M'
      · exact h12.2.1 w (mem_busAt_of_bounds (b := 1) (by omega) (by omega))
      · by_cases c2 : w < 3 * M'
        · exact h12.2.2.1 w (mem_busAt_of_bounds (b := 2) (by omega) (by omega))
        · exact h12.2.2.2 w (mem_busAt_of_bounds (b := 3) (by omega) (by omega))
  · exact hAll.cov_new w (by change 4 * M' ≤ w; omega) hw

theorem totientCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    (totientCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (totientCircuitState_stateGood hM₀ a) (2 * a.M' + 1)

theorem totientCircuitDesc_nonempty {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    0 < (totientCircuitDesc a).nWires ∨ 0 < (totientCircuitDesc a).gates.length := by
  left
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hge : 4 * a.M' ≤ (totientCircuitState a).nWires := by
    unfold totientCircuitState; dsimp only
    set s0 := initBusState 4 a.M'
    have h01 := rangeGadget_ext s0 (busAt a.M' 0) (busAt_bounds (by decide)) 2 a.N
    have h12 := (bezoutStage_ext (rangeGadget s0 (busAt a.M' 0) _ 2 a.N) a.M' a.N hM16
      (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
      (busAt_length _ 0) (busAt_length _ 1) (busAt_length _ 2) (busAt_length _ 3)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h01.nw_le)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h01.nw_le)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h01.nw_le)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h01.nw_le)).1
    exact le_trans h01.nw_le h12.nw_le
  change 0 < (totientCircuitState a).nWires; omega

theorem totientCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SummatoryInstance M₀) :
    ExtendsUniquely (initBusState 4 a.M') (totientCircuitState a) (fun val =>
      let d := busVal (busAt a.M' 0) val; let h := busVal (busAt a.M' 1) val
      let u := busVal (busAt a.M' 2) val; let v := busVal (busAt a.M' 3) val
      2 ≤ d ∧ d ≤ a.N ∧ 1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1) := by
  unfold totientCircuitState; dsimp only
  set s0 := initBusState 4 a.M'
  have hd0 : ∀ w ∈ busAt a.M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt a.M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt a.M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt a.M' 3, w < s0.nWires := busAt_bounds (by decide)
  have h1 := (rangeGadget_spec s0 (busAt a.M' 0) hd0 2 a.N).1
  set s1 := rangeGadget s0 (busAt a.M' 0) hd0 2 a.N
  have h2 := bezoutStage_extends hL s1 a.M' a.N (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) h1.1)
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (hd0 w hw)), busVal_congr (fun w hw => heq w (hh0 w hw)),
        busVal_congr (fun w hw => heq w (hu0 w hw)), busVal_congr (fun w hw => heq w (hv0 w hw))])
  rcases h02 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; dsimp only
  constructor
  · rintro ⟨hd2, hdN, hh1, hhd, hu1, hud, hvh, hbez⟩
    exact ⟨⟨hd2, hdN⟩, hh1, by omega, hhd, hu1, by omega, hud, hvh, hbez⟩
  · rintro ⟨⟨hd2, hdN⟩, hh1, _, hhd, hu1, _, hud, hvh, hbez⟩
    exact ⟨hd2, hdN, hh1, hhd, hu1, hud, hvh, hbez⟩

/-- Exact unweighted contraction for `totientCircuitDesc`:
`1 + (totientCircuitDesc a).evalWireSum.val = totientSum a.N`. -/
theorem totientCircuitDesc_evalWireSum (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    (totientCircuitDesc a).evalWireSum.val = ∑ d ∈ Finset.Icc 2 a.N, (bezoutWitnesses d).card ∧
    1 + (totientCircuitDesc a).evalWireSum.val = totientSum a.N := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hCov := totientCircuitDesc_allWiresUsed hM₀ a
  have hContr := (totientCircuitDesc a).contraction_eq_wire_sum hCov
  have hCardZ := extendsUniquely_contraction_eq_card (P_mod := 2 * a.M' + 1)
    (totientCircuitState_extends hL a) hCov
  set S := (Finset.Icc 2 a.N).sigma bezoutWitnesses
  have hScard : S.card = ∑ d ∈ Finset.Icc 2 a.N, (bezoutWitnesses d).card := Finset.card_sigma _ _
  have hSlt : S.card < 2 ^ (2 * a.M' + 1) := by
    rw [hScard]
    have hsum : ∑ d ∈ Finset.Icc 2 a.N, (bezoutWitnesses d).card ≤ ∑ _d ∈ Finset.Icc 2 a.N, a.N := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [card_bezoutWitnesses_eq_totient (Finset.mem_Icc.mp hd).1]
      exact le_trans (Nat.totient_le d) (Finset.mem_Icc.mp hd).2
    have hcard_le : (Finset.Icc 2 a.N).card ≤ a.N := by simp [Nat.card_Icc]
    have hNN : a.N * a.N < 2 ^ a.M' * 2 ^ a.M' := Nat.mul_lt_mul'' a.hN_lt a.hN_lt
    have hpow : 2 ^ a.M' * 2 ^ a.M' = 2 ^ (2 * a.M') := by rw [← pow_add, two_mul]
    have hpow2 : 2 ^ (2 * a.M') < 2 ^ (2 * a.M' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have : (Finset.Icc 2 a.N).card * a.N ≤ a.N * a.N := Nat.mul_le_mul_right a.N hcard_le
    omega
  have hbij : ∀ (inst : DecidablePred (fun w : Fin (4 * a.M') → Bool =>
      let val := fun i => if h : i < 4 * a.M' then w ⟨i, h⟩ else false
      2 ≤ busVal (busAt a.M' 0) val ∧ busVal (busAt a.M' 0) val ≤ a.N ∧
      1 ≤ busVal (busAt a.M' 1) val ∧ busVal (busAt a.M' 1) val < busVal (busAt a.M' 0) val ∧
      1 ≤ busVal (busAt a.M' 2) val ∧ busVal (busAt a.M' 2) val < busVal (busAt a.M' 0) val ∧
      busVal (busAt a.M' 3) val < busVal (busAt a.M' 1) val ∧
      busVal (busAt a.M' 2) val * busVal (busAt a.M' 1) val =
        busVal (busAt a.M' 3) val * busVal (busAt a.M' 0) val + 1)),
      (@Finset.filter _ _ inst Finset.univ).card = S.card := by
    intro inst
    let e4 : (Fin (4 * a.M') → Bool) → (ℕ → Bool) := fun w i => if h : i < 4 * a.M' then w ⟨i, h⟩ else false
    apply Finset.card_bij (fun w _ =>
      (⟨busVal (busAt a.M' 0) (e4 w),
        (busVal (busAt a.M' 1) (e4 w), busVal (busAt a.M' 2) (e4 w), busVal (busAt a.M' 3) (e4 w))⟩ :
        Σ _ : ℕ, ℕ × ℕ × ℕ))
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, mem_bezoutWitnesses]
      exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩
    · intro w₁ _ w₂ _ hEq
      have hd : busVal (busAt a.M' 0) (e4 w₁) = busVal (busAt a.M' 0) (e4 w₂) := congrArg Sigma.fst hEq
      have hRest := eq_of_heq (Sigma.mk.inj hEq).2
      have hh : busVal (busAt a.M' 1) (e4 w₁) = busVal (busAt a.M' 1) (e4 w₂) := congrArg Prod.fst hRest
      have hu : busVal (busAt a.M' 2) (e4 w₁) = busVal (busAt a.M' 2) (e4 w₂) := congrArg (fun p => p.2.1) hRest
      have hv : busVal (busAt a.M' 3) (e4 w₁) = busVal (busAt a.M' 3) (e4 w₂) := congrArg (fun p => p.2.2) hRest
      funext ⟨i, hi⟩
      let b := i / a.M'; let r := i % a.M'
      have hb : b < 4 := Nat.div_lt_of_lt_mul (by omega)
      have hr : r < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (busAt a.M' b) (e4 w₁) = busVal (busAt a.M' b) (e4 w₂) := by
        interval_cases b <;> assumption
      rw [busVal_busAt_of_fn (k := 4) le_rfl hb w₁, busVal_busAt_of_fn (k := 4) le_rfl hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨r, hr⟩
      have hidx : (⟨b * a.M' + r, by omega⟩ : Fin (4 * a.M')) = ⟨i, hi⟩ := by ext; exact hir
      simpa [hidx] using hbit
    · rintro ⟨d, h, u, v⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, mem_bezoutWitnesses] at hp
      rcases hp with ⟨⟨hd2, hdN⟩, hh1, hhd, hu1, hud, hvh, hbez⟩
      have hdlt : d < 2 ^ a.M' := lt_of_le_of_lt hdN a.hN_lt
      have hhlt : h < 2 ^ a.M' := lt_trans hhd hdlt
      have hult : u < 2 ^ a.M' := lt_trans hud hdlt
      have hvlt : v < 2 ^ a.M' := lt_trans hvh hhlt
      let w : Fin (4 * a.M') → Bool := fun i =>
        match i.val / a.M' with
        | 0 => d.testBit (i.val % a.M')
        | 1 => h.testBit (i.val % a.M')
        | 2 => u.testBit (i.val % a.M')
        | _ => v.testBit (i.val % a.M')
      have hdiv_mod : ∀ b r, r < a.M' → (b * a.M' + r) / a.M' = b ∧ (b * a.M' + r) % a.M' = r := fun b r hr =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
      have hbus_w : ∀ b < 4, ∀ x, x < 2 ^ a.M' →
          (∀ r < a.M', e4 w (b * a.M' + r) = x.testBit r) → busVal (busAt a.M' b) (e4 w) = x := by
        intro b _ x hx hbit
        have hmap : (busAt a.M' b).map (e4 w) = (List.range a.M').map (fun r => x.testBit r) := by
          apply List.ext_getElem
          · simp [busAt]
          · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
            simp only [busAt, List.getElem_map, List.getElem_range]; exact hbit r hr
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' x hx
      have hbd : busVal (busAt a.M' 0) (e4 w) = d := hbus_w 0 (by decide) d hdlt (fun r hr => by
        have hdm := hdiv_mod 0 r hr; have hlt : 0 * a.M' + r < 4 * a.M' := by omega
        dsimp only [e4, w]; rw [dite_eq_left hlt, hdm.1, hdm.2]; rfl)
      have hbh : busVal (busAt a.M' 1) (e4 w) = h := hbus_w 1 (by decide) h hhlt (fun r hr => by
        have hdm := hdiv_mod 1 r hr; have hlt : 1 * a.M' + r < 4 * a.M' := by omega
        dsimp only [e4, w]; rw [dite_eq_left hlt, hdm.1, hdm.2]; rfl)
      have hbu : busVal (busAt a.M' 2) (e4 w) = u := hbus_w 2 (by decide) u hult (fun r hr => by
        have hdm := hdiv_mod 2 r hr; have hlt : 2 * a.M' + r < 4 * a.M' := by omega
        dsimp only [e4, w]; rw [dite_eq_left hlt, hdm.1, hdm.2]; rfl)
      have hbv : busVal (busAt a.M' 3) (e4 w) = v := hbus_w 3 (by decide) v hvlt (fun r hr => by
        have hdm := hdiv_mod 3 r hr; have hlt : 3 * a.M' + r < 4 * a.M' := by omega
        dsimp only [e4, w]; rw [dite_eq_left hlt, hdm.1, hdm.2]; rfl)
      refine ⟨w, ?_, by simp only [hbd, hbh, hbu, hbv]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change 2 ≤ busVal (busAt a.M' 0) (e4 w) ∧ _
      rw [hbd, hbh, hbu, hbv]; exact ⟨hd2, hdN, hh1, hhd, hu1, hud, hvh, hbez⟩
  have heval : (totientCircuitDesc a).evalWireSum.val = ∑ d ∈ Finset.Icc 2 a.N, (bezoutWitnesses d).card := by
    rw [← hContr]
    change ((totientCircuitState a).toCircuitDesc (2 * a.M' + 1)).toConcreteBTN.contraction.val = _
    rw [hCardZ, ← hScard]
    refine Eq.trans ?_ (ZMod.val_natCast_of_lt hSlt)
    exact congrArg (fun k : ℕ => (k : ZMod (2 ^ (2 * a.M' + 1))).val) (hbij _)
  exact ⟨heval, by rw [heval, ← totientSum_eq_one_add_bezout (by have := a.hN2; omega)]⟩

theorem totientCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : SummatoryInstance M₀,
        (totientCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (totientCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (totientCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (totientCircuitDesc a).nWires + (totientCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' := by
  obtain ⟨C_m, C_dm, hCm1, _, hbez⟩ := bezoutStage_cost hL
  obtain ⟨M₀, hM₀, hdeg⟩ := exists_deg_threshold C_dm
  let C_edge := 2 * C_m + 100
  refine ⟨M₀, C_edge, hM₀, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hState : (totientCircuitState a).edgeCount ≤ C_edge * a.M' ∧
      ((totientCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((C_dm : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
    unfold totientCircuitState; dsimp only
    set s0 := initBusState 4 a.M'
    have h1 := rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by decide)) 2 a.N
    set s1 := rangeGadget s0 (busAt a.M' 0) _ 2 a.N
    have h2 := hbez s1 a.M' a.N (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
      (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1)
    constructor
    · have hs0e : s0.edgeCount = 0 := rfl
      have he1 : s1.edgeCount ≤ 14 * a.M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
      have hring : C_edge * a.M' = (2 * C_m + 60) * a.M' + 40 * a.M' := by dsimp only [C_edge]; ring
      have he2 := h2.1
      exact le_trans he2 (by omega)
    · have ha0 : s0.maxGateArity = 0 := rfl
      have ha1 : s1.maxGateArity ≤ 6 := by have := h1.2.2; omega
      have ha1r : (s1.maxGateArity : ℝ) ≤ 6 := by exact_mod_cast ha1
      exact le_trans h2.2 (max_le (le_trans ha1r (le_max_left _ _)) (le_max_right _ _))
  have hGood := totientCircuitState_stateGood hM₀ a
  have hnw : (totientCircuitDesc a).nWires ≤ (totientCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M' + 1)
  have hgl : (totientCircuitDesc a).gates.length ≤ (totientCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M' + 1)
  refine ⟨hState.1, ?_,
    le_trans (totientCircuitDesc a).normalizeFanout_maxDegree_le
      (hdeg a.M' a.hM' (totientCircuitDesc a).maxGateArity hState.2), ?_⟩
  · have hne := (totientCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (totientCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 3 * (C_edge * a.M') = 3 * C_edge * a.M' := by ring
    omega
  · have hce : (totientCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 2 * (C_edge * a.M') = 2 * C_edge * a.M' := by ring
    omega

end PrimeDirichletTM2.TM2.MultSummatory
