import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxSpec

/-!
# Witness Bijection and Support Cardinality for `sigmaBoxCircuitDesc` (`SigmaBoxBijection`)

Proves the Paper Lemma 9, Step 3 semantic correctness and support bound for `sigmaBoxCircuitDesc`:
1. `sigmaBoxCircuitState_extends`: exact `ExtendsUniquely` from the `6 * M'` primary wires
   `(d, h, m, n, u, v)` enforcing `IsSigmaBoxWitness`.
2. `sigmaBox_bijection_and_support_card`:
   - exact bijection between satisfying full assignments `sigmaBoxSatisfying a` and admissible
     witness tuples `sigmaBoxWitnesses a`,
   - exact bijection between designated-wire support `sigmaBoxDesignSupport hL a` (over the
     `4 * M'` designated wires `(d, h, m, n)`) and `sigmaBoxWitnesses a` via `bezout_unique_iff`,
   - support cardinality bound `(sigmaBoxDesignSupport hL a).card ≤ 2 ^ (3 * a.M')`,
   - exact contraction `(sigmaBoxCircuitDesc a).evalWireSum.val = (sigmaBoxWitnesses a).card`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState
open PrimeDirichletTM2.NumberTheory

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-- Exact Paper Lemma 9, Step 3 witness predicate for a dyadic box `(ℓ_d, ℓ_m, ℓ_n)`. -/
def IsSigmaBoxWitness {M₀ : ℕ} (a : SigmaBoxInstance M₀) (d h m n u v : ℕ) : Prop :=
  4 ≤ n ∧ n ≤ a.U ∧ n ^ a.j ≡ a.k [MOD a.N] ∧
  d * m = n ∧ 2 ≤ d ∧ 2 ≤ m ∧
  1 ≤ h ∧ h < d ∧
  1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1 ∧
  2 ^ a.ℓ_d ≤ d ∧ d < 2 ^ (a.ℓ_d + 1) ∧
  2 ^ a.ℓ_m ≤ m ∧ m < 2 ^ (a.ℓ_m + 1) ∧
  2 ^ a.ℓ_n ≤ n ∧ n < 2 ^ (a.ℓ_n + 1)

/-- Finite set of admissible witness 6-tuples `(d, h, m, n, u, v)` in the dyadic box. -/
noncomputable def sigmaBoxWitnesses {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (2 ^ a.M')
  (R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R).filter (fun t =>
    IsSigmaBoxWitness a t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)

/-- Satisfying full Boolean assignments of `sigmaBoxCircuitDesc a`. -/
noncomputable def sigmaBoxSatisfying {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    Finset (Fin (sigmaBoxCircuitDesc a).nWires → Bool) :=
  Finset.univ.filter (fun w =>
    ∀ g ∈ (sigmaBoxCircuitDesc a).gates,
      gatePred g.kind (g.wires.map (fun i => if h : i < (sigmaBoxCircuitDesc a).nWires then w ⟨i, h⟩ else false)))

/-- Restriction of a satisfying assignment to the `4 * M'` designated wires `(d, h, m, n)`. -/
def sigmaBoxRestrictDesign {M₀ : ℕ} (a : SigmaBoxInstance M₀)
    (h4 : 4 * a.M' ≤ (sigmaBoxCircuitDesc a).nWires)
    (w : Fin (sigmaBoxCircuitDesc a).nWires → Bool) : Fin (4 * a.M') → Bool :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h4⟩

private lemma sigmaBoxStage1_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    ExtendsUniquely (sigmaBoxInitState a.M') (sigmaBoxStage1 a) (fun val =>
      let d := busVal (sigmaBoxBus a.M' 0) val
      let m := busVal (sigmaBoxBus a.M' 2) val
      let n := busVal (sigmaBoxBus a.M' 3) val
      4 ≤ n ∧ n ≤ a.U ∧ n ^ a.j ≡ a.k [MOD a.N] ∧
      2 ^ a.ℓ_d ≤ d ∧ d ≤ 2 ^ (a.ℓ_d + 1) - 1 ∧
      2 ^ a.ℓ_m ≤ m ∧ m ≤ 2 ^ (a.ℓ_m + 1) - 1 ∧
      2 ^ a.ℓ_n ≤ n ∧ n ≤ 2 ^ (a.ℓ_n + 1) - 1 ∧
      d * m = n) := by
  obtain ⟨_, _, _, _, hpm⟩ := powerModGadget_spec hL
  obtain ⟨_, _, _, _, hmul⟩ := mulGadget_spec hL
  unfold sigmaBoxStage1; dsimp only
  set M' := a.M'; set s0 := sigmaBoxInitState M'
  set dBus := sigmaBoxBus M' 0; set mBus := sigmaBoxBus M' 2; set nBus := sigmaBoxBus M' 3
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := sigmaBoxBus_bounds M' 0 (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := sigmaBoxBus_bounds M' 2 (by decide)
  have hn0 : ∀ w ∈ nBus, w < s0.nWires := sigmaBoxBus_bounds M' 3 (by decide)
  set zeroPad := (s0.allocBus M').1; set s1 := (s0.allocBus M').2
  have hz1 : ∀ w ∈ zeroPad, w < s1.nWires := fun w hw => (allocBus_bounds M' s0 w hw).2
  set s2 := clampConstGadget s1 zeroPad hz1 0
  have hzExt := allocZeroBus_extends s0 M'
  have hs02 : s0.nWires ≤ s2.nWires := hzExt.1
  have hz2 : ∀ w ∈ zeroPad, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (hz1 w hw) (clampConstGadget_spec s1 zeroPad hz1 0).1.1
  have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn0 w hw) hs02
  have h3 := (rangeGadget_spec s2 nBus hn2 4 a.U).1
  set s3 := rangeGadget s2 nBus hn2 4 a.U
  have hn3 : ∀ w ∈ nBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) h3.1
  have h4 := (hpm a.j a.hj1 a.N a.k a.hN1 s3 nBus (by rw [sigmaBoxBus_length]; exact a.hN_lt) hn3).1
  set s4 := powerModGadget a.j a.hj1 a.N a.k s3 nBus hn3
  have hs04 : s0.nWires ≤ s4.nWires := le_trans hs02 (le_trans h3.1 h4.1)
  have hd4 : ∀ w ∈ dBus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hd0 w hw) hs04
  have h5 := (rangeGadget_spec s4 dBus hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).1
  set s5 := rangeGadget s4 dBus hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hm5 : ∀ w ∈ mBus, w < s5.nWires := fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans hs04 h5.1)
  have h6 := (rangeGadget_spec s5 mBus hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)).1
  set s6 := rangeGadget s5 mBus hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hn6 : ∀ w ∈ nBus, w < s6.nWires := fun w hw => lt_of_lt_of_le (hn0 w hw) (le_trans hs04 (le_trans h5.1 h6.1))
  have h7 := (rangeGadget_spec s6 nBus hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)).1
  set s7 := rangeGadget s6 nBus hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have hs07 : s0.nWires ≤ s7.nWires := le_trans hs04 (le_trans h5.1 (le_trans h6.1 h7.1))
  have hs27 : s2.nWires ≤ s7.nWires := le_trans h3.1 (le_trans h4.1 (le_trans h5.1 (le_trans h6.1 h7.1)))
  have h8 := (hmul s7 dBus mBus (nBus ++ zeroPad)
    (by simp [dBus, mBus, sigmaBoxBus_length])
    (by simp [dBus, nBus, zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs07)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (hn0 w h1) hs07
      · exact lt_of_lt_of_le (hz2 w h2) hs27)).1
  have h2_4 := h3.trans h4 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hn0 w hw) hs02))])
  have h2_5 := h2_4.trans h5 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd0 w hw) hs02))])
  have h2_6 := h2_5.trans h6 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hm0 w hw) hs02))])
  have h2_7 := h2_6.trans h7 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hn0 w hw) hs02))])
  have h2_8 := h2_7.trans h8 (fun v₁ v₂ heq => by
    have hcd := busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd0 w hw) hs02))
    have hcm := busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hm0 w hw) hs02))
    have hcnz : busVal (nBus ++ zeroPad) v₁ = busVal (nBus ++ zeroPad) v₂ :=
      busVal_congr (fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact heq w (lt_of_lt_of_le (hn0 w h1) hs02)
        · exact heq w (hz2 w h2))
    rw [hcd, hcm, hcnz])
  rcases hzExt with ⟨hw02, g0, hg0, hind0, hex0, huniq0, hval0⟩
  rcases h2_8 with ⟨hw28, g2, hg2, hind2, hex2, huniq2⟩
  refine ⟨le_trans hw02 hw28, g0 ++ g2, by rw [hg2, hg0, List.append_assoc],
    fun g hg => by rcases List.mem_append.mp hg with h | h; exact hind0 g h; exact hind2 g h, fun val => ?_, ?_⟩
  · constructor
    · rintro ⟨hn4, hnU, hmod, hld1, hld2, hlm1, hlm2, hln1, hln2, hdm⟩
      obtain ⟨v2, hv2_eq, hv2_z, hv2_sat⟩ := hex0 val
      have hcd : busVal dBus v2 = busVal dBus val := busVal_congr (fun w hw => hv2_eq w (hd0 w hw))
      have hcm : busVal mBus v2 = busVal mBus val := busVal_congr (fun w hw => hv2_eq w (hm0 w hw))
      have hcn : busVal nBus v2 = busVal nBus val := busVal_congr (fun w hw => hv2_eq w (hn0 w hw))
      have hnz : busVal (nBus ++ zeroPad) v2 = busVal nBus val := by rw [busVal_append_zero nBus zeroPad v2 hv2_z, hcn]
      obtain ⟨v8, hv8_eq, hv8_sat⟩ := (hex2 v2).mp (by
        dsimp only
        rw [hcd, hcm, hcn, hnz]
        exact ⟨⟨⟨⟨⟨⟨hn4, hnU⟩, hmod⟩, ⟨hld1, hld2⟩⟩, ⟨hlm1, hlm2⟩⟩, ⟨hln1, hln2⟩⟩, hdm⟩)
      refine ⟨v8, fun i hi => (hv8_eq i (lt_of_lt_of_le hi hw02)).trans (hv2_eq i hi), ?_⟩
      rw [gatesSat_append]
      refine ⟨fun g hg => ?_, hv8_sat⟩
      have hmap : g.wires.map v8 = g.wires.map v2 :=
        List.map_congr_left (fun w hw => hv8_eq w (s2.hBounds g (by rw [hg0]; exact List.mem_append_right _ hg) w hw))
      rw [hmap]; exact hv2_sat g hg
    · rintro ⟨v8, hv8_eq, hsat⟩
      rw [gatesSat_append] at hsat
      have hv8_z : busVal zeroPad v8 = 0 := hval0 v8 hsat.1
      have hcond := (hex2 v8).mpr ⟨v8, fun _ _ => rfl, hsat.2⟩
      dsimp only at hcond
      have hcd : busVal dBus v8 = busVal dBus val := busVal_congr (fun w hw => hv8_eq w (hd0 w hw))
      have hcm : busVal mBus v8 = busVal mBus val := busVal_congr (fun w hw => hv8_eq w (hm0 w hw))
      have hcn : busVal nBus v8 = busVal nBus val := busVal_congr (fun w hw => hv8_eq w (hn0 w hw))
      have hnz : busVal (nBus ++ zeroPad) v8 = busVal nBus val := by rw [busVal_append_zero nBus zeroPad v8 hv8_z, hcn]
      rw [hcd, hcm, hcn, hnz] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hn4, hnU⟩, hmod⟩, ⟨hld1, hld2⟩⟩, ⟨hlm1, hlm2⟩⟩, ⟨hln1, hln2⟩⟩, hdm⟩
      exact ⟨hn4, hnU, hmod, hld1, hld2, hlm1, hlm2, hln1, hln2, hdm⟩
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append] at hsat1 hsat2
    exact huniq2 v₁ v₂ (huniq0 v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi

private lemma sigmaBoxStage2_extends {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    ExtendsUniquely (sigmaBoxStage1 a) (sigmaBoxStage2 a) (fun val =>
      let d := busVal (sigmaBoxBus a.M' 0) val
      let h := busVal (sigmaBoxBus a.M' 1) val
      let u := busVal (sigmaBoxBus a.M' 4) val
      let v := busVal (sigmaBoxBus a.M' 5) val
      1 ≤ h ∧ h ≤ a.U ∧ h < d ∧ 1 ≤ u ∧ u ≤ a.U ∧ u < d ∧ v < h) := by
  unfold sigmaBoxStage2; dsimp only
  set M' := a.M'; set s8 := sigmaBoxStage1 a
  have hs08 : (sigmaBoxInitState M').nWires ≤ s8.nWires := sigmaBoxStage1_nWires_le a
  set dBus := sigmaBoxBus M' 0; set hBus := sigmaBoxBus M' 1
  set uBus := sigmaBoxBus M' 4; set vBus := sigmaBoxBus M' 5
  have hd8 : ∀ w ∈ dBus, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs08
  have hh8 : ∀ w ∈ hBus, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs08
  have hu8 : ∀ w ∈ uBus, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) hs08
  have hv8 : ∀ w ∈ vBus, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) hs08
  have h9 := (rangeGadget_spec s8 hBus hh8 1 a.U).1
  set s9 := rangeGadget s8 hBus hh8 1 a.U
  have hh9 : ∀ w ∈ hBus, w < s9.nWires := fun w hw => lt_of_lt_of_le (hh8 w hw) h9.1
  have hd9 : ∀ w ∈ dBus, w < s9.nWires := fun w hw => lt_of_lt_of_le (hd8 w hw) h9.1
  have h10 := (orderGadget_spec true s9 hBus dBus (by simp [hBus, dBus, sigmaBoxBus_length]) hh9 hd9).1
  set s10 := ltGadget s9 hBus dBus (by simp [hBus, dBus, sigmaBoxBus_length]) hh9 hd9
  have hu10 : ∀ w ∈ uBus, w < s10.nWires := fun w hw => lt_of_lt_of_le (hu8 w hw) (le_trans h9.1 h10.1)
  have h11 := (rangeGadget_spec s10 uBus hu10 1 a.U).1
  set s11 := rangeGadget s10 uBus hu10 1 a.U
  have hu11 : ∀ w ∈ uBus, w < s11.nWires := fun w hw => lt_of_lt_of_le (hu10 w hw) h11.1
  have hd11 : ∀ w ∈ dBus, w < s11.nWires := fun w hw => lt_of_lt_of_le (hd9 w hw) (le_trans h10.1 h11.1)
  have h12 := (orderGadget_spec true s11 uBus dBus (by simp [uBus, dBus, sigmaBoxBus_length]) hu11 hd11).1
  set s12 := ltGadget s11 uBus dBus (by simp [uBus, dBus, sigmaBoxBus_length]) hu11 hd11
  have hv12 : ∀ w ∈ vBus, w < s12.nWires := fun w hw => lt_of_lt_of_le (hv8 w hw) (le_trans h9.1 (le_trans h10.1 (le_trans h11.1 h12.1)))
  have hh12 : ∀ w ∈ hBus, w < s12.nWires := fun w hw => lt_of_lt_of_le (hh9 w hw) (le_trans h10.1 (le_trans h11.1 h12.1))
  have h13 := (orderGadget_spec true s12 vBus hBus (by simp [vBus, hBus, sigmaBoxBus_length]) hv12 hh12).1
  have h8_10 := h9.trans h10 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hh8 w hw)), busVal_congr (fun w hw => heq w (hd8 w hw))])
  have h8_11 := h8_10.trans h11 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hu8 w hw))])
  have h8_12 := h8_11.trans h12 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hu8 w hw)), busVal_congr (fun w hw => heq w (hd8 w hw))])
  have h8_13 := h8_12.trans h13 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hv8 w hw)), busVal_congr (fun w hw => heq w (hh8 w hw))])
  rcases h8_13 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; simp only [↓reduceIte]; tauto

private lemma sigmaBoxStage3_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    ExtendsUniquely (sigmaBoxStage2 a) (sigmaBoxCircuitState a) (fun val =>
      busVal (sigmaBoxBus a.M' 4) val * busVal (sigmaBoxBus a.M' 1) val =
        busVal (sigmaBoxBus a.M' 5) val * busVal (sigmaBoxBus a.M' 0) val + 1) := by
  obtain ⟨_, _, _, _, hmul⟩ := mulGadget_spec hL
  unfold sigmaBoxCircuitState; dsimp only
  set M' := a.M'; set s13 := sigmaBoxStage2 a
  have hs013 : (sigmaBoxInitState M').nWires ≤ s13.nWires :=
    le_trans (sigmaBoxStage1_nWires_le a) (sigmaBoxStage2_nWires_le a)
  set dBus := sigmaBoxBus M' 0; set hBus := sigmaBoxBus M' 1
  set uBus := sigmaBoxBus M' 4; set vBus := sigmaBoxBus M' 5
  have hd13 : ∀ w ∈ dBus, w < s13.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs013
  have hh13 : ∀ w ∈ hBus, w < s13.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs013
  have hu13 : ∀ w ∈ uBus, w < s13.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) hs013
  have hv13 : ∀ w ∈ vBus, w < s13.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) hs013
  set uhBus := (s13.allocBus (2 * M')).1; set s14 := (s13.allocBus (2 * M')).2
  set vdBus := (s14.allocBus (2 * M')).1; set s15 := (s14.allocBus (2 * M')).2
  have hs1315 : s13.nWires ≤ s15.nWires := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have huh15 : ∀ w ∈ uhBus, w < s15.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s13 w hw).2 (Nat.le_add_right _ _)
  have hvd15 : ∀ w ∈ vdBus, w < s15.nWires := fun w hw => (allocBus_bounds (2 * M') s14 w hw).2
  have h16 := (hmul s15 uBus hBus uhBus
    (by simp [uBus, hBus, sigmaBoxBus_length])
    (by simp [uBus, uhBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu13 w hw) hs1315)
    (fun w hw => lt_of_lt_of_le (hh13 w hw) hs1315) huh15).1
  set s16 := mulGadget s15 uBus hBus uhBus _ _ _ _ _
  have h17 := (hmul s16 vBus dBus vdBus
    (by simp [vBus, dBus, sigmaBoxBus_length])
    (by simp [vBus, vdBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv13 w hw) (le_trans hs1315 h16.1))
    (fun w hw => lt_of_lt_of_le (hd13 w hw) (le_trans hs1315 h16.1))
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) h16.1)).1
  set s17 := mulGadget s16 vBus dBus vdBus _ _ _ _ _
  have h18 := (affineShiftGadget_spec s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans h16.1 h17.1))
    (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans h16.1 h17.1)) (1 : ℤ)).1
  have h15_17 := h16.trans h17 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hv13 w hw) hs1315)),
        busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd13 w hw) hs1315)),
        busVal_congr (fun w hw => heq w (hvd15 w hw))])
  have h15_18 := h15_17.trans h18 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (huh15 w hw)), busVal_congr (fun w hw => heq w (hvd15 w hw))])
  rcases h15_18 with ⟨hw1518, g15, hg15, hind15, hex15, huniq15⟩
  refine ⟨le_trans hs1315 hw1518, g15, hg15, hind15, fun val => ?_, fun v₁ v₂ heq hs1 hs2 i hi => ?_⟩
  · constructor
    · intro hbez
      set p1 := busVal uBus val * busVal hBus val
      set p2 := busVal vBus val * busVal dBus val
      have hp_lt : ∀ b1 b2, busVal (sigmaBoxBus M' b1) val * busVal (sigmaBoxBus M' b2) val < 2 ^ (2 * M') := fun b1 b2 => by
        have h1 : busVal (sigmaBoxBus M' b1) val < 2 ^ M' := by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus M' b1) val
        have h2 : busVal (sigmaBoxBus M' b2) val < 2 ^ M' := by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus M' b2) val
        calc _ < 2 ^ M' * 2 ^ M' := Nat.mul_lt_mul'' h1 h2
          _ = 2 ^ (2 * M') := by rw [← pow_add, two_mul]
      let v15 : ℕ → Bool := fun i =>
        if i < s13.nWires then val i
        else if i < s14.nWires then p1.testBit (i - s13.nWires)
        else p2.testBit (i - s14.nWires)
      have hv15_old : ∀ i < s13.nWires, v15 i = val i := fun i hi => by simp [v15, hi]
      have hv15_uh : busVal uhBus v15 = p1 := by
        have hmap : uhBus.map v15 = (List.range (2 * M')).map (fun j => p1.testBit j) := by
          apply List.ext_getElem
          · simp [uhBus, allocBus_length]
          · intro j hj1 hj2
            have hjW : j < 2 * M' := by simpa [uhBus, allocBus_length] using hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [allocBus_getElem (2 * M') s13 j hjW]
            have hlt14 : s13.nWires + j < s14.nWires := by change s13.nWires + j < s13.nWires + 2 * M'; omega
            simp [v15, hlt14]
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') p1 (hp_lt 4 1)
      have hv15_vd : busVal vdBus v15 = p2 := by
        have hmap : vdBus.map v15 = (List.range (2 * M')).map (fun j => p2.testBit j) := by
          apply List.ext_getElem
          · simp [vdBus, allocBus_length]
          · intro j hj1 hj2
            have hjW : j < 2 * M' := by simpa [vdBus, allocBus_length] using hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [allocBus_getElem (2 * M') s14 j hjW]
            have hge13 : ¬ (s14.nWires + j < s13.nWires) := by change ¬ (s13.nWires + 2 * M' + j < s13.nWires); omega
            have hge14 : ¬ (s14.nWires + j < s14.nWires) := by omega
            simp [v15, hge13, hge14]
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') p2 (hp_lt 5 0)
      have hcond15 : (busVal uBus v15 * busVal hBus v15 = busVal uhBus v15 ∧
          busVal vBus v15 * busVal dBus v15 = busVal vdBus v15) ∧
          (busVal uhBus v15 : ℤ) = (busVal vdBus v15 : ℤ) + (1 : ℤ) := by
        rw [hv15_uh, hv15_vd,
          busVal_congr (fun w hw => hv15_old w (hu13 w hw)), busVal_congr (fun w hw => hv15_old w (hh13 w hw)),
          busVal_congr (fun w hw => hv15_old w (hv13 w hw)), busVal_congr (fun w hw => hv15_old w (hd13 w hw))]
        exact ⟨⟨rfl, rfl⟩, by exact_mod_cast hbez⟩
      obtain ⟨v18, hv18_eq, hv18_sat⟩ := (hex15 v15).mp hcond15
      exact ⟨v18, fun i hi => (hv18_eq i (lt_of_lt_of_le hi hs1315)).trans (hv15_old i hi), hv18_sat⟩
    · rintro ⟨v18, hv18_eq, hv18_sat⟩
      have hcond := (hex15 v18).mpr ⟨v18, fun _ _ => rfl, hv18_sat⟩
      dsimp only at hcond
      rw [busVal_congr (fun w hw => hv18_eq w (hu13 w hw)), busVal_congr (fun w hw => hv18_eq w (hh13 w hw)),
          busVal_congr (fun w hw => hv18_eq w (hv13 w hw)), busVal_congr (fun w hw => hv18_eq w (hd13 w hw))] at hcond
      have h1 : busVal uBus val * busVal hBus val = busVal uhBus v18 := hcond.1.1
      have h2 : busVal vBus val * busVal dBus val = busVal vdBus v18 := hcond.1.2
      have h3 : (busVal uhBus v18 : ℤ) = (busVal vdBus v18 : ℤ) + 1 := hcond.2
      change busVal uBus val * busVal hBus val = busVal vBus val * busVal dBus val + 1
      omega
  · have hc1 := (hex15 v₁).mpr ⟨v₁, fun _ _ => rfl, hs1⟩
    have hc2 := (hex15 v₂).mpr ⟨v₂, fun _ _ => rfl, hs2⟩
    have huh_eq : busVal uhBus v₁ = busVal uhBus v₂ := by
      rw [← hc1.1.1, ← hc2.1.1, busVal_congr (fun w hw => heq w (hu13 w hw)), busVal_congr (fun w hw => heq w (hh13 w hw))]
    have hvd_eq : busVal vdBus v₁ = busVal vdBus v₂ := by
      rw [← hc1.1.2, ← hc2.1.2, busVal_congr (fun w hw => heq w (hv13 w hw)), busVal_congr (fun w hw => heq w (hd13 w hw))]
    have heq15 : ∀ j < s15.nWires, v₁ j = v₂ j := fun j hj => by
      by_cases hj13 : j < s13.nWires
      · exact heq j hj13
      · by_cases hj14 : j < s14.nWires
        · have hjW : j - s13.nWires < 2 * M' := by change j < s13.nWires + 2 * M' at hj14; omega
          have hje : j = uhBus[j - s13.nWires]'(by simp [uhBus, allocBus_length]; omega) := by
            rw [allocBus_getElem (2 * M') s13 (j - s13.nWires) hjW]; omega
          rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at huh_eq
          simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective uhBus.length huh_eq) ⟨j - s13.nWires, by simp [uhBus, allocBus_length]; omega⟩
        · have hjW : j - s14.nWires < 2 * M' := by change j < s14.nWires + 2 * M' at hj; omega
          have hje : j = vdBus[j - s14.nWires]'(by simp [vdBus, allocBus_length]; omega) := by
            rw [allocBus_getElem (2 * M') s14 (j - s14.nWires) hjW]; omega
          rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hvd_eq
          simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective vdBus.length hvd_eq) ⟨j - s14.nWires, by simp [vdBus, allocBus_length]; omega⟩
    exact huniq15 v₁ v₂ heq15 hs1 hs2 i hi

/-- Exact `ExtendsUniquely` specification of `sigmaBoxCircuitState a` from the `6 * M'` primary wires. -/
theorem sigmaBoxCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    ExtendsUniquely (sigmaBoxInitState a.M') (sigmaBoxCircuitState a) (fun val =>
      IsSigmaBoxWitness a
        (busVal (sigmaBoxBus a.M' 0) val) (busVal (sigmaBoxBus a.M' 1) val)
        (busVal (sigmaBoxBus a.M' 2) val) (busVal (sigmaBoxBus a.M' 3) val)
        (busVal (sigmaBoxBus a.M' 4) val) (busVal (sigmaBoxBus a.M' 5) val)) := by
  have h1 := sigmaBoxStage1_extends hL a
  have h2 := sigmaBoxStage2_extends a
  have h3 := sigmaBoxStage3_extends hL a
  have h12 := h1.trans h2 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 0 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 1 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 4 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 5 (by decide) w hw))])
  have h123 := h12.trans h3 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 0 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 1 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 4 (by decide) w hw)),
        busVal_congr (fun w hw => heq w (sigmaBoxBus_bounds a.M' 5 (by decide) w hw))])
  rcases h123 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  have h2d : 2 ≤ 2 ^ a.ℓ_d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) a.hℓd_lo)
  have h2m : 2 ≤ 2 ^ a.ℓ_m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) a.hℓm_lo)
  have hp1 : ∀ e, 1 ≤ 2 ^ e := fun e => Nat.one_le_pow _ _ (by decide)
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]
  unfold IsSigmaBoxWitness
  have hp_d := hp1 (a.ℓ_d + 1); have hp_m := hp1 (a.ℓ_m + 1); have hp_n := hp1 (a.ℓ_n + 1)
  constructor
  · rintro ⟨hn4, hnU, hmod, hdm, _, _, hh1, hhd, hu1, hud, hvh, hbez, hld1, hld2, hlm1, hlm2, hln1, hln2⟩
    refine ⟨⟨⟨hn4, hnU, hmod, hld1, by omega, hlm1, by omega, hln1, by omega, hdm⟩,
      ⟨hh1, by nlinarith, hhd, hu1, by nlinarith, hud, hvh⟩⟩, hbez⟩
  · rintro ⟨⟨⟨hn4, hnU, hmod, hld1, hld2, hlm1, hlm2, hln1, hln2, hdm⟩,
      ⟨hh1, _, hhd, hu1, _, hud, hvh⟩⟩, hbez⟩
    exact ⟨hn4, hnU, hmod, hdm, by omega, by omega, hh1, hhd, hu1, hud, hvh, hbez,
      hld1, by omega, hlm1, by omega, hln1, by omega⟩

lemma sigmaBoxCircuitDesc_nWires_ge {M₀ : ℕ} (hL : Model.UnconditionalLinnik5)
    (a : SigmaBoxInstance M₀) : 6 * a.M' ≤ (sigmaBoxCircuitDesc a).nWires :=
  (sigmaBoxCircuitState_extends hL a).1

/-- Designated-wire support `D ⊆ {0, 1}^{4 M'}`: all `4*M'`-bit assignments to `(d, h, m, n)`
that extend to a satisfying assignment of `sigmaBoxCircuitDesc a`. -/
noncomputable def sigmaBoxDesignSupport {M₀ : ℕ} (hL : Model.UnconditionalLinnik5)
    (a : SigmaBoxInstance M₀) : Finset (Fin (4 * a.M') → Bool) :=
  (sigmaBoxSatisfying a).image
    (sigmaBoxRestrictDesign a (le_trans (by omega) (sigmaBoxCircuitDesc_nWires_ge hL a)))

private lemma busVal_sigmaBoxBus_of_fn {M' nW : ℕ} (h6 : 6 * M' ≤ nW) (b : ℕ) (hb : b < 6)
    (w : Fin nW → Bool) :
    busVal (sigmaBoxBus M' b) (fun i => if h : i < nW then w ⟨i, h⟩ else false) =
      bitsToNat M' (fun i : Fin M' => w ⟨b * M' + i.val, by
        have : (b + 1) * M' ≤ 6 * M' := Nat.mul_le_mul_right M' (by omega)
        nlinarith [i.isLt]⟩) := by
  rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
  refine congrArg bitsToNatList (List.ext_getElem ?_ ?_)
  · simp [sigmaBoxBus_length]
  · intro i hi1 hi2
    have hi : i < M' := by simpa using hi2
    have hlt : b * M' + i < nW := by
      have : (b + 1) * M' ≤ 6 * M' := Nat.mul_le_mul_right M' (by omega)
      nlinarith
    simp [sigmaBoxBus, hlt]

private lemma bezout_pair_unique {d h u₁ v₁ u₂ v₂ : ℕ} (hd2 : 2 ≤ d) (hh1 : 1 ≤ h) (hhd : h < d)
    (hu1 : 1 ≤ u₁) (hud1 : u₁ < d) (hvh1 : v₁ < h) (hb1 : u₁ * h = v₁ * d + 1)
    (hu2 : 1 ≤ u₂) (hud2 : u₂ < d) (hvh2 : v₂ < h) (hb2 : u₂ * h = v₂ * d + 1) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hcop : Nat.Coprime h d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg1 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h d) u₁
    have hg2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) v₁
    rw [hb1] at hg1
    exact (Nat.dvd_add_right hg2).mp hg1
  obtain ⟨q, _, hq_uniq⟩ := (bezout_unique_iff hd2 hh1 hhd).mp hcop
  have heq := (hq_uniq (u₁, v₁) ⟨hu1, hud1, hvh1, hb1⟩).trans (hq_uniq (u₂, v₂) ⟨hu2, hud2, hvh2, hb2⟩).symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- **Paper Lemma 9, Step 3 — Exact Bijection & Support Cardinality `|D| ≤ 2^(3 * M')`**. -/
theorem sigmaBox_bijection_and_support_card (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    (sigmaBoxSatisfying a).card = (sigmaBoxWitnesses a).card ∧
    (sigmaBoxDesignSupport hL a).card = (sigmaBoxWitnesses a).card ∧
    (sigmaBoxDesignSupport hL a).card ≤ 2 ^ (3 * a.M') ∧
    (sigmaBoxCircuitDesc a).evalWireSum.val = (sigmaBoxWitnesses a).card := by
  have hExt := sigmaBoxCircuitState_extends hL a
  have h6 : 6 * a.M' ≤ (sigmaBoxCircuitDesc a).nWires := hExt.1
  have h4 : 4 * a.M' ≤ (sigmaBoxCircuitDesc a).nWires := le_trans (by omega) h6
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  set nW := (sigmaBoxCircuitDesc a).nWires
  let extW : (Fin nW → Bool) → (ℕ → Bool) := fun w i => if h : i < nW then w ⟨i, h⟩ else false
  let toTuple : (Fin nW → Bool) → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun w =>
    (busVal (sigmaBoxBus a.M' 0) (extW w), busVal (sigmaBoxBus a.M' 1) (extW w),
     busVal (sigmaBoxBus a.M' 2) (extW w), busVal (sigmaBoxBus a.M' 3) (extW w),
     busVal (sigmaBoxBus a.M' 4) (extW w), busVal (sigmaBoxBus a.M' 5) (extW w))
  rcases hExt with ⟨hw_le, gs, hgs, hind, hex, huniq⟩
  have hgs_eq : (sigmaBoxCircuitDesc a).gates = gs := by
    change (sigmaBoxCircuitState a).gates = gs; rw [hgs]; rfl
  have hdiv_mod : ∀ b r, r < a.M' → (b * a.M' + r) / a.M' = b ∧ (b * a.M' + r) % a.M' = r := fun b r hr =>
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add],
     by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  -- Part 1: exact bijection `sigmaBoxSatisfying a ↔ sigmaBoxWitnesses a`
  have hBijSat : (sigmaBoxSatisfying a).card = (sigmaBoxWitnesses a).card := by
    apply Finset.card_bij (fun w _ => toTuple w)
    · intro w hw
      simp only [sigmaBoxSatisfying, Finset.mem_filter, Finset.mem_univ, true_and, hgs_eq] at hw
      have hW := (hex (extW w)).mpr ⟨extW w, fun _ _ => rfl, fun g hg => hw g hg⟩
      simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 0) (extW w),
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 1) (extW w),
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 2) (extW w),
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 3) (extW w),
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 4) (extW w),
        by simpa [toTuple, sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 5) (extW w)⟩, hW⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [sigmaBoxSatisfying, Finset.mem_filter, Finset.mem_univ, true_and, hgs_eq] at hw₁ hw₂
      have heq6 : ∀ i < 6 * a.M', extW w₁ i = extW w₂ i := fun i hi => by
        let b := i / a.M'; let r := i % a.M'
        have hb : b < 6 := Nat.div_lt_of_lt_mul (by omega)
        have hr : r < a.M' := Nat.mod_lt i hMpos
        have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
        have hbus_eq : busVal (sigmaBoxBus a.M' b) (extW w₁) = busVal (sigmaBoxBus a.M' b) (extW w₂) := by
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg (fun p => p.2.1) hEq
          have h3 := congrArg (fun p => p.2.2.1) hEq; have h4' := congrArg (fun p => p.2.2.2.1) hEq
          have h5 := congrArg (fun p => p.2.2.2.2.1) hEq; have h6' := congrArg (fun p => p.2.2.2.2.2) hEq
          interval_cases b <;> assumption
        rw [busVal_sigmaBoxBus_of_fn h6 b hb w₁, busVal_sigmaBoxBus_of_fn h6 b hb w₂] at hbus_eq
        have hbit := congrFun (bitsToNat_injective a.M' hbus_eq) ⟨r, hr⟩
        have hilt : i < nW := lt_of_lt_of_le hi h6
        have h1 : extW w₁ i = w₁ ⟨b * a.M' + r, by omega⟩ := by simp [extW, hilt, hir]
        have h2 : extW w₂ i = w₂ ⟨b * a.M' + r, by omega⟩ := by simp [extW, hilt, hir]
        rw [h1, h2]; exact hbit
      funext ⟨i, hi⟩
      simpa [extW, hi] using huniq (extW w₁) (extW w₂) heq6 (fun g hg => hw₁ g hg) (fun g hg => hw₂ g hg) i hi
    · intro t ht
      simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      rcases ht with ⟨⟨hdL, hhL, hmL, hnL, huL, hvL⟩, hW⟩
      let v0 : ℕ → Bool := fun i =>
        match i / a.M' with
        | 0 => t.1.testBit (i % a.M')
        | 1 => t.2.1.testBit (i % a.M')
        | 2 => t.2.2.1.testBit (i % a.M')
        | 3 => t.2.2.2.1.testBit (i % a.M')
        | 4 => t.2.2.2.2.1.testBit (i % a.M')
        | _ => t.2.2.2.2.2.testBit (i % a.M')
      have hbus_v0 : ∀ b < 6, ∀ x, x < 2 ^ a.M' →
          (∀ r < a.M', v0 (b * a.M' + r) = x.testBit r) → busVal (sigmaBoxBus a.M' b) v0 = x := by
        intro b _ x hx hbit
        have hmap : (sigmaBoxBus a.M' b).map v0 = (List.range a.M').map (fun r => x.testBit r) := by
          apply List.ext_getElem
          · simp [sigmaBoxBus]
          · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
            simp only [sigmaBoxBus, List.getElem_map, List.getElem_range]; exact hbit r hr
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' x hx
      have hd0 : busVal (sigmaBoxBus a.M' 0) v0 = t.1 := hbus_v0 0 (by decide) t.1 hdL
        (fun r hr => by have hdm := hdiv_mod 0 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      have hh0 : busVal (sigmaBoxBus a.M' 1) v0 = t.2.1 := hbus_v0 1 (by decide) t.2.1 hhL
        (fun r hr => by have hdm := hdiv_mod 1 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      have hm0 : busVal (sigmaBoxBus a.M' 2) v0 = t.2.2.1 := hbus_v0 2 (by decide) t.2.2.1 hmL
        (fun r hr => by have hdm := hdiv_mod 2 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      have hn0 : busVal (sigmaBoxBus a.M' 3) v0 = t.2.2.2.1 := hbus_v0 3 (by decide) t.2.2.2.1 hnL
        (fun r hr => by have hdm := hdiv_mod 3 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      have hu0 : busVal (sigmaBoxBus a.M' 4) v0 = t.2.2.2.2.1 := hbus_v0 4 (by decide) t.2.2.2.2.1 huL
        (fun r hr => by have hdm := hdiv_mod 4 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      have hv0 : busVal (sigmaBoxBus a.M' 5) v0 = t.2.2.2.2.2 := hbus_v0 5 (by decide) t.2.2.2.2.2 hvL
        (fun r hr => by have hdm := hdiv_mod 5 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
      obtain ⟨v, hv_eq, hv_sat⟩ := (hex v0).mp (by dsimp only; rw [hd0, hh0, hm0, hn0, hu0, hv0]; exact hW)
      let w : Fin nW → Bool := fun i => v i.val
      have hext_eq : ∀ i < nW, extW w i = v i := fun i hi => by simp [extW, w, hi]
      refine ⟨w, ?_, ?_⟩
      · simp only [sigmaBoxSatisfying, Finset.mem_filter, Finset.mem_univ, true_and, hgs_eq]
        intro g hg
        have hmap : g.wires.map (extW w) = g.wires.map v :=
          List.map_congr_left (fun i hi => hext_eq i ((sigmaBoxCircuitDesc a).hBounds g (by rw [hgs_eq]; exact hg) i hi))
        change gatePred g.kind (g.wires.map (extW w)); rw [hmap]; exact hv_sat g hg
      · have hbus_w : ∀ b < 6, busVal (sigmaBoxBus a.M' b) (extW w) = busVal (sigmaBoxBus a.M' b) v0 := fun b hb =>
          busVal_congr (fun i hi => by
            have hi6 := sigmaBoxBus_bounds a.M' b hb i hi
            rw [hext_eq i (lt_of_lt_of_le hi6 h6), hv_eq i hi6])
        simp only [toTuple, hbus_w 0 (by decide), hbus_w 1 (by decide), hbus_w 2 (by decide),
          hbus_w 3 (by decide), hbus_w 4 (by decide), hbus_w 5 (by decide), hd0, hh0, hm0, hn0, hu0, hv0]
  -- Part 2: restriction to `4*M'` designated wires `(d, h, m, n)` is injective on `sigmaBoxSatisfying a`
  have hInjDesign : Set.InjOn (sigmaBoxRestrictDesign a h4) (sigmaBoxSatisfying a : Set _) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    simp only [Finset.mem_coe, sigmaBoxSatisfying, Finset.mem_filter, Finset.mem_univ, true_and, hgs_eq] at hw₁ hw₂
    have hW1 := (hex (extW w₁)).mpr ⟨extW w₁, fun _ _ => rfl, fun g hg => hw₁ g hg⟩
    have hW2 := (hex (extW w₂)).mpr ⟨extW w₂, fun _ _ => rfl, fun g hg => hw₂ g hg⟩
    have heq4 : ∀ i < 4 * a.M', extW w₁ i = extW w₂ i := fun i hi => by
      have h1 := congrFun hEq ⟨i, hi⟩
      simp only [sigmaBoxRestrictDesign] at h1
      have hilt : i < nW := lt_of_lt_of_le hi h4
      simpa [extW, hilt] using h1
    have hd_eq : busVal (sigmaBoxBus a.M' 0) (extW w₁) = busVal (sigmaBoxBus a.M' 0) (extW w₂) :=
      busVal_congr (fun i hi => heq4 i (by simp only [sigmaBoxBus, List.mem_map, List.mem_range] at hi; rcases hi with ⟨r, hr, rfl⟩; omega))
    have hh_eq : busVal (sigmaBoxBus a.M' 1) (extW w₁) = busVal (sigmaBoxBus a.M' 1) (extW w₂) :=
      busVal_congr (fun i hi => heq4 i (by simp only [sigmaBoxBus, List.mem_map, List.mem_range] at hi; rcases hi with ⟨r, hr, rfl⟩; omega))
    rcases hW1 with ⟨_, _, _, _, hd2, _, hh1, hhd, hu1, hud, hvh, hbez1, _⟩
    rcases hW2 with ⟨_, _, _, _, _, _, _, _, hu2, hud2, hvh2, hbez2, _⟩
    rw [← hd_eq] at hud2 hbez2
    rw [← hh_eq] at hvh2 hbez2
    obtain ⟨hu_eq, hv_eq⟩ := bezout_pair_unique hd2 hh1 hhd hu1 hud hvh hbez1 hu2 hud2 hvh2 hbez2
    have heq6 : ∀ i < 6 * a.M', extW w₁ i = extW w₂ i := fun i hi => by
      by_cases hi4 : i < 4 * a.M'
      · exact heq4 i hi4
      · by_cases hi5 : i < 5 * a.M'
        · rw [busVal_sigmaBoxBus_of_fn h6 4 (by decide) w₁, busVal_sigmaBoxBus_of_fn h6 4 (by decide) w₂] at hu_eq
          have hbit := congrFun (bitsToNat_injective a.M' hu_eq) ⟨i - 4 * a.M', by omega⟩
          have hilt : i < nW := lt_of_lt_of_le hi h6
          have hir : 4 * a.M' + (i - 4 * a.M') = i := by omega
          have h1 : extW w₁ i = w₁ ⟨4 * a.M' + (i - 4 * a.M'), by omega⟩ := by simp [extW, hilt, hir]
          have h2 : extW w₂ i = w₂ ⟨4 * a.M' + (i - 4 * a.M'), by omega⟩ := by simp [extW, hilt, hir]
          rw [h1, h2]; exact hbit
        · rw [busVal_sigmaBoxBus_of_fn h6 5 (by decide) w₁, busVal_sigmaBoxBus_of_fn h6 5 (by decide) w₂] at hv_eq
          have hbit := congrFun (bitsToNat_injective a.M' hv_eq) ⟨i - 5 * a.M', by omega⟩
          have hilt : i < nW := lt_of_lt_of_le hi h6
          have hir : 5 * a.M' + (i - 5 * a.M') = i := by omega
          have h1 : extW w₁ i = w₁ ⟨5 * a.M' + (i - 5 * a.M'), by omega⟩ := by simp [extW, hilt, hir]
          have h2 : extW w₂ i = w₂ ⟨5 * a.M' + (i - 5 * a.M'), by omega⟩ := by simp [extW, hilt, hir]
          rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    have h := huniq (extW w₁) (extW w₂) heq6 (fun g hg => hw₁ g hg) (fun g hg => hw₂ g hg) i hi
    dsimp only [extW] at h
    rwa [dite_eq_left hi, dite_eq_left hi] at h
  have hDesignCard : (sigmaBoxDesignSupport hL a).card = (sigmaBoxWitnesses a).card := by
    unfold sigmaBoxDesignSupport; rw [Finset.card_image_of_injOn hInjDesign, hBijSat]
  -- Part 3: support cardinality `|D| ≤ 2 ^ (3 * a.M')`
  have hSupportLe : (sigmaBoxWitnesses a).card ≤ 2 ^ (3 * a.M') := by
    let R := Finset.range (2 ^ a.M')
    have hcard_prod : (R ×ˢ R ×ˢ R).card = 2 ^ (3 * a.M') := by
      simp only [R, Finset.card_product, Finset.card_range]; rw [← pow_add, ← pow_add]; congr 1; ring
    rw [← hcard_prod]
    apply Finset.card_le_card_of_injOn (fun t => (t.1, (t.2.1, t.2.2.1)))
    · intro t ht
      simp only [Finset.mem_coe, sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, R, Finset.mem_range] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, sigmaBoxWitnesses, Finset.mem_filter] at ht₁ ht₂
      rcases Prod.mk.inj hEq with ⟨hd, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨hh, hm⟩
      rcases ht₁.2 with ⟨_, _, _, hdm1, hd2, _, hh1, hhd, hu1, hud1, hvh1, hbez1, _⟩
      rcases ht₂.2 with ⟨_, _, _, hdm2, _, _, _, _, hu2, hud2, hvh2, hbez2, _⟩
      have hn : t₁.2.2.2.1 = t₂.2.2.2.1 := by rw [← hdm1, ← hdm2, hd, hm]
      rw [← hd] at hud2 hbez2
      rw [← hh] at hvh2 hbez2
      obtain ⟨hu, hv⟩ := bezout_pair_unique hd2 hh1 hhd hu1 hud1 hvh1 hbez1 hu2 hud2 hvh2 hbez2
      exact Prod.ext hd (Prod.ext hh (Prod.ext hm (Prod.ext hn (Prod.ext hu hv))))
  -- Part 4: exact contraction `(sigmaBoxCircuitDesc a).evalWireSum.val = (sigmaBoxWitnesses a).card`
  have hContr : (sigmaBoxCircuitDesc a).evalWireSum.val = (sigmaBoxWitnesses a).card := by
    have hCov := sigmaBoxCircuitDesc_allWiresUsed hM₀ a
    have hEqC := (sigmaBoxCircuitDesc a).contraction_eq_wire_sum hCov
    have hCardZ := extendsUniquely_contraction_eq_card (P_mod := 4 * a.M') (sigmaBoxCircuitState_extends hL a) hCov
    rw [← hEqC]
    change ((sigmaBoxCircuitState a).toCircuitDesc (4 * a.M')).toConcreteBTN.contraction.val = _
    rw [hCardZ]
    have hcard_lt : (sigmaBoxWitnesses a).card < 2 ^ (4 * a.M') := by
      have hlt : 2 ^ (3 * a.M') < 2 ^ (4 * a.M') := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      omega
    have h6card : ∀ (inst : DecidablePred (fun w : Fin (6 * a.M') → Bool =>
        IsSigmaBoxWitness a
          (busVal (sigmaBoxBus a.M' 0) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false))
          (busVal (sigmaBoxBus a.M' 1) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false))
          (busVal (sigmaBoxBus a.M' 2) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false))
          (busVal (sigmaBoxBus a.M' 3) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false))
          (busVal (sigmaBoxBus a.M' 4) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false))
          (busVal (sigmaBoxBus a.M' 5) (fun i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false)))),
        (@Finset.filter _ _ inst Finset.univ).card =
        (sigmaBoxWitnesses a).card := by
      intro inst
      let e6 : (Fin (6 * a.M') → Bool) → (ℕ → Bool) := fun w i => if h : i < 6 * a.M' then w ⟨i, h⟩ else false
      apply Finset.card_bij (fun w _ =>
        (busVal (sigmaBoxBus a.M' 0) (e6 w), busVal (sigmaBoxBus a.M' 1) (e6 w),
         busVal (sigmaBoxBus a.M' 2) (e6 w), busVal (sigmaBoxBus a.M' 3) (e6 w),
         busVal (sigmaBoxBus a.M' 4) (e6 w), busVal (sigmaBoxBus a.M' 5) (e6 w)))
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 0) (e6 w),
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 1) (e6 w),
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 2) (e6 w),
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 3) (e6 w),
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 4) (e6 w),
          by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 5) (e6 w)⟩, hw⟩
      · intro w₁ _ w₂ _ hEq
        funext ⟨i, hi⟩
        let b := i / a.M'; let r := i % a.M'
        have hb : b < 6 := Nat.div_lt_of_lt_mul (by omega)
        have hr : r < a.M' := Nat.mod_lt i hMpos
        have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
        have hbus_eq : busVal (sigmaBoxBus a.M' b) (e6 w₁) = busVal (sigmaBoxBus a.M' b) (e6 w₂) := by
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg (fun p => p.2.1) hEq
          have h3 := congrArg (fun p => p.2.2.1) hEq; have h4' := congrArg (fun p => p.2.2.2.1) hEq
          have h5 := congrArg (fun p => p.2.2.2.2.1) hEq; have h6' := congrArg (fun p => p.2.2.2.2.2) hEq
          interval_cases b <;> assumption
        rw [busVal_sigmaBoxBus_of_fn le_rfl b hb w₁, busVal_sigmaBoxBus_of_fn le_rfl b hb w₂] at hbus_eq
        have hbit := congrFun (bitsToNat_injective a.M' hbus_eq) ⟨r, hr⟩
        have h1 : w₁ ⟨i, hi⟩ = w₁ ⟨b * a.M' + r, by omega⟩ := by congr 1; exact Fin.ext hir.symm
        have h2 : w₂ ⟨i, hi⟩ = w₂ ⟨b * a.M' + r, by omega⟩ := by congr 1; exact Fin.ext hir.symm
        rw [h1, h2]; exact hbit
      · intro t ht
        simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        rcases ht with ⟨⟨hdL, hhL, hmL, hnL, huL, hvL⟩, hW⟩
        let w : Fin (6 * a.M') → Bool := fun i =>
          match i.val / a.M' with
          | 0 => t.1.testBit (i.val % a.M')
          | 1 => t.2.1.testBit (i.val % a.M')
          | 2 => t.2.2.1.testBit (i.val % a.M')
          | 3 => t.2.2.2.1.testBit (i.val % a.M')
          | 4 => t.2.2.2.2.1.testBit (i.val % a.M')
          | _ => t.2.2.2.2.2.testBit (i.val % a.M')
        have hbus_w : ∀ b < 6, ∀ x, x < 2 ^ a.M' →
            (∀ r < a.M', e6 w (b * a.M' + r) = x.testBit r) → busVal (sigmaBoxBus a.M' b) (e6 w) = x := by
          intro b _ x hx hbit
          have hmap : (sigmaBoxBus a.M' b).map (e6 w) = (List.range a.M').map (fun r => x.testBit r) := by
            apply List.ext_getElem
            · simp [sigmaBoxBus]
            · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
              simp only [sigmaBoxBus, List.getElem_map, List.getElem_range]; exact hbit r hr
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' x hx
        have hd0 : busVal (sigmaBoxBus a.M' 0) (e6 w) = t.1 := hbus_w 0 (by decide) t.1 hdL
          (fun r hr => by have hdm := hdiv_mod 0 r hr; have hlt : 0 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        have hh0 : busVal (sigmaBoxBus a.M' 1) (e6 w) = t.2.1 := hbus_w 1 (by decide) t.2.1 hhL
          (fun r hr => by have hdm := hdiv_mod 1 r hr; have hlt : 1 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        have hm0 : busVal (sigmaBoxBus a.M' 2) (e6 w) = t.2.2.1 := hbus_w 2 (by decide) t.2.2.1 hmL
          (fun r hr => by have hdm := hdiv_mod 2 r hr; have hlt : 2 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        have hn0 : busVal (sigmaBoxBus a.M' 3) (e6 w) = t.2.2.2.1 := hbus_w 3 (by decide) t.2.2.2.1 hnL
          (fun r hr => by have hdm := hdiv_mod 3 r hr; have hlt : 3 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        have hu0 : busVal (sigmaBoxBus a.M' 4) (e6 w) = t.2.2.2.2.1 := hbus_w 4 (by decide) t.2.2.2.2.1 huL
          (fun r hr => by have hdm := hdiv_mod 4 r hr; have hlt : 4 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        have hv0 : busVal (sigmaBoxBus a.M' 5) (e6 w) = t.2.2.2.2.2 := hbus_w 5 (by decide) t.2.2.2.2.2 hvL
          (fun r hr => by have hdm := hdiv_mod 5 r hr; have hlt : 5 * a.M' + r < 6 * a.M' := by omega
                          dsimp only [e6]; rw [dite_eq_left hlt]; dsimp only [w]; rw [hdm.1, hdm.2]; rfl)
        refine ⟨w, ?_, by simp only [hd0, hh0, hm0, hn0, hu0, hv0]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change IsSigmaBoxWitness a (busVal (sigmaBoxBus a.M' 0) (e6 w)) _ _ _ _ _
        rw [hd0, hh0, hm0, hn0, hu0, hv0]; exact hW
    refine Eq.trans ?_ (ZMod.val_natCast_of_lt hcard_lt)
    exact congrArg (fun k : ℕ => (k : ZMod (2 ^ (4 * a.M'))).val) (h6card _)
  exact ⟨hBijSat, hDesignCard, hDesignCard ▸ hSupportLe, hContr⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
