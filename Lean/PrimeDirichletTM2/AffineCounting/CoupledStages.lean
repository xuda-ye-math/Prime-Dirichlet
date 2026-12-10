import PrimeDirichletTM2.AffineCounting.ExactPowBuilderTM2
import PrimeDirichletTM2.MultSummatory.SharedBezoutStage
import PrimeDirichletTM2.AffineCounting.CoupledEvalCoreTM2

/-!
# Reusable BTN Circuit Stages (`CoupledStages`)

Reusable circuit stages shared by Coupled `r`-form and Goldbach BTN circuit families:
`affineFormStage`, `coordBoxStage`, and `coordInactiveStage`, together with their
`StateExtGood`, `ExtendsUniquely`, and linear-edge / `O(√(M' log M'))`-arity proofs.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

private lemma busVal_allocBus_testBit (s : CircuitState) (k x : ℕ) (hx : x < 2 ^ k) (val : ℕ → Bool) :
    busVal (s.allocBus k).1 (fun u => if u < s.nWires then val u else x.testBit (u - s.nWires)) = x := by
  have hmap : (s.allocBus k).1.map (fun u => if u < s.nWires then val u else x.testBit (u - s.nWires)) =
      (List.range k).map (fun r => x.testBit r) := by
    apply List.ext_getElem (by simp [allocBus]) fun r _ hr2 => by
      have hr : r < k := by simpa using hr2
      simp [allocBus, show ¬ (s.nWires + r < s.nWires) by omega]
  unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit k x hx

private lemma allocBus_eq_of_busVal_eq (s : CircuitState) (k : ℕ) (v₁ v₂ : ℕ → Bool)
    (heq : ∀ u < s.nWires, v₁ u = v₂ u)
    (hbus : busVal (s.allocBus k).1 v₁ = busVal (s.allocBus k).1 v₂) :
    ∀ u < (s.allocBus k).2.nWires, v₁ u = v₂ u := fun u hu => by
  by_cases hus : u < s.nWires
  · exact heq u hus
  · have hsub : u - s.nWires < k := by change u < s.nWires + k at hu; omega
    have hbe : bitsToNat k (fun r : Fin k => v₁ (s.nWires + r.val)) =
        bitsToNat k (fun r : Fin k => v₂ (s.nWires + r.val)) := by
      have hb : ∀ v : ℕ → Bool, busVal (s.allocBus k).1 v = bitsToNat k (fun r : Fin k => v (s.nWires + r.val)) := fun v => by
        rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
        exact congrArg bitsToNatList (List.ext_getElem (by simp [allocBus]) fun r _ hr => by simp [allocBus])
      rw [← hb v₁, ← hb v₂, hbus]
    have hpt := congrFun (bitsToNat_injective k hbe) ⟨u - s.nWires, hsub⟩
    simpa [Nat.add_sub_of_le (by omega : s.nWires ≤ u)] using hpt

/-! ## Section 1: Reusable Stages (`affineFormStage`, `coordBoxStage`, `coordInactiveStage`) -/

/-- Enforces `4 ≤ y ≤ Ymax` and `a * n + b = y ^ j` overflow-free on `M'`-bit buses `(nBus, yBus)`
using `mulGadget`, signed `affineShiftGadget`, and `O(M')`-edge `exactPowerGadget`. -/
noncomputable def affineFormStage (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j : ℕ)
    (hj1 : 1 ≤ j) (hM2 : 2 ≤ M') (hjM : j ≤ M')
    (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
    (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) : CircuitState :=
  let s1 := rangeGadget s yBus hy 4 Ymax
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s yBus hy 4 Ymax).1.1
  let pA := s1.allocBus M'; let aBus := pA.1; let s2 := pA.2
  have haL : aBus.length = M' := allocBus_length M' s1
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  let s3 := clampConstGadget s2 aBus ha2 a
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 aBus ha2 a).1.1
  have hs03 : s.nWires ≤ s3.nWires := le_trans hs01 (le_trans (Nat.le_add_right _ _) hs23)
  let pAN := s3.allocBus (2 * M'); let anBus := pAN.1; let s4 := pAN.2
  have hanL : anBus.length = 2 * M' := allocBus_length (2 * M') s3
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have hs04 : s.nWires ≤ s4.nWires := le_trans hs03 (Nat.le_add_right _ _)
  let s5 := mulGadget s4 aBus nBus anBus (by rw [haL, hnL]) (by rw [haL, hanL])
    (fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans hs23 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hn w hw) hs04) han4
  have hs45 : s4.nWires ≤ s5.nWires := mulGadget_nWires_le s4 aBus nBus anBus _ _ _ _ _
  let anLo := anBus.take M'; let anHi := anBus.drop M'
  have hanLoL : anLo.length = M' := by rw [List.length_take, hanL, Nat.min_eq_left (by omega)]
  have hanHi5 : ∀ w ∈ anHi, w < s5.nWires := fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) hs45
  let s6 := clampConstGadget s5 anHi hanHi5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 anHi hanHi5 0).1.1
  let pW := s6.allocBus M'; let wBus := pW.1; let s7 := pW.2
  have hwL : wBus.length = M' := allocBus_length M' s6
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  have hs47 : s4.nWires ≤ s7.nWires := le_trans hs45 (le_trans hs56 (Nat.le_add_right _ _))
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs04 hs47
  let s8 := affineShiftGadget s7 anLo wBus (by rw [hanLoL, hwL])
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) hs47) hw7 b
  have hs78 : s7.nWires ≤ s8.nWires := (affineShiftGadget_spec s7 anLo wBus _ _ _ b).1.1
  exactPowerGadget j hj1 s8 yBus wBus (by rw [hyL]; exact hM2) (by rw [hyL]; exact hjM)
    (by rw [hyL, hwL])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs07 hs78))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) hs78)

lemma affineFormStage_ext (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j : ℕ)
    (hj1 : 1 ≤ j) (hM16 : 16 ≤ M') (hjM : j ≤ M')
    (ha_lt : a < 2 ^ M') (hb_lt : b.natAbs < 2 ^ M') (hY4 : 4 ≤ Ymax) (hY_lt : Ymax < 2 ^ M')
    (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
    (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    StateExtGood s (affineFormStage s M' Ymax a b j hj1 (by omega) hjM nBus yBus hnL hyL hn hy) ∧
    (∀ w ∈ yBus, ∃ g ∈ (affineFormStage s M' Ymax a b j hj1 (by omega) hjM nBus yBus hnL hyL hn hy).gates, w ∈ g.wires) := by
  unfold affineFormStage; dsimp only
  have h4lt : 4 < 2 ^ M' := lt_of_le_of_lt hY4 hY_lt
  have h01 := rangeGadget_ext_covers_xs s yBus hy 4 Ymax hY4 (by rw [hyL]; exact h4lt) (by rw [hyL]; exact hY_lt)
  set s1 := rangeGadget s yBus hy 4 Ymax
  set aBus := (s1.allocBus M').1; set s2 := (s1.allocBus M').2
  have haL : aBus.length = M' := allocBus_length M' s1
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  have h23 := clampConstGadget_ext aBus ha2 a (by rw [haL]; exact ha_lt)
  set s3 := clampConstGadget s2 aBus ha2 a
  have h13 : StateExtGood s1 s3 := h23.1.of_allocBus_covered h23.2
  have h03 : StateExtGood s s3 := h01.1.trans h13
  set anBus := (s3.allocBus (2 * M')).1; set s4 := (s3.allocBus (2 * M')).2
  have hanL : anBus.length = 2 * M' := allocBus_length (2 * M') s3
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have h45 := mulGadget_ext (s := s4) aBus nBus anBus (by rw [haL]; omega) (by rw [haL, hnL]) (by rw [haL, hanL])
    (fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans h23.1.nw_le (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hn w hw) (le_trans h03.nw_le (Nat.le_add_right _ _))) han4
  set s5 := mulGadget s4 aBus nBus anBus _ _ _ _ han4
  set anLo := anBus.take M'; set anHi := anBus.drop M'
  have hanLoL : anLo.length = M' := by rw [List.length_take, hanL, Nat.min_eq_left (by omega)]
  have h56 := clampConstGadget_ext (s := s5) anHi
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) h45.1.nw_le) 0 (Nat.two_pow_pos _)
  set s6 := clampConstGadget s5 anHi _ 0
  set wBus := (s6.allocBus M').1; set s7 := (s6.allocBus M').2
  have hwL : wBus.length = M' := allocBus_length M' s6
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  have h78 := affineShiftGadget_signed_ext s7 anLo wBus (by rw [hanLoL, hwL])
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) (le_trans h45.1.nw_le (le_trans h56.1.nw_le (Nat.le_add_right _ _))))
    hw7 b (by rw [hanLoL]; exact hb_lt)
  set s8 := affineShiftGadget s7 anLo wBus _ _ hw7 b
  have h89 := exactPowerGadget_ext j hj1 s8 yBus wBus (by rw [hyL]; omega) (by rw [hyL]; exact hjM) (by rw [hyL, hwL])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h03.nw_le (le_trans (Nat.le_add_right _ _) (le_trans h45.1.nw_le (le_trans h56.1.nw_le (le_trans (Nat.le_add_right _ _) h78.1.nw_le))))))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) h78.1.nw_le)
  have h69 : StateExtGood s6 _ := (h78.1.trans h89.1).of_allocBus_covered (fun u hu => by
    rcases h78.2.2 u hu with ⟨g, hg, hgu⟩; exact ⟨g, h89.1.gates_sub g hg, hgu⟩)
  have h49 : StateExtGood s4 _ := (h45.1.trans h56.1).trans h69
  have h39 : StateExtGood s3 _ := h49.of_allocBus_covered (fun u hu => by
    have hu' : u ∈ anLo ++ anHi := by rwa [List.take_append_drop]
    rcases List.mem_append.mp hu' with h | h
    · rcases h78.2.1 u h with ⟨g, hg, hgu⟩; exact ⟨g, h89.1.gates_sub g hg, hgu⟩
    · rcases h56.2 u h with ⟨g, hg, hgu⟩; exact ⟨g, h69.gates_sub g hg, hgu⟩)
  exact ⟨h03.trans h39, h89.2.1⟩

lemma affineFormStage_extends (hL : Model.UnconditionalLinnik5)
    (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j : ℕ)
    (hj1 : 1 ≤ j) (hM2 : 2 ≤ M') (hjM : j ≤ M')
    (ha_lt : a < 2 ^ M') (_hb_lt : b.natAbs < 2 ^ M')
    (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
    (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    ExtendsUniquely s (affineFormStage s M' Ymax a b j hj1 hM2 hjM nBus yBus hnL hyL hn hy)
      (fun val =>
        4 ≤ busVal yBus val ∧ busVal yBus val ≤ Ymax ∧
        a * busVal nBus val < 2 ^ M' ∧
        ((a * busVal nBus val : ℕ) : ℤ) + b = ((busVal yBus val ^ j : ℕ) : ℤ) ∧
        busVal yBus val ^ j < 2 ^ M') := by
  obtain ⟨_, _, _, _, hmul_all⟩ := mulGadget_spec hL
  obtain ⟨_, _, _, _, hpow_all⟩ := exactPowerGadget_spec hL
  unfold affineFormStage; dsimp only
  have h1 := (rangeGadget_spec s yBus hy 4 Ymax).1
  set s1 := rangeGadget s yBus hy 4 Ymax
  set aBus := (s1.allocBus M').1; set s2 := (s1.allocBus M').2
  have haL : aBus.length = M' := allocBus_length M' s1
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  have h3 := (clampConstGadget_spec s2 aBus ha2 a).1
  set s3 := clampConstGadget s2 aBus ha2 a
  have h13 : ExtendsUniquely s1 s3 (fun _ => True) := by
    rcases h3 with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw, gs, hgs, hind, fun val => ⟨fun _ => ?_, fun _ => trivial⟩, fun v₁ v₂ heq hsat1 hsat2 i hi => ?_⟩
    · let v0 : ℕ → Bool := fun u => if u < s1.nWires then val u else a.testBit (u - s1.nWires)
      have ha_v0 : busVal aBus v0 = a := by
        have hmap : aBus.map v0 = (List.range M').map (fun r => a.testBit r) := by
          apply List.ext_getElem
          · simp [aBus, allocBus]
          · intro r _ hr2; have hr : r < M' := by simpa using hr2
            simp [aBus, allocBus, v0, show ¬ (s1.nWires + r < s1.nWires) by omega]
        unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit M' a ha_lt
      obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ha_v0
      exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _))]; simp [v0, hu], hv'_sat⟩
    · have ha1 : busVal aBus v₁ = a := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
      have ha2' : busVal aBus v₂ = a := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
      have heq2 : ∀ u < s2.nWires, v₁ u = v₂ u := fun u hu => by
        by_cases hu1 : u < s1.nWires
        · exact heq u hu1
        · have hsub : u - s1.nWires < M' := by change u < s1.nWires + M' at hu; omega
          have hbe : bitsToNat M' (fun k : Fin M' => v₁ (s1.nWires + k.val)) =
              bitsToNat M' (fun k : Fin M' => v₂ (s1.nWires + k.val)) := by
            have hb1 : busVal aBus v₁ = bitsToNat M' (fun k : Fin M' => v₁ (s1.nWires + k.val)) := by
              rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
              exact congrArg bitsToNatList (List.ext_getElem (by simp [aBus, allocBus]) fun k _ hk => by simp [aBus, allocBus])
            have hb2 : busVal aBus v₂ = bitsToNat M' (fun k : Fin M' => v₂ (s1.nWires + k.val)) := by
              rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
              exact congrArg bitsToNatList (List.ext_getElem (by simp [aBus, allocBus]) fun k _ hk => by simp [aBus, allocBus])
            rw [← hb1, ← hb2, ha1, ha2']
          have hpt := congrFun (bitsToNat_injective M' hbe) ⟨u - s1.nWires, hsub⟩
          simpa [Nat.add_sub_of_le (by omega : s1.nWires ≤ u)] using hpt
      exact huniq v₁ v₂ heq2 hsat1 hsat2 i hi
  set anBus := (s3.allocBus (2 * M')).1; set s4 := (s3.allocBus (2 * M')).2
  have hanL : anBus.length = 2 * M' := allocBus_length (2 * M') s3
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have h5 := (hmul_all s4 aBus nBus anBus (by rw [haL, hnL]) (by rw [haL, hanL])
    (fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans h3.1 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hn w hw) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (Nat.le_add_right _ _))))) han4).1
  set s5 := mulGadget s4 aBus nBus anBus _ _ _ _ han4
  set anLo := anBus.take M'; set anHi := anBus.drop M'
  have hanLoL : anLo.length = M' := by rw [List.length_take, hanL, Nat.min_eq_left (by omega)]
  have h6 := (clampConstGadget_spec s5 anHi (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) h5.1) 0).1
  set s6 := clampConstGadget s5 anHi _ 0
  have h46 := h5.trans h6 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (han4 w (List.mem_of_mem_drop hw)))])
  set wBus := (s6.allocBus M').1; set s7 := (s6.allocBus M').2
  have hwL : wBus.length = M' := allocBus_length M' s6
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  have h8 := (affineShiftGadget_spec s7 anLo wBus (by rw [hanLoL, hwL])
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) (le_trans h46.1 (Nat.le_add_right _ _))) hw7 b).1
  set s8 := affineShiftGadget s7 anLo wBus _ _ hw7 b
  have h9 := (hpow_all j hj1 s8 yBus wBus (by rw [hyL]; exact hM2) (by rw [hyL]; exact hjM) (by rw [hyL, hwL])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (le_trans (Nat.le_add_right _ _) (le_trans h46.1 (le_trans (Nat.le_add_right _ _) h8.1)))))))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) h8.1)).1
  set s9 := exactPowerGadget j hj1 s8 yBus wBus _ _ _ _ _
  have h79 := h8.trans h9 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hy w hw) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (le_trans (Nat.le_add_right _ _) (le_trans h46.1 (Nat.le_add_right _ _)))))))),
        busVal_congr (fun w hw => heq w (hw7 w hw))])
  -- Eliminate `wBus` from `s6 → s9`
  have h69 : ExtendsUniquely s6 s9 (fun val =>
      ((busVal anLo val : ℤ) + b ≥ 0 ∧ (busVal anLo val : ℤ) + b = ((busVal yBus val ^ j : ℕ) : ℤ) ∧
        busVal yBus val ^ j < 2 ^ M')) := by
    rcases h79 with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw, gs, hgs, hind, fun val => ?_, fun v₁ v₂ heq hsat1 hsat2 i hi => ?_⟩
    · constructor
      · rintro ⟨hnn, heq_y, hlt_y⟩
        let wVal := busVal yBus val ^ j
        let v0 : ℕ → Bool := fun u => if u < s6.nWires then val u else wVal.testBit (u - s6.nWires)
        have hw_v0 : busVal wBus v0 = wVal := busVal_allocBus_testBit s6 M' wVal hlt_y val
        have han_v0 : busVal anLo v0 = busVal anLo val :=
          busVal_congr fun u hu => by
            have hlt := lt_of_lt_of_le (han4 u (List.mem_of_mem_take hu)) h46.1
            simp [v0, hlt]
        have hy_v0 : busVal yBus v0 = busVal yBus val :=
          busVal_congr fun u hu => by
            have hlt := lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (le_trans (Nat.le_add_right _ _) h46.1))))
            simp [v0, hlt]
        obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ⟨by rw [han_v0, hw_v0]; exact heq_y.symm, by rw [hy_v0, hw_v0]⟩
        exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _))]; simp [v0, hu], hv'_sat⟩
      · rintro ⟨v', hv'_eq, hv'_sat⟩
        have hP := (hex v').mpr ⟨v', fun _ _ => rfl, hv'_sat⟩
        have han_eq : busVal anLo v' = busVal anLo val :=
          busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (han4 u (List.mem_of_mem_take hu)) h46.1)
        have hy_eq : busVal yBus v' = busVal yBus val :=
          busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (le_trans (Nat.le_add_right _ _) h46.1)))))
        have hw_lt : busVal wBus v' < 2 ^ M' := by simpa [hwL] using busVal_lt wBus v'
        dsimp only at hP
        rw [han_eq] at hP; rw [hy_eq] at hP
        refine ⟨by omega, by rw [hP.2]; exact hP.1.symm, by rw [hP.2]; exact hw_lt⟩
    · have hP1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
      have hP2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
      have hy_eq : busVal yBus v₁ = busVal yBus v₂ :=
        busVal_congr fun u hu => heq u (lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (le_trans (Nat.le_add_right _ _) h46.1)))))
      have hw_eq : busVal wBus v₁ = busVal wBus v₂ := by rw [← hP1.2, ← hP2.2, hy_eq]
      exact huniq v₁ v₂ (allocBus_eq_of_busVal_eq s6 M' v₁ v₂ heq hw_eq) hsat1 hsat2 i hi
  have h49 := h46.trans h69 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun u hu => heq u (han4 u (List.mem_of_mem_take hu))),
        busVal_congr (fun u hu => heq u (lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1 (Nat.le_add_right _ _))))))])
  -- Eliminate `anBus` from `s3 → s9`
  have h39 : ExtendsUniquely s3 s9 (fun val =>
      busVal aBus val * busVal nBus val < 2 ^ M' ∧
      ((busVal aBus val * busVal nBus val : ℕ) : ℤ) + b = ((busVal yBus val ^ j : ℕ) : ℤ) ∧
      busVal yBus val ^ j < 2 ^ M') := by
    have hsplit : ∀ v : ℕ → Bool, busVal anBus v = busVal anLo v + 2 ^ M' * busVal anHi v := fun v => by
      have hcat : anBus = anLo ++ anHi := (List.take_append_drop M' anBus).symm
      rw [hcat, busVal_append, hanLoL]
    rcases h49 with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw, gs, hgs, hind, fun val => ?_, fun v₁ v₂ heq hsat1 hsat2 i hi => ?_⟩
    · constructor
      · rintro ⟨hlt_an, heq_y, hlt_y⟩
        let anVal := busVal aBus val * busVal nBus val
        have hanVal_lt : anVal < 2 ^ (2 * M') :=
          lt_of_lt_of_le hlt_an (Nat.pow_le_pow_right (by omega) (by omega))
        let v0 : ℕ → Bool := fun u => if u < s3.nWires then val u else anVal.testBit (u - s3.nWires)
        have han_v0 : busVal anBus v0 = anVal := busVal_allocBus_testBit s3 (2 * M') anVal hanVal_lt val
        have hlo_lt : busVal anLo v0 < 2 ^ M' := by simpa [hanLoL] using busVal_lt anLo v0
        have hhi0 : busVal anHi v0 = 0 := by
          have hs := hsplit v0; rw [han_v0] at hs
          by_contra hne
          have h1' : 1 ≤ busVal anHi v0 := Nat.pos_of_ne_zero hne
          have h2' : 2 ^ M' * 1 ≤ 2 ^ M' * busVal anHi v0 := Nat.mul_le_mul_left _ h1'
          omega
        have hlo_eq : busVal anLo v0 = anVal := by have := hsplit v0; rw [han_v0, hhi0] at this; omega
        have ha_v0 : busVal aBus v0 = busVal aBus val :=
          busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (ha2 u hu) h3.1]
        have hn_v0 : busVal nBus v0 = busVal nBus val :=
          busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hn u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) h3.1))]
        have hy_v0 : busVal yBus v0 = busVal yBus val :=
          busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) h3.1))]
        obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ⟨⟨by rw [han_v0, ha_v0, hn_v0], hhi0⟩,
          by rw [hlo_eq, hy_v0]; exact ⟨by omega, heq_y, hlt_y⟩⟩
        exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _))]; simp [v0, hu], hv'_sat⟩
      · rintro ⟨v', hv'_eq, hv'_sat⟩
        have hP := (hex v').mpr ⟨v', fun _ _ => rfl, hv'_sat⟩
        have hlo_eq : busVal anLo v' = busVal anBus v' := by have := hsplit v'; rw [hP.1.2] at this; omega
        have hlo_lt : busVal anLo v' < 2 ^ M' := by simpa [hanLoL] using busVal_lt anLo v'
        have ha_eq : busVal aBus v' = busVal aBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (ha2 u hu) h3.1)
        have hn_eq : busVal nBus v' = busVal nBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hn u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) h3.1)))
        have hy_eq : busVal yBus v' = busVal yBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hy u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) h3.1)))
        have hm : busVal anLo v' = busVal aBus val * busVal nBus val := by rw [hlo_eq, ← hP.1.1, ha_eq, hn_eq]
        exact ⟨hm ▸ hlo_lt, by rw [← hm, ← hy_eq]; exact hP.2.2.1, hy_eq ▸ hP.2.2.2⟩
    · have hP1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
      have hP2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
      have ha_eq : busVal aBus v₁ = busVal aBus v₂ := busVal_congr fun u hu => heq u (lt_of_lt_of_le (ha2 u hu) h3.1)
      have hn_eq : busVal nBus v₁ = busVal nBus v₂ := busVal_congr fun u hu => heq u (lt_of_lt_of_le (hn u hu) (le_trans h1.1 (le_trans (Nat.le_add_right _ _) h3.1)))
      have han_eq : busVal anBus v₁ = busVal anBus v₂ := by rw [← hP1.1.1, ← hP2.1.1, ha_eq, hn_eq]
      exact huniq v₁ v₂ (allocBus_eq_of_busVal_eq s3 (2 * M') v₁ v₂ heq han_eq) hsat1 hsat2 i hi
  -- Now compose `s2 → s3` (`aBus = a`) with `s3 → s9`, eliminate `aBus`, and compose with `s → s1`
  have h29 := h3.trans h39 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun u hu => heq u (ha2 u hu)),
        busVal_congr (fun u hu => heq u (lt_of_lt_of_le (hn u hu) (le_trans h1.1 (Nat.le_add_right _ _)))),
        busVal_congr (fun u hu => heq u (lt_of_lt_of_le (hy u hu) (le_trans h1.1 (Nat.le_add_right _ _))))])
  have h19 : ExtendsUniquely s1 s9 (fun val =>
      a * busVal nBus val < 2 ^ M' ∧
      ((a * busVal nBus val : ℕ) : ℤ) + b = ((busVal yBus val ^ j : ℕ) : ℤ) ∧
      busVal yBus val ^ j < 2 ^ M') := by
    rcases h29 with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw, gs, hgs, hind, fun val => ?_, fun v₁ v₂ heq hsat1 hsat2 i hi => ?_⟩
    · constructor
      · intro hcond
        let v0 : ℕ → Bool := fun u => if u < s1.nWires then val u else a.testBit (u - s1.nWires)
        have ha_v0 : busVal aBus v0 = a := busVal_allocBus_testBit s1 M' a ha_lt val
        have hn_v0 : busVal nBus v0 = busVal nBus val := busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hn u hu) h1.1]
        have hy_v0 : busVal yBus v0 = busVal yBus val := busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hy u hu) h1.1]
        obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ⟨ha_v0, by rw [ha_v0, hn_v0, hy_v0]; exact hcond⟩
        exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _))]; simp [v0, hu], hv'_sat⟩
      · rintro ⟨v', hv'_eq, hv'_sat⟩
        have hP := (hex v').mpr ⟨v', fun _ _ => rfl, hv'_sat⟩
        have hn_eq : busVal nBus v' = busVal nBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hn u hu) h1.1)
        have hy_eq : busVal yBus v' = busVal yBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hy u hu) h1.1)
        dsimp only at hP
        rw [hP.1, hn_eq, hy_eq] at hP; exact hP.2
    · have hP1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
      have hP2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
      exact huniq v₁ v₂ (allocBus_eq_of_busVal_eq s1 M' v₁ v₂ heq (by rw [hP1.1, hP2.1])) hsat1 hsat2 i hi
  have h09 := h1.trans h19 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun u hu => heq u (hn u hu)), busVal_congr (fun u hu => heq u (hy u hu))])
  rcases h09 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  change ExtendsUniquely s s9 _
  exact ⟨hw, gs, hgs, hind, fun val => by rw [← hex val]; tauto, huniq⟩

lemma affineFormStage_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧
      ∀ (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j : ℕ)
        (hj1 : 1 ≤ j) (hM2 : 2 ≤ M') (hjM : j ≤ M')
        (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
        (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires),
        let s' := affineFormStage s M' Ymax a b j hj1 hM2 hjM nBus yBus hnL hyL hn hy
        s'.edgeCount ≤ s.edgeCount + C_e * M' ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Cm, Cdm, _, _, hmul⟩ := mulGadget_spec hL
  obtain ⟨Cp, Cdp, _, _, hpow⟩ := exactPowerGadget_spec hL
  refine ⟨Cm + Cp + 60, max Cdm Cdp + 1, by omega, by omega, fun s M' Ymax a b j hj1 hM2 hjM nBus yBus hnL hyL hn hy => ?_⟩
  set B_Δ : ℝ := ((max Cdm Cdp + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
  have hB6 : (6 : ℝ) ≤ B_Δ := by
    have : 0 ≤ ((max Cdm Cdp + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  have hdm : (Cdm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ B_Δ := by
    have hnn : 0 ≤ Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := Real.sqrt_nonneg _
    have hc : (Cdm : ℝ) ≤ ((max Cdm Cdp + 1 : ℕ) : ℝ) := by exact_mod_cast (show Cdm ≤ max Cdm Cdp + 1 by omega)
    dsimp only [B_Δ]; nlinarith
  have hdp : (Cdp : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ B_Δ := by
    have hnn : 0 ≤ Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := Real.sqrt_nonneg _
    have hc : (Cdp : ℝ) ≤ ((max Cdm Cdp + 1 : ℕ) : ℝ) := by exact_mod_cast (show Cdp ≤ max Cdm Cdp + 1 by omega)
    dsimp only [B_Δ]; nlinarith
  unfold affineFormStage; dsimp only
  have h1 := rangeGadget_spec s yBus hy 4 Ymax
  set s1 := rangeGadget s yBus hy 4 Ymax
  set aBus := (s1.allocBus M').1; set s2 := (s1.allocBus M').2
  have haL : aBus.length = M' := allocBus_length M' s1
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  have h3 := clampConstGadget_spec s2 aBus ha2 a
  set s3 := clampConstGadget s2 aBus ha2 a
  set anBus := (s3.allocBus (2 * M')).1; set s4 := (s3.allocBus (2 * M')).2
  have hanL : anBus.length = 2 * M' := allocBus_length (2 * M') s3
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have hs04 : s.nWires ≤ s4.nWires := le_trans h1.1.1 (le_trans (Nat.le_add_right _ _) (le_trans h3.1.1 (Nat.le_add_right _ _)))
  have h5 := hmul s4 aBus nBus anBus (by rw [haL, hnL]) (by rw [haL, hanL])
    (fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans h3.1.1 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hn w hw) hs04) han4
  set s5 := mulGadget s4 aBus nBus anBus _ _ _ _ han4
  have h6 := clampConstGadget_spec s5 (anBus.drop M') (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) h5.1.1) 0
  set s6 := clampConstGadget s5 (anBus.drop M') _ 0
  set wBus := (s6.allocBus M').1; set s7 := (s6.allocBus M').2
  have hwL : wBus.length = M' := allocBus_length M' s6
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  have h8 := affineShiftGadget_spec s7 (anBus.take M') wBus
    (by rw [List.length_take, hanL, Nat.min_eq_left (by omega), hwL])
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) (le_trans h5.1.1 (le_trans h6.1.1 (Nat.le_add_right _ _))))
    hw7 b
  set s8 := affineShiftGadget s7 (anBus.take M') wBus _ _ hw7 b
  have h9 := hpow j hj1 s8 yBus wBus (by rw [hyL]; exact hM2) (by rw [hyL]; exact hjM)
    (by rw [hyL, hwL])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs04 (le_trans h5.1.1 (le_trans h6.1.1 (le_trans (Nat.le_add_right _ _) h8.1.1)))))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) h8.1.1)
  set s9 := exactPowerGadget j hj1 s8 yBus wBus _ _ _ _ _
  change s9.edgeCount ≤ s.edgeCount + (Cm + Cp + 60) * M' ∧ (s9.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ
  constructor
  · have e1 : s1.edgeCount ≤ s.edgeCount + 14 * M' + 8 := by simpa [hyL] using h1.2.1
    have e3 : s3.edgeCount ≤ s1.edgeCount + M' + 1 := by
      have hm := h3.2.1; rw [haL] at hm; exact le_trans hm (by rw [allocBus_edgeCount])
    have e5 : s5.edgeCount ≤ s3.edgeCount + Cm * M' + 30 := by
      have hm := h5.2.1; rw [haL] at hm; exact le_trans hm (by rw [allocBus_edgeCount])
    have e6 : s6.edgeCount ≤ s5.edgeCount + M' + 1 := by
      have hdL : (anBus.drop M').length = M' := by rw [List.length_drop, hanL]; omega
      simpa [hdL] using h6.2.1
    have e8 : s8.edgeCount ≤ s6.edgeCount + 6 * M' + 5 := by
      have htL : (anBus.take M').length = M' := by rw [List.length_take, hanL, Nat.min_eq_left (by omega)]
      have hm := h8.2.1; rw [htL] at hm; exact le_trans hm (by rw [allocBus_edgeCount])
    have e9 : s9.edgeCount ≤ s8.edgeCount + Cp * M' := by simpa [hyL] using h9.2.1
    have hring : (Cm + Cp + 60) * M' = Cm * M' + Cp * M' + 60 * M' := by ring
    omega
  · have a3 : (s3.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 6 := by
      have h12 : s3.maxGateArity ≤ max s.maxGateArity 6 := by
        have := h1.2.2; have h3m := h3.2.2; rw [allocBus_maxGateArity] at h3m; omega
      exact_mod_cast h12
    have a5 : (s5.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
      have hm5 := h5.2.2; rw [haL] at hm5
      have h4m : s4.maxGateArity = s3.maxGateArity := allocBus_maxGateArity (2 * M') s3
      rw [h4m] at hm5
      exact le_trans hm5 (max_le (le_trans a3 (max_le (le_max_left _ _) (le_trans hB6 (le_max_right _ _))))
        (le_trans hdm (le_max_right _ _)))
    have a8 : (s8.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
      have h68 : s8.maxGateArity ≤ max s5.maxGateArity 6 := by
        have := h6.2.2; have h8m := h8.2.2; rw [allocBus_maxGateArity] at h8m; omega
      have h68r : (s8.maxGateArity : ℝ) ≤ max (s5.maxGateArity : ℝ) 6 := by exact_mod_cast h68
      exact le_trans h68r (max_le a5 (le_trans hB6 (le_max_right _ _)))
    have a9 : (s9.maxGateArity : ℝ) ≤
        max (s8.maxGateArity : ℝ) ((Cdp : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
      simpa [hyL] using h9.2.2
    exact le_trans a9 (max_le a8 (le_trans hdp (le_max_right _ _)))

/-- First half of `coordBoxStage`: the 5 range constraints on `(d, m, y)`. -/
noncomputable def coordBoxRanges (s : CircuitState) (Ymax ℓd ℓm ℓy : ℕ)
    (dBus mBus yBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) : CircuitState :=
  let s1 := rangeGadget s dBus hd 2 Ymax
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s dBus hd 2 Ymax).1.1
  let s2 := rangeGadget s1 dBus (fun w hw => lt_of_lt_of_le (hd w hw) hs01) (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 dBus _ _ _).1.1
  let s3 := rangeGadget s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs01 hs12)) 2 Ymax
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 mBus _ _ _).1.1
  let s4 := rangeGadget s3 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs01 (le_trans hs12 hs23)))
    (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  have hs34 : s3.nWires ≤ s4.nWires := (rangeGadget_spec s3 mBus _ _ _).1.1
  rangeGadget s4 yBus (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))
    (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)

lemma coordBoxRanges_nWires_le (s : CircuitState) (Ymax ℓd ℓm ℓy : ℕ)
    (dBus mBus yBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    s.nWires ≤ (coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy).nWires := by
  unfold coordBoxRanges; dsimp only
  have h1 := (rangeGadget_spec s dBus hd 2 Ymax).1.1
  have h2 := (rangeGadget_spec _ dBus (fun w hw => lt_of_lt_of_le (hd w hw) h1) (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)).1.1
  have h3 := (rangeGadget_spec _ mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1 h2)) 2 Ymax).1.1
  have h4 := (rangeGadget_spec _ mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1 (le_trans h2 h3))) (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)).1.1
  have h5 := (rangeGadget_spec _ yBus (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h1 (le_trans h2 (le_trans h3 h4)))) (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)).1.1
  exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))

/-- Second half of `coordBoxStage`: `d * m = y` and `bezoutStage`. -/
noncomputable def coordBoxTail (s5 : CircuitState) (M' Ymax : ℕ)
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd5 : ∀ w ∈ dBus, w < s5.nWires) (hh5 : ∀ w ∈ hBus, w < s5.nWires)
    (hm5 : ∀ w ∈ mBus, w < s5.nWires) (hy5 : ∀ w ∈ yBus, w < s5.nWires)
    (hu5 : ∀ w ∈ uBus, w < s5.nWires) (hv5 : ∀ w ∈ vBus, w < s5.nWires) : CircuitState :=
  let pDM := s5.allocBus (2 * M'); let dmBus := pDM.1; let s6 := pDM.2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  let s7 := mulGadget s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd5 w hw) (Nat.le_add_right _ _))
    (fun w hw => lt_of_lt_of_le (hm5 w hw) (Nat.le_add_right _ _)) hdm6
  have hs67 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 dBus mBus dmBus _ _ _ _ _
  let dmLo := dmBus.take M'; let dmHi := dmBus.drop M'
  have hdmLoL : dmLo.length = yBus.length := by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL]
  let s8 := eqBusGadget s7 dmLo yBus hdmLoL
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) hs67)
    (fun w hw => lt_of_lt_of_le (hy5 w hw) (le_trans (Nat.le_add_right _ _) hs67))
  have hs78 : s7.nWires ≤ s8.nWires := (eqBusGadget_spec s7 dmLo yBus _ _ _).1.1
  let s9 := clampConstGadget s8 dmHi
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans hs67 hs78)) 0
  have hs59 : s5.nWires ≤ s9.nWires := le_trans (Nat.le_add_right _ _) (le_trans hs67 (le_trans hs78 (clampConstGadget_spec s8 dmHi _ 0).1.1))
  bezoutStage s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hh5 w hw) hs59)
    (fun w hw => lt_of_lt_of_le (hu5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hv5 w hw) hs59)

/-- Active coordinate dyadic-box + divisor + Bézout stage (reusable in both Coupled `r`-form
and Goldbach): enforces `2 ≤ d ≤ Ymax`, `2^{ℓ_d} ≤ d < 2^{ℓ_d+1}`, `2 ≤ m ≤ Ymax`,
`2^{ℓ_m} ≤ m < 2^{ℓ_m+1}`, `2^{ℓ_y} ≤ y < 2^{ℓ_y+1}`, `d * m = y`, and bounded Bézout
`1 ≤ h < d, 1 ≤ u < d, v < h, u * h = v * d + 1`. -/
noncomputable def coordBoxStage (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ)
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) : CircuitState :=
  let s5 := coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  have hs05 : s.nWires ≤ s5.nWires := coordBoxRanges_nWires_le s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  coordBoxTail s5 M' Ymax dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) hs05) (fun w hw => lt_of_lt_of_le (hh w hw) hs05)
    (fun w hw => lt_of_lt_of_le (hm w hw) hs05) (fun w hw => lt_of_lt_of_le (hy w hw) hs05)
    (fun w hw => lt_of_lt_of_le (hu w hw) hs05) (fun w hw => lt_of_lt_of_le (hv w hw) hs05)

lemma coordBoxStage_ext (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ) (hM16 : 16 ≤ M')
    (hY2 : 2 ≤ Ymax) (hY_lt : Ymax < 2 ^ M')
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    let s' := coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd hh hm hy hu hv
    StateExtGood s s' ∧
    (∀ w ∈ dBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ hBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ mBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ uBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ vBus, ∃ g ∈ s'.gates, w ∈ g.wires) := by
  unfold coordBoxStage coordBoxRanges coordBoxTail; dsimp only
  have h2lt : 2 < 2 ^ M' := lt_of_le_of_lt hY2 hY_lt
  have h01 := rangeGadget_ext_covers_xs s dBus hd 2 Ymax hY2 (by rw [hdL]; exact h2lt) (by rw [hdL]; exact hY_lt)
  set s1 := rangeGadget s dBus hd 2 Ymax
  have h12 := rangeGadget_ext s1 dBus (fun w hw => lt_of_lt_of_le (hd w hw) h01.1.nw_le) (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  set s2 := rangeGadget s1 dBus _ (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  have h23 := rangeGadget_ext_covers_xs s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h01.1.nw_le h12.nw_le))
    2 Ymax hY2 (by rw [hmL]; exact h2lt) (by rw [hmL]; exact hY_lt)
  set s3 := rangeGadget s2 mBus _ 2 Ymax
  have h34 := rangeGadget_ext s3 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h01.1.nw_le (le_trans h12.nw_le h23.1.nw_le)))
    (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  set s4 := rangeGadget s3 mBus _ (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  have h45 := rangeGadget_ext s4 yBus (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h01.1.nw_le (le_trans h12.nw_le (le_trans h23.1.nw_le h34.nw_le))))
    (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  set s5 := rangeGadget s4 yBus _ (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  have h05 : StateExtGood s s5 := (((h01.1.trans h12).trans h23.1).trans h34).trans h45
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  have h67 := mulGadget_ext (s := s6) dBus mBus dmBus (by rw [hdL]; omega) (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans h05.nw_le (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h05.nw_le (Nat.le_add_right _ _))) hdm6
  set s7 := mulGadget s6 dBus mBus dmBus _ _ _ _ hdm6
  set dmLo := dmBus.take M'; set dmHi := dmBus.drop M'
  have h78 := eqBusGadget_ext_both (s := s7) dmLo yBus (by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL])
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) h67.1.nw_le)
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h05.nw_le (le_trans (Nat.le_add_right _ _) h67.1.nw_le)))
  set s8 := eqBusGadget s7 dmLo yBus _ _ _
  have h89 := clampConstGadget_ext (s := s8) dmHi
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans h67.1.nw_le h78.1.nw_le)) 0 (Nat.two_pow_pos _)
  set s9 := clampConstGadget s8 dmHi _ 0
  have h59 : StateExtGood s5 s9 := ((h67.1.trans h78.1).trans h89.1).of_allocBus_covered (fun u hu => by
    have hu' : u ∈ dmLo ++ dmHi := by rwa [List.take_append_drop]
    rcases List.mem_append.mp hu' with h | h
    · rcases h78.2.1 u h with ⟨g, hg, hgu⟩; exact ⟨g, h89.1.gates_sub g hg, hgu⟩
    · exact h89.2 u h)
  have h09 : StateExtGood s s9 := h05.trans h59
  have h910 := bezoutStage_ext s9 M' Ymax hM16 dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) h09.nw_le) (fun w hw => lt_of_lt_of_le (hh w hw) h09.nw_le)
    (fun w hw => lt_of_lt_of_le (hu w hw) h09.nw_le) (fun w hw => lt_of_lt_of_le (hv w hw) h09.nw_le)
  have h110 : StateExtGood s1 _ := (((h12.trans h23.1).trans h34).trans h45).trans (h59.trans h910.1)
  have h310 : StateExtGood s3 _ := (h34.trans h45).trans (h59.trans h910.1)
  refine ⟨h09.trans h910.1,
    fun w hw => by rcases h01.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h110.gates_sub g hg, hgw⟩,
    h910.2.1,
    fun w hw => by rcases h23.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h310.gates_sub g hg, hgw⟩,
    h910.2.2.1, h910.2.2.2⟩

lemma coordBoxStage_extends (hL : Model.UnconditionalLinnik5)
    (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ) (hM2 : 2 ≤ M')
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    ExtendsUniquely s
      (coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd hh hm hy hu hv)
      (fun val =>
        let d := busVal dBus val; let h := busVal hBus val; let m := busVal mBus val
        let y := busVal yBus val; let u := busVal uBus val; let v := busVal vBus val
        2 ≤ d ∧ d ≤ Ymax ∧ 2 ^ ℓd ≤ d ∧ d < 2 ^ (ℓd + 1) ∧
        2 ≤ m ∧ m ≤ Ymax ∧ 2 ^ ℓm ≤ m ∧ m < 2 ^ (ℓm + 1) ∧
        2 ^ ℓy ≤ y ∧ y < 2 ^ (ℓy + 1) ∧ d * m = y ∧
        1 ≤ h ∧ h ≤ Ymax ∧ h < d ∧ 1 ≤ u ∧ u ≤ Ymax ∧ u < d ∧ v < h ∧ u * h = v * d + 1) := by
  obtain ⟨_, _, _, _, hmul_all⟩ := mulGadget_spec hL
  unfold coordBoxStage coordBoxRanges coordBoxTail; dsimp only
  have h1 := (rangeGadget_spec s dBus hd 2 Ymax).1
  set s1 := rangeGadget s dBus hd 2 Ymax
  have h2 := (rangeGadget_spec s1 dBus (fun w hw => lt_of_lt_of_le (hd w hw) h1.1) (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)).1
  set s2 := rangeGadget s1 dBus _ (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  have h3 := (rangeGadget_spec s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1 h2.1)) 2 Ymax).1
  set s3 := rangeGadget s2 mBus _ 2 Ymax
  have h4 := (rangeGadget_spec s3 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1 (le_trans h2.1 h3.1)))
    (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)).1
  set s4 := rangeGadget s3 mBus _ (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  have h5 := (rangeGadget_spec s4 yBus (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h1.1 (le_trans h2.1 (le_trans h3.1 h4.1))))
    (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)).1
  set s5 := rangeGadget s4 yBus _ (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hd w hw))])
  have h03 := h02.trans h3 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hm w hw))])
  have h04 := h03.trans h4 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hm w hw))])
  have h05 := h04.trans h5 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hy w hw))])
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  have h7 := (hmul_all s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans h05.1 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h05.1 (Nat.le_add_right _ _))) hdm6).1
  set s7 := mulGadget s6 dBus mBus dmBus _ _ _ _ hdm6
  set dmLo := dmBus.take M'; set dmHi := dmBus.drop M'
  have hdmLoL : dmLo.length = yBus.length := by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL]
  have h8 := (eqBusGadget_spec s7 dmLo yBus hdmLoL
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) h7.1)
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h05.1 (le_trans (Nat.le_add_right _ _) h7.1)))).1
  set s8 := eqBusGadget s7 dmLo yBus _ _ _
  have h9 := (clampConstGadget_spec s8 dmHi
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans h7.1 h8.1)) 0).1
  set s9 := clampConstGadget s8 dmHi _ 0
  have h68 := h7.trans h8 (fun v₁ v₂ heq => by
    rw [List.map_congr_left (fun w hw => heq w (hdm6 w (List.mem_of_mem_take hw))),
        List.map_congr_left (fun w hw => heq w (lt_of_lt_of_le (hy w hw) (le_trans h05.1 (Nat.le_add_right _ _))))])
  have h69 := h68.trans h9 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hdm6 w (List.mem_of_mem_drop hw)))])
  have h59 : ExtendsUniquely s5 s9 (fun val => busVal dBus val * busVal mBus val = busVal yBus val) := by
    have hsplit : ∀ v : ℕ → Bool, busVal dmBus v = busVal dmLo v + 2 ^ M' * busVal dmHi v := fun v => by
      have hcat : dmBus = dmLo ++ dmHi := (List.take_append_drop M' dmBus).symm
      rw [hcat, busVal_append, hdmLoL, hyL]
    rcases h69 with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw, gs, hgs, hind, fun val => ?_, fun v₁ v₂ heq hsat1 hsat2 i hi => ?_⟩
    · constructor
      · intro hmulEq
        let yVal := busVal yBus val
        have hyLt : yVal < 2 ^ M' := by simpa [hyL] using busVal_lt yBus val
        have hyLt2 : yVal < 2 ^ (2 * M') := lt_of_lt_of_le hyLt (Nat.pow_le_pow_right (by omega) (by omega))
        let v0 : ℕ → Bool := fun u => if u < s5.nWires then val u else yVal.testBit (u - s5.nWires)
        have hdm_v0 : busVal dmBus v0 = yVal := busVal_allocBus_testBit s5 (2 * M') yVal hyLt2 val
        have hlo_lt : busVal dmLo v0 < 2 ^ M' := by simpa [hdmLoL, hyL] using busVal_lt dmLo v0
        have hhi0 : busVal dmHi v0 = 0 := by
          have hs := hsplit v0; rw [hdm_v0] at hs
          by_contra hne
          have h1' : 1 ≤ busVal dmHi v0 := Nat.pos_of_ne_zero hne
          have h2' : 2 ^ M' * 1 ≤ 2 ^ M' * busVal dmHi v0 := Nat.mul_le_mul_left _ h1'
          omega
        have hlo_eq : busVal dmLo v0 = yVal := by have := hsplit v0; rw [hdm_v0, hhi0] at this; omega
        have hd_v0 : busVal dBus v0 = busVal dBus val := busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hd u hu) h05.1]
        have hm_v0 : busVal mBus v0 = busVal mBus val := busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hm u hu) h05.1]
        have hy_v0 : busVal yBus v0 = yVal := busVal_congr fun u hu => by simp [v0, lt_of_lt_of_le (hy u hu) h05.1]
        have hmapEq : dmLo.map v0 = yBus.map v0 := by
          have hbv : busVal dmLo v0 = busVal yBus v0 := by rw [hlo_eq, hy_v0]
          rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hbv
          have h1' : BTNMath.bitsToNat dmLo.length (fun i : Fin dmLo.length => v0 (dmLo.get i)) =
              BTNMath.bitsToNat dmLo.length (fun i : Fin dmLo.length => v0 (yBus.get (i.cast hdmLoL))) := by
            rw [hbv]; unfold BTNMath.bitsToNat
            refine Finset.sum_bij (fun i _ => i.cast hdmLoL.symm) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨b.cast hdmLoL, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          have hfn := bitsToNat_injective dmLo.length h1'
          exact List.ext_getElem (by simp [hdmLoL]) fun i hi1 _ => by
            have hi : i < dmLo.length := by simpa using hi1
            simpa [List.get_eq_getElem] using congrFun hfn ⟨i, hi⟩
        obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ⟨⟨by rw [hdm_v0, hd_v0, hm_v0, hmulEq], hmapEq⟩, hhi0⟩
        exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _))]; simp [v0, hu], hv'_sat⟩
      · rintro ⟨v', hv'_eq, hv'_sat⟩
        have hP := (hex v').mpr ⟨v', fun _ _ => rfl, hv'_sat⟩
        have hlo_eq : busVal dmLo v' = busVal yBus v' := by unfold busVal; rw [hP.1.2]
        have hdm_eq : busVal dmBus v' = busVal yBus v' := by have := hsplit v'; rw [hlo_eq, hP.2] at this; omega
        have hd_eq : busVal dBus v' = busVal dBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hd u hu) h05.1)
        have hm_eq : busVal mBus v' = busVal mBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hm u hu) h05.1)
        have hy_eq : busVal yBus v' = busVal yBus val := busVal_congr fun u hu => hv'_eq u (lt_of_lt_of_le (hy u hu) h05.1)
        rw [← hd_eq, ← hm_eq, ← hy_eq, ← hdm_eq, hP.1.1]
    · have hP1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
      have hP2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
      have hd_eq : busVal dBus v₁ = busVal dBus v₂ := busVal_congr fun u hu => heq u (lt_of_lt_of_le (hd u hu) h05.1)
      have hm_eq : busVal mBus v₁ = busVal mBus v₂ := busVal_congr fun u hu => heq u (lt_of_lt_of_le (hm u hu) h05.1)
      have hdm_eq : busVal dmBus v₁ = busVal dmBus v₂ := by rw [← hP1.1.1, ← hP2.1.1, hd_eq, hm_eq]
      exact huniq v₁ v₂ (allocBus_eq_of_busVal_eq s5 (2 * M') v₁ v₂ heq hdm_eq) hsat1 hsat2 i hi
  have h09 := h05.trans h59 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hd w hw)), busVal_congr (fun w hw => heq w (hm w hw)),
        busVal_congr (fun w hw => heq w (hy w hw))])
  have h910 := bezoutStage_extends hL s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) h09.1) (fun w hw => lt_of_lt_of_le (hh w hw) h09.1)
    (fun w hw => lt_of_lt_of_le (hu w hw) h09.1) (fun w hw => lt_of_lt_of_le (hv w hw) h09.1)
  have h010 := h09.trans h910 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (hd w hw)), busVal_congr (fun w hw => heq w (hh w hw)),
        busVal_congr (fun w hw => heq w (hu w hw)), busVal_congr (fun w hw => heq w (hv w hw))])
  have hp1 : 1 ≤ 2 ^ (ℓd + 1) := Nat.one_le_pow _ _ (by decide)
  have hp2 : 1 ≤ 2 ^ (ℓm + 1) := Nat.one_le_pow _ _ (by decide)
  have hp3 : 1 ≤ 2 ^ (ℓy + 1) := Nat.one_le_pow _ _ (by decide)
  rcases h010 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; dsimp only
  constructor
  · rintro ⟨hd2, hdY, hld1, hld2, hm2, hmY, hlm1, hlm2, hly1, hly2, hdm, hbz⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hd2, hdY⟩, ⟨hld1, by omega⟩⟩, ⟨hm2, hmY⟩⟩, ⟨hlm1, by omega⟩⟩, ⟨hly1, by omega⟩⟩, hdm⟩, hbz⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨hd2, hdY⟩, ⟨hld1, hld2⟩⟩, ⟨hm2, hmY⟩⟩, ⟨hlm1, hlm2⟩⟩, ⟨hly1, hly2⟩⟩, hdm⟩, hbz⟩
    exact ⟨hd2, hdY, hld1, by omega, hm2, hmY, hlm1, by omega, hly1, by omega, hdm, hbz⟩

private lemma coordBoxRanges_cost (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ)
    (dBus mBus yBus : List ℕ) (hdL : dBus.length = M') (hmL : mBus.length = M') (hyL : yBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    let s5 := coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
    s5.edgeCount ≤ s.edgeCount + 70 * M' + 40 ∧ s5.maxGateArity ≤ max s.maxGateArity 6 := by
  unfold coordBoxRanges; dsimp only
  have h1 := rangeGadget_spec s dBus hd 2 Ymax
  set s1 := rangeGadget s dBus hd 2 Ymax
  have h2 := rangeGadget_spec s1 dBus (fun w hw => lt_of_lt_of_le (hd w hw) h1.1.1) (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  set s2 := rangeGadget s1 dBus _ (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  have h3 := rangeGadget_spec s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1.1 h2.1.1)) 2 Ymax
  set s3 := rangeGadget s2 mBus _ 2 Ymax
  have h4 := rangeGadget_spec s3 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1.1 (le_trans h2.1.1 h3.1.1))) (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  set s4 := rangeGadget s3 mBus _ (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  have h5 := rangeGadget_spec s4 yBus (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans h1.1.1 (le_trans h2.1.1 (le_trans h3.1.1 h4.1.1)))) (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  set s5 := rangeGadget s4 yBus _ (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  change s5.edgeCount ≤ s.edgeCount + 70 * M' + 40 ∧ s5.maxGateArity ≤ max s.maxGateArity 6
  have e1 : s1.edgeCount ≤ s.edgeCount + 14 * M' + 8 := by simpa [hdL] using h1.2.1
  have e2 : s2.edgeCount ≤ s1.edgeCount + 14 * M' + 8 := by simpa [hdL] using h2.2.1
  have e3 : s3.edgeCount ≤ s2.edgeCount + 14 * M' + 8 := by simpa [hmL] using h3.2.1
  have e4 : s4.edgeCount ≤ s3.edgeCount + 14 * M' + 8 := by simpa [hmL] using h4.2.1
  have e5 : s5.edgeCount ≤ s4.edgeCount + 14 * M' + 8 := by simpa [hyL] using h5.2.1
  have a1 := h1.2.2; have a2 := h2.2.2; have a3 := h3.2.2; have a4 := h4.2.2; have a5 := h5.2.2
  exact ⟨by omega, by omega⟩

private lemma coordBoxTail_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (Cm Cdm Cb Cdb : ℕ), 1 ≤ Cm ∧ 1 ≤ Cdm ∧ 1 ≤ Cb ∧ 1 ≤ Cdb ∧
      ∀ (s5 : CircuitState) (M' Ymax : ℕ) (_hM2 : 2 ≤ M')
        (dBus hBus mBus yBus uBus vBus : List ℕ)
        (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
        (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
        (hd5 : ∀ w ∈ dBus, w < s5.nWires) (hh5 : ∀ w ∈ hBus, w < s5.nWires)
        (hm5 : ∀ w ∈ mBus, w < s5.nWires) (hy5 : ∀ w ∈ yBus, w < s5.nWires)
        (hu5 : ∀ w ∈ uBus, w < s5.nWires) (hv5 : ∀ w ∈ vBus, w < s5.nWires),
        let s10 := coordBoxTail s5 M' Ymax dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd5 hh5 hm5 hy5 hu5 hv5
        s10.edgeCount ≤ s5.edgeCount + (Cm + 2 * Cb + 90) * M' + 121 ∧
        (s10.maxGateArity : ℝ) ≤
          max (s5.maxGateArity : ℝ) (((max Cdm Cdb + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Cm, Cdm, hCm1, hCdm1, hmul⟩ := mulGadget_spec hL
  obtain ⟨Cb, Cdb, hCb1, hCdb1, hbez⟩ := bezoutStage_cost hL
  refine ⟨Cm, Cdm, Cb, Cdb, hCm1, hCdm1, hCb1, hCdb1,
    fun s5 M' Ymax _hM2 dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd5 hh5 hm5 hy5 hu5 hv5 => ?_⟩
  set B_Δ : ℝ := ((max Cdm Cdb + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
  have hB2 : (2 : ℝ) ≤ B_Δ := by
    have : 0 ≤ ((max Cdm Cdb + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  have hdm : (Cdm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ B_Δ :=
    add_le_add (mul_le_mul_of_nonneg_right
      (show (Cdm : ℝ) ≤ ((max Cdm Cdb + 1 : ℕ) : ℝ) by exact_mod_cast (show Cdm ≤ max Cdm Cdb + 1 by omega))
      (Real.sqrt_nonneg _)) le_rfl
  have hdb : (Cdb : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ B_Δ :=
    add_le_add (mul_le_mul_of_nonneg_right
      (show (Cdb : ℝ) ≤ ((max Cdm Cdb + 1 : ℕ) : ℝ) by exact_mod_cast (show Cdb ≤ max Cdm Cdb + 1 by omega))
      (Real.sqrt_nonneg _)) le_rfl
  unfold coordBoxTail; dsimp only
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  have h7 := hmul s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd5 w hw) (Nat.le_add_right _ _))
    (fun w hw => lt_of_lt_of_le (hm5 w hw) (Nat.le_add_right _ _)) hdm6
  set s7 := mulGadget s6 dBus mBus dmBus _ _ _ _ hdm6
  have h8 := eqBusGadget_spec s7 (dmBus.take M') yBus (by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL])
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) h7.1.1)
    (fun w hw => lt_of_lt_of_le (hy5 w hw) (le_trans (Nat.le_add_right _ _) h7.1.1))
  set s8 := eqBusGadget s7 (dmBus.take M') yBus _ _ _
  have h9 := clampConstGadget_spec s8 (dmBus.drop M')
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans h7.1.1 h8.1.1)) 0
  set s9 := clampConstGadget s8 (dmBus.drop M') _ 0
  have hs59 : s5.nWires ≤ s9.nWires := le_trans (Nat.le_add_right _ _) (le_trans h7.1.1 (le_trans h8.1.1 h9.1.1))
  have h10 := hbez s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hh5 w hw) hs59)
    (fun w hw => lt_of_lt_of_le (hu5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hv5 w hw) hs59)
  set s10 := bezoutStage s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL _ _ _ _
  change s10.edgeCount ≤ s5.edgeCount + (Cm + 2 * Cb + 90) * M' + 121 ∧ (s10.maxGateArity : ℝ) ≤ max (s5.maxGateArity : ℝ) B_Δ
  constructor
  · have e7 : s7.edgeCount ≤ s5.edgeCount + Cm * M' + 30 := by
      have hm := h7.2.1; rw [hdL] at hm; exact le_trans hm (by rw [allocBus_edgeCount])
    have e8 : s8.edgeCount = s7.edgeCount + 2 * M' := by
      have htL : (dmBus.take M').length = M' := by rw [List.length_take, hdmL, Nat.min_eq_left (by omega)]
      simpa [htL] using h8.2.1
    have e9 : s9.edgeCount ≤ s8.edgeCount + M' + 1 := by
      have hdL' : (dmBus.drop M').length = M' := by rw [List.length_drop, hdmL]; omega
      simpa [hdL'] using h9.2.1
    have hring : (Cm + 2 * Cb + 90) * M' = Cm * M' + (2 * Cb + 60) * M' + 30 * M' := by ring
    exact le_trans h10.1 (by omega)
  · have a7 : (s7.maxGateArity : ℝ) ≤ max (s5.maxGateArity : ℝ) B_Δ := by
      have hm7 := h7.2.2; rw [hdL] at hm7
      have h6m : (s6.maxGateArity : ℝ) = (s5.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity (2 * M') s5
      exact le_trans hm7 (max_le (by rw [h6m]; exact le_max_left _ _) (le_trans hdm (le_max_right _ _)))
    have a9 : (s9.maxGateArity : ℝ) ≤ max (s5.maxGateArity : ℝ) B_Δ := by
      have h79 : s9.maxGateArity ≤ max s7.maxGateArity 2 := by have := h8.2.2; have := h9.2.2; omega
      have h79r : (s9.maxGateArity : ℝ) ≤ max (s7.maxGateArity : ℝ) 2 := by exact_mod_cast h79
      exact le_trans h79r (max_le a7 (le_trans hB2 (le_max_right _ _)))
    exact le_trans h10.2 (max_le a9 (le_trans hdb (le_max_right _ _)))

lemma coordBoxStage_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧
      ∀ (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ) (_hM2 : 2 ≤ M')
        (dBus hBus mBus yBus uBus vBus : List ℕ)
        (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
        (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
        (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
        (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
        (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires),
        let s' := coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd hh hm hy hu hv
        s'.edgeCount ≤ s.edgeCount + C_e * M' ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Cm, Cdm, Cb, Cdb, _, _, _, _, hTail⟩ := coordBoxTail_cost hL
  refine ⟨Cm + 2 * Cb + 250, max Cdm Cdb + 1, by omega, by omega,
    fun s M' Ymax ℓd ℓm ℓy hM2 dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd hh hm hy hu hv => ?_⟩
  set B_Δ : ℝ := ((max Cdm Cdb + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
  have hB6 : (6 : ℝ) ≤ B_Δ := by
    have : 0 ≤ ((max Cdm Cdb + 1 : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  have hr := coordBoxRanges_cost s M' Ymax ℓd ℓm ℓy dBus mBus yBus hdL hmL hyL hd hm hy
  unfold coordBoxStage; dsimp only
  set s5 := coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  have hs05 : s.nWires ≤ s5.nWires := coordBoxRanges_nWires_le s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  have ht := hTail s5 M' Ymax hM2 dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) hs05) (fun w hw => lt_of_lt_of_le (hh w hw) hs05)
    (fun w hw => lt_of_lt_of_le (hm w hw) hs05) (fun w hw => lt_of_lt_of_le (hy w hw) hs05)
    (fun w hw => lt_of_lt_of_le (hu w hw) hs05) (fun w hw => lt_of_lt_of_le (hv w hw) hs05)
  constructor
  · have hring : (Cm + 2 * Cb + 250) * M' = (Cm + 2 * Cb + 90) * M' + 160 * M' := by ring
    exact le_trans ht.1 (by have := hr.1; omega)
  · have ha5r : (s5.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans (show (s5.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 6 by exact_mod_cast hr.2)
        (max_le (le_max_left _ _) (le_trans hB6 (le_max_right _ _)))
    exact le_trans ht.2 (max_le ha5r (le_max_right _ _))

/-- Inactive coordinate stage (`i ∉ I`): clamps `(dBus, hBus, mBus, uBus, vBus)` to `0`. -/
noncomputable def coordInactiveStage (s : CircuitState) (dBus hBus mBus uBus vBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hu : ∀ w ∈ uBus, w < s.nWires)
    (hv : ∀ w ∈ vBus, w < s.nWires) : CircuitState :=
  let s1 := clampConstGadget s dBus hd 0
  have hs01 : s.nWires ≤ s1.nWires := (clampConstGadget_spec s dBus hd 0).1.1
  let s2 := clampConstGadget s1 hBus (fun w hw => lt_of_lt_of_le (hh w hw) hs01) 0
  have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 hBus _ 0).1.1
  let s3 := clampConstGadget s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs01 hs12)) 0
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 mBus _ 0).1.1
  let s4 := clampConstGadget s3 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans hs01 (le_trans hs12 hs23))) 0
  have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 uBus _ 0).1.1
  clampConstGadget s4 vBus (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34)))) 0

lemma coordInactiveStage_ext (s : CircuitState) (dBus hBus mBus uBus vBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hu : ∀ w ∈ uBus, w < s.nWires)
    (hv : ∀ w ∈ vBus, w < s.nWires) :
    let s' := coordInactiveStage s dBus hBus mBus uBus vBus hd hh hm hu hv
    StateExtGood s s' ∧
    (∀ w ∈ dBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧ (∀ w ∈ hBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ mBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧ (∀ w ∈ uBus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ vBus, ∃ g ∈ s'.gates, w ∈ g.wires) := by
  unfold coordInactiveStage; dsimp only
  have h1 := clampConstGadget_ext dBus hd 0 (Nat.two_pow_pos _); set s1 := clampConstGadget s dBus hd 0
  have h2 := clampConstGadget_ext (s := s1) hBus (fun w hw => lt_of_lt_of_le (hh w hw) h1.1.nw_le) 0 (Nat.two_pow_pos _)
  set s2 := clampConstGadget s1 hBus _ 0
  have h3 := clampConstGadget_ext (s := s2) mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1.nw_le h2.1.nw_le)) 0 (Nat.two_pow_pos _)
  set s3 := clampConstGadget s2 mBus _ 0
  have h4 := clampConstGadget_ext (s := s3) uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1.1.nw_le (le_trans h2.1.nw_le h3.1.nw_le))) 0 (Nat.two_pow_pos _)
  set s4 := clampConstGadget s3 uBus _ 0
  have h5 := clampConstGadget_ext (s := s4) vBus (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h1.1.nw_le (le_trans h2.1.nw_le (le_trans h3.1.nw_le h4.1.nw_le)))) 0 (Nat.two_pow_pos _)
  have h15 : StateExtGood s1 _ := ((h2.1.trans h3.1).trans h4.1).trans h5.1
  have h25 : StateExtGood s2 _ := (h3.1.trans h4.1).trans h5.1
  have h35 : StateExtGood s3 _ := h4.1.trans h5.1
  refine ⟨h1.1.trans h15,
    fun w hw => by rcases h1.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h15.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h2.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h25.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h3.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h35.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h4.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h5.1.gates_sub g hg, hgw⟩,
    h5.2⟩

lemma coordInactiveStage_extends (s : CircuitState) (dBus hBus mBus uBus vBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hu : ∀ w ∈ uBus, w < s.nWires)
    (hv : ∀ w ∈ vBus, w < s.nWires) :
    ExtendsUniquely s (coordInactiveStage s dBus hBus mBus uBus vBus hd hh hm hu hv)
      (fun val => busVal dBus val = 0 ∧ busVal hBus val = 0 ∧ busVal mBus val = 0 ∧
        busVal uBus val = 0 ∧ busVal vBus val = 0) := by
  unfold coordInactiveStage; dsimp only
  have h1 := (clampConstGadget_spec s dBus hd 0).1; set s1 := clampConstGadget s dBus hd 0
  have h2 := (clampConstGadget_spec s1 hBus (fun w hw => lt_of_lt_of_le (hh w hw) h1.1) 0).1; set s2 := clampConstGadget s1 hBus _ 0
  have h3 := (clampConstGadget_spec s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1 h2.1)) 0).1; set s3 := clampConstGadget s2 mBus _ 0
  have h4 := (clampConstGadget_spec s3 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1.1 (le_trans h2.1 h3.1))) 0).1; set s4 := clampConstGadget s3 uBus _ 0
  have h5 := (clampConstGadget_spec s4 vBus (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h1.1 (le_trans h2.1 (le_trans h3.1 h4.1)))) 0).1
  have h12 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hh w hw))])
  have h13 := h12.trans h3 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hm w hw))])
  have h14 := h13.trans h4 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hu w hw))])
  have h15 := h14.trans h5 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hv w hw))])
  rcases h15 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  exact ⟨hw, gs, hgs, hind, fun val => by rw [← hex val]; tauto, huniq⟩

lemma coordInactiveStage_cost (s : CircuitState) (M' : ℕ) (dBus hBus mBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hu : ∀ w ∈ uBus, w < s.nWires)
    (hv : ∀ w ∈ vBus, w < s.nWires) :
    let s' := coordInactiveStage s dBus hBus mBus uBus vBus hd hh hm hu hv
    s'.edgeCount ≤ s.edgeCount + 5 * M' + 5 ∧ s'.maxGateArity ≤ max s.maxGateArity 1 := by
  unfold coordInactiveStage; dsimp only
  have h1 := clampConstGadget_spec s dBus hd 0; set s1 := clampConstGadget s dBus hd 0
  have h2 := clampConstGadget_spec s1 hBus (fun w hw => lt_of_lt_of_le (hh w hw) h1.1.1) 0
  set s2 := clampConstGadget s1 hBus _ 0
  have h3 := clampConstGadget_spec s2 mBus (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h1.1.1 h2.1.1)) 0
  set s3 := clampConstGadget s2 mBus _ 0
  have h4 := clampConstGadget_spec s3 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1.1.1 (le_trans h2.1.1 h3.1.1))) 0
  set s4 := clampConstGadget s3 uBus _ 0
  have h5 := clampConstGadget_spec s4 vBus (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h1.1.1 (le_trans h2.1.1 (le_trans h3.1.1 h4.1.1)))) 0
  set s5 := clampConstGadget s4 vBus _ 0
  change s5.edgeCount ≤ s.edgeCount + 5 * M' + 5 ∧ s5.maxGateArity ≤ max s.maxGateArity 1
  have e1 := h1.2.1; have e2 := h2.2.1; have e3 := h3.2.1; have e4 := h4.2.1; have e5 := h5.2.1
  rw [hdL] at e1; rw [hhL] at e2; rw [hmL] at e3; rw [huL] at e4; rw [hvL] at e5
  have a1 := h1.2.2; have a2 := h2.2.2; have a3 := h3.2.2; have a4 := h4.2.2; have a5 := h5.2.2
  exact ⟨by omega, by omega⟩


end PrimeDirichletTM2.TM2.AffineCounting
