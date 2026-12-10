import PrimeDirichletTM2.BTNMath.FFTMul
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersCoreTM2

/-!
# `StateGood` (`AllWiresUsed` + Positive Arity) for FFT Multiplication (`GadgetBuildersFftGood`)

Proves `StateGood` preservation through every stage of Proposition 1 (`fftPadStage`,
`allocDftLayer`, `dftLoopAux`, `twiddleLoopAux`, `pointwiseMulLoopAux`, `fftForwardCore`,
`fftMulInvCore`, `carryChainAux`, `fftCarryCore`, `fftMulGadget`, `mulGadget` for `W ≥ 16`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

lemma stateGood_allocDftLayer {p R wIn wOut ω scale : ℕ} (hR : 1 ≤ R) (hw : 1 ≤ wOut)
    {s : CircuitState} (hs : StateGood s)
    (xBus : ℕ → List ℕ) (hxLen : ∀ j < R, (xBus j).length = wIn)
    (hxBnd : ∀ j < R, ∀ w ∈ xBus j, w < s.nWires) :
    StateGood (allocDftLayer p R wIn wOut ω scale s xBus hxLen hxBnd).2 := by
  unfold allocDftLayer; dsimp only
  set yFlat := (s.allocBus (R * wOut)).1
  set xFlat := (List.range R).flatMap xBus
  refine stateGood_of_extend hs (Nat.le_add_right s.nWires (R * wOut)) rfl ?_ ?_
  · intro w h1 h2
    have hj : w - s.nWires < R * wOut := by change w < s.nWires + R * wOut at h2; omega
    have hmem : w ∈ yFlat := by
      simp only [yFlat, allocBus, List.mem_map, List.mem_range]
      exact ⟨w - s.nWires, hj, by omega⟩
    exact ⟨⟨.dftModEq p R wIn wOut ω scale, xFlat ++ yFlat⟩, List.mem_singleton_self _,
      List.mem_append_right _ hmem⟩
  · intro g hg
    rw [List.mem_singleton] at hg; subst hg
    simp only [List.length_append, allocBus_length]
    have : 1 ≤ R * wOut := Nat.mul_pos hR hw
    omega

lemma stateGood_dftLoopAux {p R_inner wIn wOut ω scale : ℕ} (hR : 1 ≤ R_inner) (hw : 1 ≤ wOut)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState) (hs : StateGood s) :
    ∀ (k : ℕ) (hInLen : ∀ o < k, ∀ i < R_inner, (inBus o i).length = wIn)
      (hInBnd : ∀ o < k, ∀ i < R_inner, ∀ u ∈ inBus o i, u < s.nWires),
      StateGood (dftLoopAux p R_inner wIn wOut ω scale inBus s k hInLen hInBnd).val.2
  | 0, _, _ => hs
  | k + 1, hInLen, hInBnd => by
    unfold dftLoopAux; dsimp only
    exact stateGood_allocDftLayer hR hw
      (stateGood_dftLoopAux hR hw inBus s hs k _ _) _ _ _

lemma stateGood_twiddleLoopAux {p R₁ R₂ w : ℕ} (hw : 1 ≤ w) (twiddle : ℕ → ℕ → ℕ)
    (inBus : ℕ → ℕ → List ℕ) (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState) (hs : StateGood s)
    (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      StateGood (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k hk).val.2
  | 0, _ => hs
  | k + 1, hk => by
    unfold twiddleLoopAux; dsimp only
    exact stateGood_allocDftLayer le_rfl hw
      (stateGood_twiddleLoopAux hw twiddle inBus hInLen s hs hInBnd k (by omega)) _ _ _

lemma stateGood_pointwiseMulLoopAux {p R₁ R₂ w : ℕ} (hw : 1 ≤ w)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (s : CircuitState) (hs : StateGood s)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      StateGood (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k hk).val.2
  | 0, _ => hs
  | k + 1, hk => by
    unfold pointwiseMulLoopAux; dsimp only
    set prev := pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k (by omega)
    have hprev : StateGood prev.val.2 :=
      stateGood_pointwiseMulLoopAux hw aBus bBus haLen hbLen s hs haBnd hbBnd k (by omega)
    refine stateGood_of_extend hprev (Nat.le_add_right prev.val.2.nWires w) rfl ?_ ?_
    · intro u h1 h2
      have hj : u - prev.val.2.nWires < w := by change u < prev.val.2.nWires + w at h2; omega
      have hmem : u ∈ (prev.val.2.allocBus w).1 := by
        simp only [allocBus, List.mem_map, List.mem_range]
        exact ⟨u - prev.val.2.nWires, hj, by omega⟩
      exact ⟨⟨.mulModEq p w, _⟩, List.mem_singleton_self _, List.mem_append_right _ hmem⟩
    · intro g hg
      rw [List.mem_singleton] at hg; subst hg
      simp only [List.length_append, allocBus_length]; omega

private lemma clampZero_sub (t : CircuitState) (bus : List ℕ) (hbus : ∀ u ∈ bus, u < t.nWires) :
    (clampConstGadget t bus hbus 0).nWires = t.nWires ∧
    (∀ g ∈ t.gates, g ∈ (clampConstGadget t bus hbus 0).gates) ∧
    (∀ g ∈ (clampConstGadget t bus hbus 0).gates, g ∈ t.gates ∨ 1 ≤ g.wires.length) ∧
    (∀ u ∈ bus, ∃ g ∈ (clampConstGadget t bus hbus 0).gates, u ∈ g.wires) := by
  unfold clampConstGadget; rw [ite_eq_left (Nat.two_pow_pos bus.length)]
  refine ⟨rfl, fun g hg => List.mem_append_left _ hg, fun g hg => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    exact ⟨⟨.constBit ((0 : ℕ).testBit j), [bus[j]'hj]⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩),
      List.mem_singleton_self _⟩

lemma stateGood_fftPadStage {s : CircuitState} (hs : StateGood s)
    (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateGood (fftPadStage s xs ys zs hW hxy hxz hxs hys hzs).state := by
  unfold fftPadStage; dsimp only
  set W := xs.length; set b := (FFTParams W).b; set K₀ := (FFTParams W).K₀; set D := (FFTParams W).D
  set xPad := (s.allocBus (D * b - W)).1; set s1 := (s.allocBus (D * b - W)).2
  set yPad := (s1.allocBus (D * b - W)).1; set s2 := (s1.allocBus (D * b - W)).2
  set zPad := (s2.allocBus (2 * K₀ * b - 2 * W)).1; set s3 := (s2.allocBus (2 * K₀ * b - 2 * W)).2
  have hx_lt : ∀ u ∈ xPad, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s u hu).2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  set s4 := clampConstGadget s3 xPad hx_lt 0
  have h4 := clampZero_sub s3 xPad hx_lt
  have hs34 : s3.nWires ≤ s4.nWires := le_of_eq h4.1.symm
  have hy_lt : ∀ u ∈ yPad, u < s4.nWires := fun u hu =>
    lt_of_lt_of_le (lt_of_lt_of_le (allocBus_bounds _ s1 u hu).2 (Nat.le_add_right _ _)) hs34
  set s5 := clampConstGadget s4 yPad hy_lt 0
  have h5 := clampZero_sub s4 yPad hy_lt
  have hs45 : s4.nWires ≤ s5.nWires := le_of_eq h5.1.symm
  have hz_lt : ∀ u ∈ zPad, u < s5.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s2 u hu).2 (le_trans hs34 hs45)
  have h6 := clampZero_sub s5 zPad hz_lt
  refine ⟨fun u hu => ?_, fun g hg => ?_⟩
  · have hu3 : u < s.nWires + (D * b - W) + (D * b - W) + (2 * K₀ * b - 2 * W) := by
      rw [h6.1, h5.1, h4.1] at hu; exact hu
    by_cases h0 : u < s.nWires
    · rcases hs.1 u h0 with ⟨g, hg, hgu⟩
      exact ⟨g, h6.2.1 g (h5.2.1 g (h4.2.1 g hg)), hgu⟩
    · by_cases h1 : u < s.nWires + (D * b - W)
      · have hmem : u ∈ xPad := by
          simp only [xPad, allocBus, List.mem_map, List.mem_range]; exact ⟨u - s.nWires, by omega, by omega⟩
        rcases h4.2.2.2 u hmem with ⟨g, hg, hgu⟩
        exact ⟨g, h6.2.1 g (h5.2.1 g hg), hgu⟩
      · by_cases h2 : u < s.nWires + (D * b - W) + (D * b - W)
        · have hmem : u ∈ yPad := by
            simp only [yPad, s1, allocBus, List.mem_map, List.mem_range]
            exact ⟨u - (s.nWires + (D * b - W)), by omega, by omega⟩
          rcases h5.2.2.2 u hmem with ⟨g, hg, hgu⟩
          exact ⟨g, h6.2.1 g hg, hgu⟩
        · have hmem : u ∈ zPad := by
            simp only [zPad, s2, s1, allocBus, List.mem_map, List.mem_range]
            exact ⟨u - (s.nWires + (D * b - W) + (D * b - W)), by omega, by omega⟩
          exact h6.2.2.2 u hmem
  · rcases h6.2.2.1 g hg with hg5 | hp
    · rcases h5.2.2.1 g hg5 with hg4 | hp
      · rcases h4.2.2.1 g hg4 with hg3 | hp
        · exact hs.2 g hg3
        · exact hp
      · exact hp
    · exact hp

private lemma stateGood_runDftLoop {p R_o R_i wIn wOut ω scale : ℕ} (hR : 1 ≤ R_i) (hw : 1 ≤ wOut)
    {s : CircuitState} (hs : StateGood s) (inBus : ℕ → ℕ → List ℕ) (hInLen hInBnd) :
    StateGood (runDftLoop p R_o R_i wIn wOut ω scale s inBus hInLen hInBnd).state := by
  unfold runDftLoop
  have h := stateGood_dftLoopAux (p := p) (wIn := wIn) (ω := ω) (scale := scale) hR hw inBus s hs R_o hInLen hInBnd
  generalize dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd = x at h ⊢
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact h

private lemma stateGood_runTwiddleLoop {p R₁ R₂ w : ℕ} (hw : 1 ≤ w) (twiddle : ℕ → ℕ → ℕ)
    {s : CircuitState} (hs : StateGood s) (inBus : ℕ → ℕ → List ℕ) (hInLen hInBnd) :
    StateGood (runTwiddleLoop p R₁ R₂ w twiddle s inBus hInLen hInBnd).state := by
  unfold runTwiddleLoop; dsimp only
  have h := stateGood_twiddleLoopAux (p := p) hw twiddle inBus hInLen s hs hInBnd (R₁ * R₂) le_rfl
  generalize twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl = x at h ⊢
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact h

private lemma stateGood_runPointwiseMulLoop {p R₁ R₂ w : ℕ} (hw : 1 ≤ w)
    {s : CircuitState} (hs : StateGood s) (aBus bBus : ℕ → ℕ → List ℕ) (haLen hbLen haBnd hbBnd) :
    StateGood (runPointwiseMulLoop p R₁ R₂ w s aBus bBus haLen hbLen haBnd hbBnd).state := by
  unfold runPointwiseMulLoop; dsimp only
  have h := stateGood_pointwiseMulLoopAux (p := p) hw aBus bBus haLen hbLen s hs haBnd hbBnd (R₁ * R₂) le_rfl
  generalize pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl = x at h ⊢
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact h

lemma stateGood_fftForwardCore {p R₁ R₂ D b w : ℕ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hw : 1 ≤ w)
    (ρ : ZMod p) (hR12 : R₁ * R₂ = D) {s : CircuitState} (hs : StateGood s)
    (inFull : List ℕ) (hLen : inFull.length = D * b) (hBnd : ∀ u ∈ inFull, u < s.nWires) :
    StateGood (fftForwardCore p R₁ R₂ D b w ρ hR12 s inFull hLen hBnd).state := by
  unfold fftForwardCore; dsimp only
  exact stateGood_runDftLoop hR₂ hw
    (stateGood_runTwiddleLoop hw _ (stateGood_runDftLoop hR₁ hw hs _ _ _) _ _ _) _ _ _

lemma stateGood_fftMulInvCore {p R₁ R₂ w : ℕ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hw : 1 ≤ w)
    (η D_inv : ZMod p) {s : CircuitState} (hs : StateGood s)
    (xHat yHat : ℕ → ℕ → List ℕ)
    (hxLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (xHat k₁ k₂).length = w)
    (hyLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (yHat k₁ k₂).length = w)
    (hxBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ xHat k₁ k₂, u < s.nWires)
    (hyBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ yHat k₁ k₂, u < s.nWires) :
    StateGood (fftMulInvCore p R₁ R₂ w η D_inv s xHat yHat hxLen hyLen hxBnd hyBnd).state := by
  unfold fftMulInvCore; dsimp only
  exact stateGood_runDftLoop hR₁ hw
    (stateGood_runTwiddleLoop hw _
      (stateGood_runDftLoop hR₂ hw
        (stateGood_runPointwiseMulLoop hw hs xHat yHat hxLen hyLen hxBnd hyBnd) _ _ _) _ _ _) _ _ _

private lemma addGadget_sub (t : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < t.nWires) (hys : ∀ w ∈ ys, w < t.nWires) (hzs : ∀ w ∈ zs, w < t.nWires) :
    (∀ g ∈ t.gates, g ∈ (addGadget t xs ys zs hxy hxz hxs hys hzs).gates) ∧
    (∀ g ∈ (addGadget t xs ys zs hxy hxz hxs hys hzs).gates, g ∈ t.gates ∨ 1 ≤ g.wires.length) ∧
    (∀ u, t.nWires ≤ u → u < (addGadget t xs ys zs hxy hxz hxs hys hzs).nWires →
      ∃ g ∈ (addGadget t xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) ∧
    (∀ u ∈ ys, ∃ g ∈ (addGadget t xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) := by
  unfold addGadget addCarryGadget; dsimp only
  set γ := t.allocWire.1; set s1' := t.allocWire.2
  set cs := (s1'.allocBus (xs.length + 1)).1
  have hcs_len : cs.length = xs.length + 1 := allocBus_length (xs.length + 1) s1'
  refine ⟨fun g hg => List.mem_append_left _ (List.mem_append_left _ hg), fun g hg => ?_, fun u hu1 hu2 => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · rw [List.mem_singleton] at h1b; subst h1b; exact Or.inr (by simp)
    · rcases List.mem_append.mp h2 with h2a | h2b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2a
        rcases h2a with rfl | rfl <;> exact Or.inr (by simp)
      · rcases List.mem_map.mp h2b with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · change u < t.nWires + 1 + (xs.length + 1) at hu2
    by_cases hγu : u = t.nWires
    · exact ⟨⟨.constBit false, [γ]⟩, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
        by simp [γ, allocWire, hγu]⟩
    · have hj : u - (t.nWires + 1) < xs.length + 1 := by omega
      have hidx : cs[u - (t.nWires + 1)]'(by omega) = u := by
        have := allocBus_getElem (xs.length + 1) s1' (u - (t.nWires + 1)) hj
        rw [this]; change t.nWires + 1 + (u - (t.nWires + 1)) = u; omega
      by_cases h0 : u - (t.nWires + 1) = 0
      · refine ⟨⟨.constBit false, [cs[0]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)), ?_⟩
        simp only [List.mem_singleton]; simpa [h0] using hidx.symm
      · have hjW : u - (t.nWires + 1) - 1 < xs.length := by omega
        have hsucc : u - (t.nWires + 1) - 1 + 1 = u - (t.nWires + 1) := by omega
        refine ⟨⟨.fullAdder, [xs[u - (t.nWires + 1) - 1]'hjW, ys[u - (t.nWires + 1) - 1]'(hxy ▸ hjW),
            cs[u - (t.nWires + 1) - 1]'(by omega), zs[u - (t.nWires + 1) - 1]'(hxz ▸ hjW),
            cs[u - (t.nWires + 1) - 1 + 1]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨u - (t.nWires + 1) - 1, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; simpa [hsucc] using hidx.symm
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have hjW : j < xs.length := by omega
    refine ⟨⟨.fullAdder, [xs[j]'hjW, ys[j]'hj, cs[j]'(by omega), zs[j]'(hxz ▸ hjW), cs[j + 1]'(by omega)]⟩,
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), ?_⟩
    simp

lemma carryChainAux_covers_carries (w b : ℕ) (cBus zBus carryBus : ℕ → List ℕ)
    (hcLen : ∀ j, (cBus j).length = w) (hzLen : ∀ j, (zBus j).length = b)
    (hcarLen : ∀ j, (carryBus j).length = w) (s : CircuitState) :
    ∀ (L : ℕ)
      (hcBnd : ∀ j < L, ∀ u ∈ cBus j, u < s.nWires)
      (hzBnd : ∀ j < L, ∀ u ∈ zBus j, u < s.nWires)
      (hcarBnd : ∀ j ≤ L, ∀ u ∈ carryBus j, u < s.nWires),
      (∀ g ∈ s.gates, g ∈ (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val.gates) ∧
      (∀ g ∈ (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val.gates,
        g ∈ s.gates ∨ 1 ≤ g.wires.length) ∧
      (∀ u, s.nWires ≤ u → u < (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val.nWires →
        ∃ g ∈ (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val.gates, u ∈ g.wires) ∧
      (∀ j < L, ∀ u ∈ carryBus j,
        ∃ g ∈ (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val.gates, u ∈ g.wires)
  | 0, _, _, _ => ⟨fun _ h => h, fun _ h => Or.inl h, fun _ h1 h2 => by change _ < s.nWires at h2; omega, fun _ h => by omega⟩
  | L + 1, hcBnd, hzBnd, hcarBnd => by
    unfold carryChainAux; dsimp only
    have hprev := carryChainAux_covers_carries w b cBus zBus carryBus hcLen hzLen hcarLen s L
      (fun j hj => hcBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hzBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hcarBnd j (by omega))
    set prev := carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L
      (fun j hj => hcBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hzBnd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hcarBnd j (by omega))
    set s1 := prev.val; have hs01 : s.nWires ≤ s1.nWires := prev.property
    set pad1 := (s1.allocBus b).1; set s2 := (s1.allocBus b).2
    set pad2 := (s2.allocBus b).1; set s3 := (s2.allocBus b).2
    have hp1_lt : ∀ u ∈ pad1, u < s3.nWires := fun u hu =>
      lt_of_lt_of_le (allocBus_bounds b s1 u hu).2 (Nat.le_add_right _ _)
    have hp2_lt : ∀ u ∈ pad2, u < s3.nWires := fun u hu => (allocBus_bounds b s2 u hu).2
    set s4 := clampConstGadget s3 pad1 hp1_lt 0
    have h4 := clampZero_sub s3 pad1 hp1_lt
    have hs34 : s3.nWires ≤ s4.nWires := le_of_eq h4.1.symm
    have hp2_lt4 : ∀ u ∈ pad2, u < s4.nWires := fun u hu => lt_of_lt_of_le (hp2_lt u hu) hs34
    set s5 := clampConstGadget s4 pad2 hp2_lt4 0
    have h5 := clampZero_sub s4 pad2 hp2_lt4
    have hs45 : s4.nWires ≤ s5.nWires := le_of_eq h5.1.symm
    have hs05 : s.nWires ≤ s5.nWires :=
      le_trans (le_trans (le_trans hs01 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (le_trans hs34 hs45)
    have hL12 : (cBus L ++ pad1).length = (carryBus L ++ pad2).length := by
      simp [pad1, pad2, hcLen, hcarLen, allocBus_length]
    have hL1r : (cBus L ++ pad1).length = (zBus L ++ carryBus (L + 1)).length := by
      simp [pad1, hcLen, hzLen, hcarLen, allocBus_length]; omega
    have hB1 : ∀ u ∈ cBus L ++ pad1, u < s5.nWires := by
      intro u hu; rcases List.mem_append.mp hu with h | h
      · exact lt_of_lt_of_le (hcBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hp1_lt u h) (le_trans hs34 hs45)
    have hB2 : ∀ u ∈ carryBus L ++ pad2, u < s5.nWires := by
      intro u hu; rcases List.mem_append.mp hu with h | h
      · exact lt_of_lt_of_le (hcarBnd L (Nat.le_succ L) u h) hs05
      · exact lt_of_lt_of_le (hp2_lt u h) (le_trans hs34 hs45)
    have hBr : ∀ u ∈ zBus L ++ carryBus (L + 1), u < s5.nWires := by
      intro u hu; rcases List.mem_append.mp hu with h | h
      · exact lt_of_lt_of_le (hzBnd L (Nat.lt_succ_self L) u h) hs05
      · exact lt_of_lt_of_le (hcarBnd (L + 1) le_rfl u h) hs05
    have h6 := addGadget_sub s5 (cBus L ++ pad1) (carryBus L ++ pad2) (zBus L ++ carryBus (L + 1)) hL12 hL1r hB1 hB2 hBr
    refine ⟨fun g hg => h6.1 g (h5.2.1 g (h4.2.1 g (hprev.1 g hg))), fun g hg => ?_, fun u hu1 hu2 => ?_, fun j hj u hu => ?_⟩
    · rcases h6.2.1 g hg with hg5 | hp
      · rcases h5.2.2.1 g hg5 with hg4 | hp
        · rcases h4.2.2.1 g hg4 with hg3 | hp
          · exact hprev.2.1 g hg3
          · exact Or.inr hp
        · exact Or.inr hp
      · exact Or.inr hp
    · by_cases hlt1 : u < s1.nWires
      · rcases hprev.2.2.1 u hu1 hlt1 with ⟨g, hg, hgu⟩
        exact ⟨g, h6.1 g (h5.2.1 g (h4.2.1 g hg)), hgu⟩
      · by_cases hlt5 : u < s5.nWires
        · have hu3 : u < s1.nWires + b + b := by rw [h5.1, h4.1] at hlt5; exact hlt5
          by_cases hlt2 : u < s1.nWires + b
          · have hmem : u ∈ pad1 := by
              simp only [pad1, allocBus, List.mem_map, List.mem_range]; exact ⟨u - s1.nWires, by omega, by omega⟩
            rcases h4.2.2.2 u hmem with ⟨g, hg, hgu⟩
            exact ⟨g, h6.1 g (h5.2.1 g hg), hgu⟩
          · have hmem : u ∈ pad2 := by
              simp only [pad2, s2, allocBus, List.mem_map, List.mem_range]
              exact ⟨u - (s1.nWires + b), by omega, by omega⟩
            rcases h5.2.2.2 u hmem with ⟨g, hg, hgu⟩
            exact ⟨g, h6.1 g hg, hgu⟩
        · exact h6.2.2.1 u (by omega) hu2
    · by_cases hjL : j = L
      · subst hjL
        exact h6.2.2.2 u (List.mem_append_left _ hu)
      · rcases hprev.2.2.2 j (by omega) u hu with ⟨g, hg, hgu⟩
        exact ⟨g, h6.1 g (h5.2.1 g (h4.2.1 g hg)), hgu⟩

lemma stateGood_fftCarryCore {K₀ D R₁ R₂ b w : ℕ} (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D)
    (hR₂pos : 0 < R₂) {s : CircuitState} (hs : StateGood s)
    (cGrid : ℕ → ℕ → List ℕ) (zFull : List ℕ)
    (hcLen : ∀ j₂ < R₂, ∀ j₁ < R₁, (cGrid j₂ j₁).length = w)
    (hcBnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ cGrid j₂ j₁, u < s.nWires)
    (hzLen : zFull.length = 2 * K₀ * b) (hzBnd : ∀ u ∈ zFull, u < s.nWires) :
    StateGood (fftCarryCore K₀ D R₁ R₂ b w h2KD hR12 hR₂pos s cGrid zFull hcLen hcBnd hzLen hzBnd) := by
  unfold fftCarryCore; dsimp only
  set carryFlat := (s.allocBus ((2 * K₀ + 1) * w)).1
  set s1 := (s.allocBus ((2 * K₀ + 1) * w)).2
  let carryBus : ℕ → List ℕ := fun j => (carryFlat.drop (j * w)).take w
  have hcarChunk := yFlat_eq_flatMap_chunks s (2 * K₀ + 1) w
  have hcar0_lt : ∀ u ∈ carryBus 0, u < s1.nWires := fun u hu => (hcarChunk.2.2 0 (by omega) u hu).2
  set s2 := clampConstGadget s1 (carryBus 0) hcar0_lt 0
  have h2 := clampZero_sub s1 (carryBus 0) hcar0_lt
  have hs12 : s1.nWires ≤ s2.nWires := le_of_eq h2.1.symm
  have hcarCL_lt : ∀ u ∈ carryBus (2 * K₀), u < s2.nWires :=
    fun u hu => lt_of_lt_of_le (hcarChunk.2.2 (2 * K₀) (by omega) u hu).2 hs12
  set s3 := clampConstGadget s2 (carryBus (2 * K₀)) hcarCL_lt 0
  have h3 := clampZero_sub s2 (carryBus (2 * K₀)) hcarCL_lt
  have hs23 : s2.nWires ≤ s3.nWires := le_of_eq h3.1.symm
  have hcc := carryChainAux_covers_carries w b
    (fun j => if j < 2 * K₀ then cGrid (j % R₂) (j / R₂) else List.replicate w 0)
    (fun j => if j < 2 * K₀ then (zFull.drop (j * b)).take b else List.replicate b 0)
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
    (fun j => by split_ifs with hj; exact hcarChunk.1 j (by omega); simp)
    s3 (2 * K₀)
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcBnd (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
        ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD)) u hu)
        (le_trans (Nat.le_add_right _ _) (le_trans hs12 hs23)))
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hzBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
        (le_trans (Nat.le_add_right _ _) (le_trans hs12 hs23)))
    (fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcarChunk.2.2 j (by omega) u hu).2 (le_trans hs12 hs23))
  refine ⟨fun u hu => ?_, fun g hg => ?_⟩
  · by_cases hlt0 : u < s.nWires
    · rcases hs.1 u hlt0 with ⟨g, hg, hgu⟩
      exact ⟨g, hcc.1 g (h3.2.1 g (h2.2.1 g hg)), hgu⟩
    · by_cases hlt3 : u < s3.nWires
      · have hu1 : u < s.nWires + (2 * K₀ + 1) * w := by rw [h3.1, h2.1] at hlt3; exact hlt3
        have hw_pos : 0 < w := Nat.pos_of_ne_zero (fun hw0 => by rw [hw0, mul_zero] at hu1; omega)
        set idx := u - s.nWires; set j := idx / w; set r := idx % w
        have hj_lt : j < 2 * K₀ + 1 := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by omega)
        have hr_lt : r < w := Nat.mod_lt idx hw_pos
        have hidx_eq : j * w + r = idx := by rw [mul_comm]; exact Nat.div_add_mod idx w
        have hmem_car : u ∈ carryBus j := by
          have hget : (carryBus j)[r]'(by rw [hcarChunk.1 j hj_lt]; exact hr_lt) = u := by
            simp only [carryBus, List.getElem_take, List.getElem_drop]
            rw [allocBus_getElem ((2 * K₀ + 1) * w) s (j * w + r) (by omega)]; omega
          rw [← hget]; exact List.getElem_mem _
        by_cases hjTop : j = 2 * K₀
        · rw [hjTop] at hmem_car
          rcases h3.2.2.2 u hmem_car with ⟨g, hg, hgu⟩
          exact ⟨g, hcc.1 g hg, hgu⟩
        · have hjLt : j < 2 * K₀ := by omega
          have hmem' : u ∈ (if j ≤ 2 * K₀ then carryBus j else List.replicate w 0) := by
            rw [ite_eq_left (by omega : j ≤ 2 * K₀)]; exact hmem_car
          exact hcc.2.2.2 j hjLt u hmem'
      · exact hcc.2.2.1 u (by omega) hu
  · rcases hcc.2.1 g hg with hg3 | hp
    · rcases h3.2.2.1 g hg3 with hg2 | hp
      · rcases h2.2.2.1 g hg2 with hg1 | hp
        · exact hs.2 g hg1
        · exact hp
      · exact hp
    · exact hp

lemma stateGood_fftMulGadget {s : CircuitState} (hs : StateGood s)
    (xs ys zs : List ℕ) (hW : 16 ≤ xs.length) (F : FFTPrimeData xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateGood (fftMulGadget s xs ys zs hW F hxy hxz hxs hys hzs) := by
  unfold fftMulGadget fftMulPipeline; dsimp only
  have hR₁ : 1 ≤ (FFTParams xs.length).R₁ := FFTParams.R₁_pos xs.length
  have hR₂ : 1 ≤ (FFTParams xs.length).R₂ := FFTParams.R₂_pos xs.length
  have hw : 1 ≤ F.w := by
    have hp2 : 2 ≤ F.p := F.hp.two_le
    unfold FFTPrimeData.w
    exact le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 hp2)
  have hpad := stateGood_fftPadStage hs xs ys zs hW hxy hxz hxs hys hzs
  exact stateGood_fftCarryCore _ _ _
    (stateGood_fftMulInvCore hR₁ hR₂ hw _ F.D_inv
      (stateGood_fftForwardCore hR₁ hR₂ hw F.ρ (FFTParams.R₁_mul_R₂ xs.length)
        (stateGood_fftForwardCore hR₁ hR₂ hw F.ρ (FFTParams.R₁_mul_R₂ xs.length) hpad _ _ _)
        _ _ _)
      _ _ _ _ _ _)
    _ _ _ _ _ _

lemma stateGood_mulGadget_ge16 {s : CircuitState} (hs : StateGood s)
    (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateGood (mulGadget s xs ys zs hxy hxz hxs hys hzs) := by
  unfold mulGadget; rw [dite_eq_left hW]
  exact stateGood_fftMulGadget hs xs ys zs hW (leastFFTPrimeData hW) hxy hxz hxs hys hzs

end PrimeDirichletTM2.TM2.SubexpLeastPrime
