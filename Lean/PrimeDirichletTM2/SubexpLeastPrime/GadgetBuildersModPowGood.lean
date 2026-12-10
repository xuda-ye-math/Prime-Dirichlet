import PrimeDirichletTM2.BTNMath.ModPowerGadget
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftGood
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftSpec

/-!
# `StateGood` (`AllWiresUsed` + Positive Arity) for Modular Powering (`GadgetBuildersModPowGood`)

Proves `StateExtGood` and `StateGood` preservation through `mulGadget` (for `W ≥ 16`),
`modReduceGadget`, `mulModGadget`, `powerModAux`, and `powerModGadget`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-- Extension invariant between two `CircuitState`s: old gates are preserved, all newly added
gates have arity `≥ 1`, and every newly allocated wire in `[s.nWires, s'.nWires)` is touched. -/
structure StateExtGood (s s' : CircuitState) : Prop where
  nw_le : s.nWires ≤ s'.nWires
  gates_sub : ∀ g ∈ s.gates, g ∈ s'.gates
  pos_new : ∀ g ∈ s'.gates, g ∈ s.gates ∨ 1 ≤ g.wires.length
  cov_new : ∀ u, s.nWires ≤ u → u < s'.nWires → ∃ g ∈ s'.gates, u ∈ g.wires

lemma StateExtGood.trans {s₁ s₂ s₃ : CircuitState}
    (h12 : StateExtGood s₁ s₂) (h23 : StateExtGood s₂ s₃) : StateExtGood s₁ s₃ where
  nw_le := le_trans h12.nw_le h23.nw_le
  gates_sub := fun g hg => h23.gates_sub g (h12.gates_sub g hg)
  pos_new := fun g hg => by
    rcases h23.pos_new g hg with hg2 | hp
    · exact h12.pos_new g hg2
    · exact Or.inr hp
  cov_new := fun u hu1 hu3 => by
    by_cases hlt : u < s₂.nWires
    · rcases h12.cov_new u hu1 hlt with ⟨g, hg, hgu⟩
      exact ⟨g, h23.gates_sub g hg, hgu⟩
    · exact h23.cov_new u (by omega) hu3

lemma StateExtGood.stateGood {s s' : CircuitState} (hs : StateGood s) (hext : StateExtGood s s') :
    StateGood s' := by
  refine ⟨fun u hu => ?_, fun g hg => ?_⟩
  · by_cases hlt : u < s.nWires
    · rcases hs.1 u hlt with ⟨g, hg, hgu⟩
      exact ⟨g, hext.gates_sub g hg, hgu⟩
    · exact hext.cov_new u (by omega) hu
  · rcases hext.pos_new g hg with h1 | h2
    · exact hs.2 g h1
    · exact h2

lemma StateExtGood.of_allocBus_covered {s s' : CircuitState} {W : ℕ}
    (hext : StateExtGood (s.allocBus W).2 s')
    (hcov : ∀ u ∈ (s.allocBus W).1, ∃ g ∈ s'.gates, u ∈ g.wires) :
    StateExtGood s s' where
  nw_le := le_trans (Nat.le_add_right s.nWires W) hext.nw_le
  gates_sub := fun g hg => hext.gates_sub g hg
  pos_new := fun g hg => hext.pos_new g hg
  cov_new := fun u hu1 hu2 => by
    by_cases hlt : u < (s.allocBus W).2.nWires
    · have hmem : u ∈ (s.allocBus W).1 := by
        simp only [allocBus, List.mem_map, List.mem_range]
        exact ⟨u - s.nWires, by change u < s.nWires + W at hlt; omega, by omega⟩
      exact hcov u hmem
    · exact hext.cov_new u (by omega) hu2

private def padAllWires (s : CircuitState) : CircuitState where
  nWires := s.nWires
  gates := (List.range s.nWires).attach.map (fun ⟨w, _⟩ => ⟨.constBit false, [w]⟩)
  hArity := fun g hg => by rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
  hBounds := fun g hg u hu => by
    rcases List.mem_map.mp hg with ⟨⟨w, hw⟩, _, rfl⟩
    rw [List.mem_singleton] at hu; subst hu; exact List.mem_range.mp hw

private lemma stateGood_padAllWires (s : CircuitState) : StateGood (padAllWires s) := by
  refine ⟨fun u hu => ?_, fun g hg => ?_⟩
  · exact ⟨⟨.constBit false, [u]⟩,
      List.mem_map.mpr ⟨⟨u, List.mem_range.mpr hu⟩, List.mem_attach _ _, rfl⟩,
      List.mem_singleton_self _⟩
  · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp

/-! ### `RawState` append-invariance lemmas for `rawFftMul` -/

private lemma rawClampConst_append (n : ℕ) (gs : List RawGate) (xs : List ℕ) (a : ℕ) :
    (rawClampConst (n, gs) xs a).1 = (rawClampConst (n, []) xs a).1 ∧
    (rawClampConst (n, gs) xs a).2 = gs ++ (rawClampConst (n, []) xs a).2 := by
  unfold rawClampConst; split_ifs <;> simp

private lemma rawAdd_append (n : ℕ) (gs : List RawGate) (xs ys zs : List ℕ) :
    (rawAdd (n, gs) xs ys zs).1 = (rawAdd (n, []) xs ys zs).1 ∧
    (rawAdd (n, gs) xs ys zs).2 = gs ++ (rawAdd (n, []) xs ys zs).2 := by
  unfold rawAdd rawAddCarry; simp [List.append_assoc]

private lemma rawDftL1Loop_append (p R₁ R₂ b w ω : ℕ) (inFull : List ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawDftL1Loop p R₁ R₂ b w ω inFull (n, gs) k).1 =
           (rawDftL1Loop p R₁ R₂ b w ω inFull (n, []) k).1 ∧
         (rawDftL1Loop p R₁ R₂ b w ω inFull (n, gs) k).2 =
           gs ++ (rawDftL1Loop p R₁ R₂ b w ω inFull (n, []) k).2
  | 0 => ⟨rfl, by simp [rawDftL1Loop]⟩
  | k + 1 => by
    unfold rawDftL1Loop; dsimp only
    rcases rawDftL1Loop_append p R₁ R₂ b w ω inFull n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawTwiddleL2Loop_append (p R₁ R₂ w ρVal baseIn : ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawTwiddleL2Loop p R₁ R₂ w ρVal baseIn (n, gs) k).1 =
           (rawTwiddleL2Loop p R₁ R₂ w ρVal baseIn (n, []) k).1 ∧
         (rawTwiddleL2Loop p R₁ R₂ w ρVal baseIn (n, gs) k).2 =
           gs ++ (rawTwiddleL2Loop p R₁ R₂ w ρVal baseIn (n, []) k).2
  | 0 => ⟨rfl, by simp [rawTwiddleL2Loop]⟩
  | k + 1 => by
    unfold rawTwiddleL2Loop; dsimp only
    rcases rawTwiddleL2Loop_append p R₁ R₂ w ρVal baseIn n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawDftContigLoop_append (p R_i w ω scale baseIn : ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawDftContigLoop p R_i w ω scale baseIn (n, gs) k).1 =
           (rawDftContigLoop p R_i w ω scale baseIn (n, []) k).1 ∧
         (rawDftContigLoop p R_i w ω scale baseIn (n, gs) k).2 =
           gs ++ (rawDftContigLoop p R_i w ω scale baseIn (n, []) k).2
  | 0 => ⟨rfl, by simp [rawDftContigLoop]⟩
  | k + 1 => by
    unfold rawDftContigLoop; dsimp only
    rcases rawDftContigLoop_append p R_i w ω scale baseIn n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawPointwiseMulLoop_append (p w baseX baseY : ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawPointwiseMulLoop p w baseX baseY (n, gs) k).1 =
           (rawPointwiseMulLoop p w baseX baseY (n, []) k).1 ∧
         (rawPointwiseMulLoop p w baseX baseY (n, gs) k).2 =
           gs ++ (rawPointwiseMulLoop p w baseX baseY (n, []) k).2
  | 0 => ⟨rfl, by simp [rawPointwiseMulLoop]⟩
  | k + 1 => by
    unfold rawPointwiseMulLoop; dsimp only
    rcases rawPointwiseMulLoop_append p w baseX baseY n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawTwiddleL5bLoop_append (p R₂ w ηVal baseIn : ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawTwiddleL5bLoop p R₂ w ηVal baseIn (n, gs) k).1 =
           (rawTwiddleL5bLoop p R₂ w ηVal baseIn (n, []) k).1 ∧
         (rawTwiddleL5bLoop p R₂ w ηVal baseIn (n, gs) k).2 =
           gs ++ (rawTwiddleL5bLoop p R₂ w ηVal baseIn (n, []) k).2
  | 0 => ⟨rfl, by simp [rawTwiddleL5bLoop]⟩
  | k + 1 => by
    unfold rawTwiddleL5bLoop; dsimp only
    rcases rawTwiddleL5bLoop_append p R₂ w ηVal baseIn n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawDftL5cLoop_append (p R₁ R₂ w ω scale baseIn : ℕ) (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawDftL5cLoop p R₁ R₂ w ω scale baseIn (n, gs) k).1 =
           (rawDftL5cLoop p R₁ R₂ w ω scale baseIn (n, []) k).1 ∧
         (rawDftL5cLoop p R₁ R₂ w ω scale baseIn (n, gs) k).2 =
           gs ++ (rawDftL5cLoop p R₁ R₂ w ω scale baseIn (n, []) k).2
  | 0 => ⟨rfl, by simp [rawDftL5cLoop]⟩
  | k + 1 => by
    unfold rawDftL5cLoop; dsimp only
    rcases rawDftL5cLoop_append p R₁ R₂ w ω scale baseIn n gs k with ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma rawCarryLoop_append (R₁ R₂ b w baseC baseCar : ℕ) (zFull : List ℕ)
    (n : ℕ) (gs : List RawGate) :
    ∀ k, (rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, gs) k).1 =
           (rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, []) k).1 ∧
         (rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, gs) k).2 =
           gs ++ (rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, []) k).2
  | 0 => ⟨rfl, by simp [rawCarryLoop]⟩
  | k + 1 => by
    unfold rawCarryLoop; dsimp only
    rcases rawCarryLoop_append R₁ R₂ b w baseC baseCar zFull n gs k with ⟨h1, h2⟩
    set r0 := rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, []) k
    have hsplit : rawCarryLoop R₁ R₂ b w baseC baseCar zFull (n, gs) k = (r0.1, gs ++ r0.2) :=
      Prod.ext h1 h2
    rw [hsplit]
    rcases rawClampConst_append (r0.1 + b + b) (gs ++ r0.2) _ 0 with ⟨c1a, c1b⟩
    rcases rawClampConst_append (r0.1 + b + b) r0.2 _ 0 with ⟨c1a', c1b'⟩
    have hc1 : rawClampConst (r0.1 + b + b, gs ++ r0.2) (rangeFrom r0.1 b) 0 =
        ((rawClampConst (r0.1 + b + b, r0.2) (rangeFrom r0.1 b) 0).1,
         gs ++ (rawClampConst (r0.1 + b + b, r0.2) (rangeFrom r0.1 b) 0).2) := by
      apply Prod.ext
      · rw [c1a, c1a']
      · rw [c1b, c1b', List.append_assoc]
    rw [hc1]
    set r1 := rawClampConst (r0.1 + b + b, r0.2) (rangeFrom r0.1 b) 0
    rcases rawClampConst_append r1.1 (gs ++ r1.2) _ 0 with ⟨c2a, c2b⟩
    rcases rawClampConst_append r1.1 r1.2 _ 0 with ⟨c2a', c2b'⟩
    have hc2 : rawClampConst (r1.1, gs ++ r1.2) (rangeFrom (r0.1 + b) b) 0 =
        ((rawClampConst r1 (rangeFrom (r0.1 + b) b) 0).1,
         gs ++ (rawClampConst r1 (rangeFrom (r0.1 + b) b) 0).2) := by
      apply Prod.ext
      · rw [c2a, c2a']
      · rw [c2b, c2b', List.append_assoc]
    rw [hc2]
    set r2 := rawClampConst r1 (rangeFrom (r0.1 + b) b) 0
    rcases rawAdd_append r2.1 (gs ++ r2.2) _ _ _ with ⟨a1, a2⟩
    rcases rawAdd_append r2.1 r2.2 _ _ _ with ⟨a1', a2'⟩
    exact ⟨by rw [a1, a1'], by rw [a2, a2', List.append_assoc]⟩

private lemma rawFftForward_append (p R₁ R₂ b w ρVal : ℕ) (n : ℕ) (gs : List RawGate) (inFull : List ℕ) :
    (rawFftForward p R₁ R₂ b w ρVal (n, gs) inFull).1 =
      (rawFftForward p R₁ R₂ b w ρVal (n, []) inFull).1 ∧
    (rawFftForward p R₁ R₂ b w ρVal (n, gs) inFull).2.1 =
      (rawFftForward p R₁ R₂ b w ρVal (n, []) inFull).2.1 ∧
    (rawFftForward p R₁ R₂ b w ρVal (n, gs) inFull).2.2 =
      gs ++ (rawFftForward p R₁ R₂ b w ρVal (n, []) inFull).2.2 := by
  unfold rawFftForward; dsimp only
  rcases rawDftL1Loop_append p R₁ R₂ b w (natPowMod ρVal R₂ p) inFull n gs R₂ with ⟨h1a, h1b⟩
  set s1 := rawDftL1Loop p R₁ R₂ b w (natPowMod ρVal R₂ p) inFull (n, []) R₂
  have hs1 : rawDftL1Loop p R₁ R₂ b w (natPowMod ρVal R₂ p) inFull (n, gs) R₂ = (s1.1, gs ++ s1.2) :=
    Prod.ext h1a h1b
  rw [hs1]
  rcases rawTwiddleL2Loop_append p R₁ R₂ w ρVal n s1.1 (gs ++ s1.2) (R₁ * R₂) with ⟨h2a, h2b⟩
  rcases rawTwiddleL2Loop_append p R₁ R₂ w ρVal n s1.1 s1.2 (R₁ * R₂) with ⟨h2a', h2b'⟩
  set s2 := rawTwiddleL2Loop p R₁ R₂ w ρVal n s1 (R₁ * R₂)
  have hs2 : rawTwiddleL2Loop p R₁ R₂ w ρVal n (s1.1, gs ++ s1.2) (R₁ * R₂) = (s2.1, gs ++ s2.2) :=
    Prod.ext (h2a.trans h2a'.symm) (by rw [h2b, h2b', List.append_assoc])
  rw [hs2]
  rcases rawDftContigLoop_append p R₂ w (natPowMod ρVal R₁ p) 1 s1.1 s2.1 (gs ++ s2.2) R₁ with ⟨h3a, h3b⟩
  rcases rawDftContigLoop_append p R₂ w (natPowMod ρVal R₁ p) 1 s1.1 s2.1 s2.2 R₁ with ⟨h3a', h3b'⟩
  exact ⟨rfl, h3a.trans h3a'.symm, by rw [h3b, h3b', List.append_assoc]⟩

private lemma rawFftMulInv_append (p R₁ R₂ D w ρVal dInv baseX baseY : ℕ)
    (n : ℕ) (gs : List RawGate) :
    (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, gs)).1 =
      (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, [])).1 ∧
    (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, gs)).2.1 =
      (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, [])).2.1 ∧
    (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, gs)).2.2 =
      gs ++ (rawFftMulInv p R₁ R₂ D w ρVal dInv baseX baseY (n, [])).2.2 := by
  unfold rawFftMulInv; dsimp only
  rcases rawPointwiseMulLoop_append p w baseX baseY n gs (R₁ * R₂) with ⟨h4a, h4b⟩
  set s4 := rawPointwiseMulLoop p w baseX baseY (n, []) (R₁ * R₂)
  have hs4 : rawPointwiseMulLoop p w baseX baseY (n, gs) (R₁ * R₂) = (s4.1, gs ++ s4.2) :=
    Prod.ext h4a h4b
  rw [hs4]
  rcases rawDftContigLoop_append p R₂ w _ 1 n s4.1 (gs ++ s4.2) R₁ with ⟨h5aa, h5ab⟩
  rcases rawDftContigLoop_append p R₂ w _ 1 n s4.1 s4.2 R₁ with ⟨h5aa', h5ab'⟩
  set s5a := rawDftContigLoop p R₂ w (natPowMod (natPowMod ρVal (D - 1) p) R₁ p) 1 n s4 R₁
  have hs5a : rawDftContigLoop p R₂ w (natPowMod (natPowMod ρVal (D - 1) p) R₁ p) 1 n (s4.1, gs ++ s4.2) R₁ =
      (s5a.1, gs ++ s5a.2) := Prod.ext (h5aa.trans h5aa'.symm) (by rw [h5ab, h5ab', List.append_assoc])
  rw [hs5a]
  rcases rawTwiddleL5bLoop_append p R₂ w _ s4.1 s5a.1 (gs ++ s5a.2) (R₁ * R₂) with ⟨h5ba, h5bb⟩
  rcases rawTwiddleL5bLoop_append p R₂ w _ s4.1 s5a.1 s5a.2 (R₁ * R₂) with ⟨h5ba', h5bb'⟩
  set s5b := rawTwiddleL5bLoop p R₂ w (natPowMod ρVal (D - 1) p) s4.1 s5a (R₁ * R₂)
  have hs5b : rawTwiddleL5bLoop p R₂ w (natPowMod ρVal (D - 1) p) s4.1 (s5a.1, gs ++ s5a.2) (R₁ * R₂) =
      (s5b.1, gs ++ s5b.2) := Prod.ext (h5ba.trans h5ba'.symm) (by rw [h5bb, h5bb', List.append_assoc])
  rw [hs5b]
  rcases rawDftL5cLoop_append p R₁ R₂ w _ dInv s5a.1 s5b.1 (gs ++ s5b.2) R₂ with ⟨h5ca, h5cb⟩
  rcases rawDftL5cLoop_append p R₁ R₂ w _ dInv s5a.1 s5b.1 s5b.2 R₂ with ⟨h5ca', h5cb'⟩
  exact ⟨rfl, h5ca.trans h5ca'.symm, by rw [h5cb, h5cb', List.append_assoc]⟩

private lemma rawFftCarry_append (K₀ R₁ R₂ b w baseC : ℕ) (n : ℕ) (gs : List RawGate) (zFull : List ℕ) :
    (rawFftCarry K₀ R₁ R₂ b w baseC (n, gs) zFull).1 =
      (rawFftCarry K₀ R₁ R₂ b w baseC (n, []) zFull).1 ∧
    (rawFftCarry K₀ R₁ R₂ b w baseC (n, gs) zFull).2 =
      gs ++ (rawFftCarry K₀ R₁ R₂ b w baseC (n, []) zFull).2 := by
  unfold rawFftCarry; dsimp only
  rcases rawClampConst_append (n + (2 * K₀ + 1) * w) gs _ 0 with ⟨c1a, c1b⟩
  set r1 := rawClampConst (n + (2 * K₀ + 1) * w, []) (rangeFrom n w) 0
  have hr1 : rawClampConst (n + (2 * K₀ + 1) * w, gs) (rangeFrom n w) 0 = (r1.1, gs ++ r1.2) :=
    Prod.ext c1a c1b
  rw [hr1]
  rcases rawClampConst_append r1.1 (gs ++ r1.2) _ 0 with ⟨c2a, c2b⟩
  rcases rawClampConst_append r1.1 r1.2 _ 0 with ⟨c2a', c2b'⟩
  set r2 := rawClampConst r1 (rangeFrom (n + 2 * K₀ * w) w) 0
  have hr2 : rawClampConst (r1.1, gs ++ r1.2) (rangeFrom (n + 2 * K₀ * w) w) 0 = (r2.1, gs ++ r2.2) :=
    Prod.ext (c2a.trans c2a'.symm) (by rw [c2b, c2b', List.append_assoc])
  rw [hr2]
  rcases rawCarryLoop_append R₁ R₂ b w baseC n zFull r2.1 (gs ++ r2.2) (2 * K₀) with ⟨a1, a2⟩
  rcases rawCarryLoop_append R₁ R₂ b w baseC n zFull r2.1 r2.2 (2 * K₀) with ⟨a1', a2'⟩
  exact ⟨a1.trans a1'.symm, by rw [a2, a2', List.append_assoc]⟩

private lemma rawFftMul_append (n : ℕ) (gs : List RawGate) (xs ys zs : List ℕ) (p ρVal dInv : ℕ) :
    (rawFftMul (n, gs) xs ys zs p ρVal dInv).1 = (rawFftMul (n, []) xs ys zs p ρVal dInv).1 ∧
    (rawFftMul (n, gs) xs ys zs p ρVal dInv).2 = gs ++ (rawFftMul (n, []) xs ys zs p ρVal dInv).2 := by
  unfold rawFftMul; dsimp only
  rcases rawClampConst_append _ gs _ 0 with ⟨c1a, c1b⟩
  set r1 := rawClampConst (_, []) _ 0
  have hr1 : rawClampConst (_, gs) _ 0 = (r1.1, gs ++ r1.2) := Prod.ext c1a c1b
  rw [hr1]
  rcases rawClampConst_append r1.1 (gs ++ r1.2) _ 0 with ⟨c2a, c2b⟩
  rcases rawClampConst_append r1.1 r1.2 _ 0 with ⟨c2a', c2b'⟩
  set r2 := rawClampConst r1 _ 0
  have hr2 : rawClampConst (r1.1, gs ++ r1.2) _ 0 = (r2.1, gs ++ r2.2) :=
    Prod.ext (c2a.trans c2a'.symm) (by rw [c2b, c2b', List.append_assoc])
  rw [hr2]
  rcases rawClampConst_append r2.1 (gs ++ r2.2) _ 0 with ⟨c3a, c3b⟩
  rcases rawClampConst_append r2.1 r2.2 _ 0 with ⟨c3a', c3b'⟩
  set r3 := rawClampConst r2 _ 0
  have hr3 : rawClampConst (r2.1, gs ++ r2.2) _ 0 = (r3.1, gs ++ r3.2) :=
    Prod.ext (c3a.trans c3a'.symm) (by rw [c3b, c3b', List.append_assoc])
  rw [hr3]
  rcases rawFftForward_append p _ _ _ _ ρVal r3.1 (gs ++ r3.2) _ with ⟨f1a, f1b, f1c⟩
  rcases rawFftForward_append p _ _ _ _ ρVal r3.1 r3.2 _ with ⟨f1a', f1b', f1c'⟩
  set fx := rawFftForward p _ _ _ _ ρVal r3 _
  have hfx : rawFftForward p _ _ _ _ ρVal (r3.1, gs ++ r3.2) _ = (fx.1, (fx.2.1, gs ++ fx.2.2)) :=
    Prod.ext (f1a.trans f1a'.symm) (Prod.ext (f1b.trans f1b'.symm) (by rw [f1c, f1c', List.append_assoc]))
  rw [hfx]
  rcases rawFftForward_append p _ _ _ _ ρVal fx.2.1 (gs ++ fx.2.2) _ with ⟨f2a, f2b, f2c⟩
  rcases rawFftForward_append p _ _ _ _ ρVal fx.2.1 fx.2.2 _ with ⟨f2a', f2b', f2c'⟩
  set fy := rawFftForward p _ _ _ _ ρVal fx.2 _
  have hfy : rawFftForward p _ _ _ _ ρVal (fx.2.1, gs ++ fx.2.2) _ = (fy.1, (fy.2.1, gs ++ fy.2.2)) :=
    Prod.ext (f2a.trans f2a'.symm) (Prod.ext (f2b.trans f2b'.symm) (by rw [f2c, f2c', List.append_assoc]))
  rw [hfy]
  rcases rawFftMulInv_append p _ _ _ _ ρVal dInv fx.1 fy.1 fy.2.1 (gs ++ fy.2.2) with ⟨ia, ib, ic⟩
  rcases rawFftMulInv_append p _ _ _ _ ρVal dInv fx.1 fy.1 fy.2.1 fy.2.2 with ⟨ia', ib', ic'⟩
  set inv := rawFftMulInv p _ _ _ _ ρVal dInv fx.1 fy.1 fy.2
  have hinv : rawFftMulInv p _ _ _ _ ρVal dInv fx.1 fy.1 (fy.2.1, gs ++ fy.2.2) =
      (inv.1, (inv.2.1, gs ++ inv.2.2)) :=
    Prod.ext (ia.trans ia'.symm) (Prod.ext (ib.trans ib'.symm) (by rw [ic, ic', List.append_assoc]))
  rw [hinv]
  rcases rawFftCarry_append _ _ _ _ _ inv.1 inv.2.1 (gs ++ inv.2.2) _ with ⟨ca, cb⟩
  rcases rawFftCarry_append _ _ _ _ _ inv.1 inv.2.1 inv.2.2 _ with ⟨ca', cb'⟩
  exact ⟨ca.trans ca'.symm, by rw [cb, cb', List.append_assoc]⟩

private lemma rawDftL1Loop_covers_mem (p R₁ R₂ b w ω : ℕ) (inFull : List ℕ) (s : RawState)
    (j₂ k : ℕ) (hj₂ : j₂ < k) :
    ∃ g ∈ (rawDftL1Loop p R₁ R₂ b w ω inFull s k).2,
      ∀ u ∈ (List.range R₁).flatMap (fun j₁ => (inFull.drop ((j₁ * R₂ + j₂) * b)).take b), u ∈ g.2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold rawDftL1Loop; dsimp only
    by_cases h : j₂ = k
    · subst h
      refine ⟨((8, [p, R₁, b, w, ω, 1]),
          (List.range R₁).flatMap (fun j₁ => (inFull.drop ((j₁ * R₂ + j₂) * b)).take b) ++
            rangeFrom (rawDftL1Loop p R₁ R₂ b w ω inFull s j₂).1 (R₁ * w)),
        List.mem_append_right _ (List.mem_singleton_self _),
        fun u hu => List.mem_append_left _ hu⟩
    · rcases ih (by omega) with ⟨g, hg, hcov⟩
      exact ⟨g, List.mem_append_left _ hg, hcov⟩

lemma mulGadget_ge16_ext {s : CircuitState} (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateExtGood s (mulGadget s xs ys zs hxy hxz hxs hys hzs) ∧
    (∀ u ∈ xs, ∃ g ∈ (mulGadget s xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) := by
  set s' := mulGadget s xs ys zs hxy hxz hxs hys hzs
  set sp := padAllWires s
  set sp' := mulGadget sp xs ys zs hxy hxz hxs hys hzs
  have hsp'_good : StateGood sp' :=
    stateGood_mulGadget_ge16 (stateGood_padAllWires s) xs ys zs hW hxy hxz hxs hys hzs
  have hraw1 := rawFftMul_eq s xs ys zs hW hxy hxz hxs hys hzs
  have hraw2 := rawFftMul_eq sp xs ys zs hW hxy hxz hxs hys hzs
  dsimp only at hraw1 hraw2
  set F := leastFFTPrimeData hW
  have happ1 := rawFftMul_append s.nWires (stateToRaw s).2 xs ys zs F.p F.ρ.val F.D_inv.val
  have happ2 := rawFftMul_append s.nWires (stateToRaw sp).2 xs ys zs F.p F.ρ.val F.D_inv.val
  set newG := (rawFftMul (s.nWires, []) xs ys zs F.p F.ρ.val F.D_inv.val).2
  have hnw_eq : s'.nWires = sp'.nWires := by
    have h1 : (stateToRaw s').1 = (rawFftMul (s.nWires, []) xs ys zs F.p F.ρ.val F.D_inv.val).1 := by
      rw [← hraw1]; exact happ1.1
    have h2 : (stateToRaw sp').1 = (rawFftMul (s.nWires, []) xs ys zs F.p F.ρ.val F.D_inv.val).1 := by
      rw [← hraw2]; exact happ2.1
    exact h1.trans h2.symm
  have hgs1 : (stateToRaw s').2 = (stateToRaw s).2 ++ newG := by rw [← hraw1]; exact happ1.2
  have hgs2 : (stateToRaw sp').2 = (stateToRaw sp).2 ++ newG := by rw [← hraw2]; exact happ2.2
  have hmul_ext := mulGadget_extendsUniquely s xs ys zs hxy hxz hxs hys hzs
  rcases hmul_ext with ⟨hnw_le, gs_add, hgs_add, _, _, _⟩
  refine ⟨⟨hnw_le, fun g hg => by rw [hgs_add]; exact List.mem_append_left _ hg,
    fun g hg => ?_, fun u hu1 hu2 => ?_⟩, fun u hu => ?_⟩
  · rw [hgs_add, List.mem_append] at hg
    rcases hg with hg0 | hgnew
    · exact Or.inl hg0
    · have hmap_add : (stateToRaw s').2 = (stateToRaw s).2 ++ gs_add.map gateSpecToRaw := by
        unfold stateToRaw; dsimp only; rw [hgs_add, List.map_append]
      have hnewG_eq : gs_add.map gateSpecToRaw = newG :=
        List.append_cancel_left (hmap_add.symm.trans hgs1)
      have hg_in_new : gateSpecToRaw g ∈ newG := by rw [← hnewG_eq]; exact List.mem_map.mpr ⟨g, hgnew, rfl⟩
      have hg_in_sp' : gateSpecToRaw g ∈ (stateToRaw sp').2 := by
        rw [hgs2]; exact List.mem_append_right _ hg_in_new
      rcases List.mem_map.mp hg_in_sp' with ⟨gp, hgp, hgp_eq⟩
      have hgp_len : 1 ≤ gp.wires.length := hsp'_good.2 gp hgp
      have hgp_w : gp.wires = g.wires := congrArg Prod.snd hgp_eq
      exact Or.inr (by rw [← hgp_w]; exact hgp_len)
  · rcases hsp'_good.1 u (by omega) with ⟨gp, hgp, hgu⟩
    have hmem : gateSpecToRaw gp ∈ (stateToRaw sp').2 := List.mem_map.mpr ⟨gp, hgp, rfl⟩
    rw [hgs2, List.mem_append] at hmem
    rcases hmem with hsp | hnew
    · rcases List.mem_map.mp hsp with ⟨gp0, hgp0, hgp0_eq⟩
      have hu_lt : u < sp.nWires := sp.hBounds gp0 hgp0 u (by
        have hgp0_w : gp0.wires = gp.wires := congrArg Prod.snd hgp0_eq
        rwa [hgp0_w])
      change u < s.nWires at hu_lt; omega
    · have hmem' : gateSpecToRaw gp ∈ (stateToRaw s').2 := by
        rw [hgs1]; exact List.mem_append_right _ hnew
      rcases List.mem_map.mp hmem' with ⟨g, hg, hg_eq⟩
      exact ⟨g, hg, by have hg_w : g.wires = gp.wires := congrArg Prod.snd hg_eq; rwa [hg_w]⟩
  · rcases List.mem_iff_getElem.mp hu with ⟨idx, hidx, rfl⟩
    let W := xs.length; let P := FFTParams W
    have hb_pos : 1 ≤ P.b := by
      rw [FFTParams.b_def]
      exact le_trans (by decide : 1 ≤ Nat.clog 2 16) (Nat.clog_mono_right 2 hW)
    have hR₁_pos : 1 ≤ P.R₁ := FFTParams.R₁_pos W
    have hR₂_pos : 1 ≤ P.R₂ := FFTParams.R₂_pos W
    have hR12 : P.R₁ * P.R₂ = P.D := FFTParams.R₁_mul_R₂ W
    have hW_le_Db : W ≤ P.D * P.b := by
      have h1 : W ≤ P.K₀ * P.b := by
        have hK : P.K₀ = (W + P.b - 1) / P.b := FFTParams.K₀_def W
        rw [hK]
        have hdiv := Nat.div_add_mod (W + P.b - 1) P.b
        have hmod : (W + P.b - 1) % P.b < P.b := Nat.mod_lt _ hb_pos
        rw [mul_comm] at hdiv; omega
      have h2 : 2 * P.K₀ ≤ P.D := FFTParams.two_mul_K₀_le_D W
      have h3 : P.K₀ * P.b ≤ P.D * P.b := Nat.mul_le_mul_right P.b (by omega)
      omega
    have hidx_Db : idx < P.D * P.b := lt_of_lt_of_le hidx hW_le_Db
    set pos := idx / P.b; set r := idx % P.b
    have hpos_lt : pos < P.D := (Nat.div_lt_iff_lt_mul hb_pos).mpr hidx_Db
    have hr_lt : r < P.b := Nat.mod_lt idx hb_pos
    have hpos_eq : pos * P.b + r = idx := by rw [mul_comm]; exact Nat.div_add_mod idx P.b
    set j₁ := pos / P.R₂; set j₂ := pos % P.R₂
    have hj₁_lt : j₁ < P.R₁ := (Nat.div_lt_iff_lt_mul hR₂_pos).mpr (by rwa [hR12])
    have hj₂_lt : j₂ < P.R₂ := Nat.mod_lt pos hR₂_pos
    have hj_eq : j₁ * P.R₂ + j₂ = pos := by rw [mul_comm]; exact Nat.div_add_mod pos P.R₂
    set xFull := xs ++ rangeFrom s.nWires (P.D * P.b - W)
    have hxFull_len : xFull.length = P.D * P.b := by
      simp only [xFull, List.length_append, rangeFrom, List.length_map, List.length_range]; omega
    have hu_in_slice : xs[idx]'hidx ∈ (xFull.drop ((j₁ * P.R₂ + j₂) * P.b)).take P.b := by
      have hslice_len : ((xFull.drop ((j₁ * P.R₂ + j₂) * P.b)).take P.b).length = P.b := by
        rw [List.length_take, List.length_drop, hxFull_len, hj_eq]
        have hmul_le : pos * P.b + P.b ≤ P.D * P.b := by
          calc pos * P.b + P.b = (pos + 1) * P.b := by ring
            _ ≤ P.D * P.b := Nat.mul_le_mul_right P.b hpos_lt
        omega
      have hget : ((xFull.drop ((j₁ * P.R₂ + j₂) * P.b)).take P.b)[r]'(by rw [hslice_len]; exact hr_lt) =
          xs[idx]'hidx := by
        rw [List.getElem_take, List.getElem_drop]
        simp only [xFull, hj_eq, hpos_eq, List.getElem_append_left hidx]
      rw [← hget]; exact List.getElem_mem _
    have hu_in_flat : xs[idx]'hidx ∈
        (List.range P.R₁).flatMap (fun i => (xFull.drop ((i * P.R₂ + j₂) * P.b)).take P.b) :=
      List.mem_flatMap.mpr ⟨j₁, List.mem_range.mpr hj₁_lt, hu_in_slice⟩
    have hgate_in_raw : ∃ rg ∈ (stateToRaw s').2, xs[idx]'hidx ∈ rg.2 := by
      rw [← hraw1]; unfold rawFftMul; dsimp only
      set r3 := rawClampConst
        (rawClampConst
          (rawClampConst
            ((stateToRaw s).1 + (P.D * P.b - W) + (P.D * P.b - W) + (2 * P.K₀ * P.b - 2 * W), (stateToRaw s).2)
            (rangeFrom (stateToRaw s).1 (P.D * P.b - W)) 0)
          (rangeFrom ((stateToRaw s).1 + (P.D * P.b - W)) (P.D * P.b - W)) 0)
        (rangeFrom ((stateToRaw s).1 + (P.D * P.b - W) + (P.D * P.b - W)) (2 * P.K₀ * P.b - 2 * W)) 0
      rcases rawDftL1Loop_covers_mem F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) (natPowMod F.ρ.val P.R₂ F.p)
          xFull r3 j₂ P.R₂ hj₂_lt with ⟨rg, hrg_l1, hrg_cov⟩
      have hrg_u : xs[idx]'hidx ∈ rg.2 := hrg_cov _ hu_in_flat
      have hrg_fx : rg ∈ (rawFftForward F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) F.ρ.val r3 xFull).2.2 := by
        unfold rawFftForward; dsimp only
        set l1 := rawDftL1Loop F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) (natPowMod F.ρ.val P.R₂ F.p) xFull r3 P.R₂
        have h2 := (rawTwiddleL2Loop_append F.p P.R₁ P.R₂ (Nat.clog 2 F.p) F.ρ.val r3.1 l1.1 l1.2 (P.R₁ * P.R₂)).2
        set l2 := rawTwiddleL2Loop F.p P.R₁ P.R₂ (Nat.clog 2 F.p) F.ρ.val r3.1 l1 (P.R₁ * P.R₂)
        have h3 := (rawDftContigLoop_append F.p P.R₂ (Nat.clog 2 F.p) (natPowMod F.ρ.val P.R₁ F.p) 1 l1.1 l2.1 l2.2 P.R₁).2
        rw [h3]; exact List.mem_append_left _ (by rw [h2]; exact List.mem_append_left _ hrg_l1)
      set fx := rawFftForward F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) F.ρ.val r3 xFull
      set yFull := ys ++ rangeFrom ((stateToRaw s).1 + (P.D * P.b - W)) (P.D * P.b - W)
      set zFull := zs ++ rangeFrom ((stateToRaw s).1 + (P.D * P.b - W) + (P.D * P.b - W)) (2 * P.K₀ * P.b - 2 * W)
      have hrg_fy : rg ∈ (rawFftForward F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) F.ρ.val fx.2 yFull).2.2 := by
        rw [(rawFftForward_append F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) F.ρ.val fx.2.1 fx.2.2 yFull).2.2]
        exact List.mem_append_left _ hrg_fx
      set fy := rawFftForward F.p P.R₁ P.R₂ P.b (Nat.clog 2 F.p) F.ρ.val fx.2 yFull
      have hrg_inv : rg ∈ (rawFftMulInv F.p P.R₁ P.R₂ P.D (Nat.clog 2 F.p) F.ρ.val F.D_inv.val fx.1 fy.1 fy.2).2.2 := by
        rw [(rawFftMulInv_append F.p P.R₁ P.R₂ P.D (Nat.clog 2 F.p) F.ρ.val F.D_inv.val fx.1 fy.1 fy.2.1 fy.2.2).2.2]
        exact List.mem_append_left _ hrg_fy
      set inv := rawFftMulInv F.p P.R₁ P.R₂ P.D (Nat.clog 2 F.p) F.ρ.val F.D_inv.val fx.1 fy.1 fy.2
      have hrg_car : rg ∈ (rawFftCarry P.K₀ P.R₁ P.R₂ P.b (Nat.clog 2 F.p) inv.1 inv.2 zFull).2 := by
        rw [(rawFftCarry_append P.K₀ P.R₁ P.R₂ P.b (Nat.clog 2 F.p) inv.1 inv.2.1 inv.2.2 zFull).2]
        exact List.mem_append_left _ hrg_inv
      exact ⟨rg, hrg_car, hrg_u⟩
    rcases hgate_in_raw with ⟨rg, hrg, hru⟩
    rcases List.mem_map.mp hrg with ⟨g, hg, rfl⟩
    exact ⟨g, hg, hru⟩

lemma clampConstGadget_ext {s : CircuitState} (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires)
    (a : ℕ) (ha : a < 2 ^ xs.length) :
    StateExtGood s (clampConstGadget s xs hxs a) ∧
    (∀ u ∈ xs, ∃ g ∈ (clampConstGadget s xs hxs a).gates, u ∈ g.wires) := by
  unfold clampConstGadget; rw [ite_eq_left ha]
  refine ⟨⟨le_rfl, fun g hg => List.mem_append_left _ hg, fun g hg => ?_,
    fun u h1 h2 => by change u < s.nWires at h2; omega⟩, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    exact ⟨⟨.constBit (a.testBit j), [xs[j]'hj]⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩),
      List.mem_singleton_self _⟩

lemma eqBusGadget_ext {s : CircuitState} (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    StateExtGood s (eqBusGadget s xs ys hlen hxs hys) ∧
    (∀ u ∈ ys, ∃ g ∈ (eqBusGadget s xs ys hlen hxs hys).gates, u ∈ g.wires) := by
  unfold eqBusGadget
  refine ⟨⟨le_rfl, fun g hg => List.mem_append_left _ hg, fun g hg => ?_,
    fun u h1 h2 => by change u < s.nWires at h2; omega⟩, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have hjx : j < xs.length := by omega
    exact ⟨⟨.eq2, [xs[j]'hjx, ys[j]'hj]⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hjx⟩, List.mem_attach _ _, rfl⟩),
      by simp⟩

lemma addGadget_ext {s : CircuitState} (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    StateExtGood s (addGadget s xs ys zs hxy hxz hxs hys hzs) ∧
    (∀ u ∈ xs, ∃ g ∈ (addGadget s xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) ∧
    (∀ u ∈ zs, ∃ g ∈ (addGadget s xs ys zs hxy hxz hxs hys hzs).gates, u ∈ g.wires) := by
  unfold addGadget addCarryGadget; dsimp only
  set γ := s.allocWire.1; set s1' := s.allocWire.2
  set cs := (s1'.allocBus (xs.length + 1)).1
  have hcs_len : cs.length = xs.length + 1 := allocBus_length (xs.length + 1) s1'
  refine ⟨⟨by change s.nWires ≤ s.nWires + 1 + (xs.length + 1); omega,
    fun g hg => List.mem_append_left _ (List.mem_append_left _ hg), fun g hg => ?_,
    fun u hu1 hu2 => ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · rw [List.mem_singleton] at h1b; subst h1b; exact Or.inr (by simp)
    · rcases List.mem_append.mp h2 with h2a | h2b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2a
        rcases h2a with rfl | rfl <;> exact Or.inr (by simp)
      · rcases List.mem_map.mp h2b with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · change u < s.nWires + 1 + (xs.length + 1) at hu2
    by_cases hγu : u = s.nWires
    · exact ⟨⟨.constBit false, [γ]⟩, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
        by simp [γ, allocWire, hγu]⟩
    · have hj : u - (s.nWires + 1) < xs.length + 1 := by omega
      have hidx : cs[u - (s.nWires + 1)]'(by omega) = u := by
        have := allocBus_getElem (xs.length + 1) s1' (u - (s.nWires + 1)) hj
        rw [this]; change s.nWires + 1 + (u - (s.nWires + 1)) = u; omega
      by_cases h0 : u - (s.nWires + 1) = 0
      · refine ⟨⟨.constBit false, [cs[0]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)), ?_⟩
        simp only [List.mem_singleton]; simpa [h0] using hidx.symm
      · have hjW : u - (s.nWires + 1) - 1 < xs.length := by omega
        have hsucc : u - (s.nWires + 1) - 1 + 1 = u - (s.nWires + 1) := by omega
        refine ⟨⟨.fullAdder, [xs[u - (s.nWires + 1) - 1]'hjW, ys[u - (s.nWires + 1) - 1]'(hxy ▸ hjW),
            cs[u - (s.nWires + 1) - 1]'(by omega), zs[u - (s.nWires + 1) - 1]'(hxz ▸ hjW),
            cs[u - (s.nWires + 1) - 1 + 1]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨u - (s.nWires + 1) - 1, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; simpa [hsucc] using hidx.symm
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    refine ⟨⟨.fullAdder, [xs[j]'hj, ys[j]'(hxy ▸ hj), cs[j]'(by omega), zs[j]'(hxz ▸ hj), cs[j + 1]'(by omega)]⟩,
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩)), by simp⟩
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have hjW : j < xs.length := by omega
    refine ⟨⟨.fullAdder, [xs[j]'hjW, ys[j]'(hxy ▸ hjW), cs[j]'(by omega), zs[j]'hj, cs[j + 1]'(by omega)]⟩,
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), by simp⟩

lemma orderGadget_ext {s : CircuitState} (strict : Bool) (xs ys : List ℕ)
    (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    StateExtGood s (orderGadget strict s xs ys hlen hxs hys) ∧
    (∀ u ∈ xs, ∃ g ∈ (orderGadget strict s xs ys hlen hxs hys).gates, u ∈ g.wires) := by
  unfold orderGadget; dsimp only
  set W := xs.length
  set es := (s.allocBus (W + 1)).1; set s1 := (s.allocBus (W + 1)).2
  set ls := (s1.allocBus (W + 1)).1
  have hes_len : es.length = W + 1 := allocBus_length (W + 1) s
  have hls_len : ls.length = W + 1 := allocBus_length (W + 1) s1
  refine ⟨⟨by change s.nWires ≤ s.nWires + (W + 1) + (W + 1); omega,
    fun g hg => List.mem_append_left _ hg, fun g hg => ?_, fun u hu1 hu2 => ?_⟩, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_append.mp h2 with h2a | h2b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2a
        rcases h2a with rfl | rfl | rfl <;> exact Or.inr (by simp)
      · rcases List.mem_map.mp h2b with ⟨_, _, rfl⟩; exact Or.inr (by simp)
  · change u < s.nWires + (W + 1) + (W + 1) at hu2
    by_cases he : u < s.nWires + (W + 1)
    · have hj : u - s.nWires < W + 1 := by omega
      have hidx : es[u - s.nWires]'(by omega) = u := by
        rw [allocBus_getElem (W + 1) s (u - s.nWires) hj]; omega
      by_cases htop : u - s.nWires = W
      · refine ⟨⟨.constBit true, [es[W]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)), ?_⟩
        simp only [List.mem_singleton]; simpa [htop] using hidx.symm
      · have hjW : u - s.nWires < W := by omega
        refine ⟨⟨.orderStep strict,
            [xs[u - s.nWires]'hjW, ys[u - s.nWires]'(hlen ▸ hjW),
             es[u - s.nWires + 1]'(by omega), ls[u - s.nWires + 1]'(by omega),
             es[u - s.nWires]'(by omega), ls[u - s.nWires]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨u - s.nWires, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; left; exact hidx.symm
    · have hj : u - (s.nWires + (W + 1)) < W + 1 := by omega
      have hidx : ls[u - (s.nWires + (W + 1))]'(by omega) = u := by
        have := allocBus_getElem (W + 1) s1 (u - (s.nWires + (W + 1))) hj
        rw [this]; change s.nWires + (W + 1) + (u - (s.nWires + (W + 1))) = u; omega
      by_cases htop : u - (s.nWires + (W + 1)) = W
      · refine ⟨⟨.constBit (!strict), [ls[W]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_⟩
        simp only [List.mem_singleton]; simpa [htop] using hidx.symm
      · have hjW : u - (s.nWires + (W + 1)) < W := by omega
        refine ⟨⟨.orderStep strict,
            [xs[u - (s.nWires + (W + 1))]'hjW, ys[u - (s.nWires + (W + 1))]'(hlen ▸ hjW),
             es[u - (s.nWires + (W + 1)) + 1]'(by omega), ls[u - (s.nWires + (W + 1)) + 1]'(by omega),
             es[u - (s.nWires + (W + 1))]'(by omega), ls[u - (s.nWires + (W + 1))]'(by omega)]⟩,
          List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨u - (s.nWires + (W + 1)), List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩)), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right; right; right; right; exact hidx.symm
  · rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    refine ⟨⟨.orderStep strict,
        [xs[j]'hj, ys[j]'(hlen ▸ hj), es[j + 1]'(by omega), ls[j + 1]'(by omega),
         es[j]'(by omega), ls[j]'(by omega)]⟩,
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩)), by simp⟩

lemma modReduceGadget_ext (N : ℕ) (s : CircuitState) (ys rs : List ℕ)
    (hW : 16 ≤ ys.length) (hN : N < 2 ^ ys.length)
    (hlen : ys.length = rs.length) (hys : ∀ w ∈ ys, w < s.nWires) (hrs : ∀ w ∈ rs, w < s.nWires) :
    StateExtGood s (modReduceGadget N s ys rs hlen hys hrs) ∧
    (∀ u ∈ rs, ∃ g ∈ (modReduceGadget N s ys rs hlen hys hrs).gates, u ∈ g.wires) := by
  unfold modReduceGadget; dsimp only
  set W := ys.length
  set s1 := (s.allocBus W).2; set nBus := (s.allocBus W).1
  have hn_len : nBus.length = W := allocBus_length W s
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have h12 := clampConstGadget_ext nBus hn_lt1 N (by rw [hn_len]; exact hN)
  set s2 := clampConstGadget s1 nBus hn_lt1 N
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  set s3 := (s2.allocBus W).2; set qBus := (s2.allocBus W).1
  have hq_len : qBus.length = W := allocBus_length W s2
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set s4 := (s3.allocBus (2 * W)).2; set qnBus := (s3.allocBus (2 * W)).1
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s3
  have hqn_lt4 : ∀ u ∈ qnBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set s5 := (s4.allocBus W).2; set z1 := (s4.allocBus W).1
  have hz1_len : z1.length = W := allocBus_length W s4
  have hz1_lt5 : ∀ u ∈ z1, u < s5.nWires := fun u hu => (allocBus_bounds W s4 u hu).2
  have h56 := clampConstGadget_ext z1 hz1_lt5 0 (Nat.two_pow_pos _)
  set s6 := clampConstGadget s5 z1 hz1_lt5 0
  have h46 : StateExtGood s4 s6 := h56.1.of_allocBus_covered h56.2
  set s7 := (s6.allocBus W).2; set z2 := (s6.allocBus W).1
  have hz2_len : z2.length = W := allocBus_length W s6
  have hz2_lt7 : ∀ u ∈ z2, u < s7.nWires := fun u hu => (allocBus_bounds W s6 u hu).2
  have h78 := clampConstGadget_ext z2 hz2_lt7 0 (Nat.two_pow_pos _)
  set s8 := clampConstGadget s7 z2 hz2_lt7 0
  have h68 : StateExtGood s6 s8 := h78.1.of_allocBus_covered h78.2
  have hs08 : s.nWires ≤ s8.nWires := le_trans h02.nw_le (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (le_trans h46.nw_le h68.nw_le)))
  have hq8 : ∀ u ∈ qBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hq_lt3 u hu) (le_trans (Nat.le_add_right _ _) (le_trans h46.nw_le h68.nw_le))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hn_lt1 u hu) (le_trans h12.1.nw_le (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans h46.nw_le h68.nw_le))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hqn_lt4 u hu) (le_trans h46.nw_le h68.nw_le)
  have h89 := mulGadget_ge16_ext (s := s8) qBus nBus qnBus (by rw [hq_len]; exact hW)
    (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) h89.1.nw_le
  have hrz9 : ∀ u ∈ rs ++ z1, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hrs u h) (le_trans hs08 h89.1.nw_le)
    · exact lt_of_lt_of_le (hz1_lt5 u h) (le_trans h56.1.nw_le (le_trans h68.nw_le h89.1.nw_le))
  have hyz9 : ∀ u ∈ ys ++ z2, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hys u h) (le_trans hs08 h89.1.nw_le)
    · exact lt_of_lt_of_le (hz2_lt7 u h) (le_trans h78.1.nw_le h89.1.nw_le)
  have h910 := addGadget_ext (s := s9) qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn9 hrz9 hyz9
  set s10 := addGadget s9 qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn9 hrz9 hyz9
  have hrs10 : ∀ u ∈ rs, u < s10.nWires := fun u hu =>
    lt_of_lt_of_le (hrs u hu) (le_trans hs08 (le_trans h89.1.nw_le h910.1.nw_le))
  have hn10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu =>
    lt_of_lt_of_le (hn8 u hu) (le_trans h89.1.nw_le h910.1.nw_le)
  have h1011 := orderGadget_ext (s := s10) true rs nBus (by rw [← hlen, hn_len]) hrs10 hn10
  set s11 := ltGadget s10 rs nBus (by rw [← hlen, hn_len]) hrs10 hn10
  have h411 : StateExtGood s4 s11 := ((h46.trans h68).trans h89.1).trans (h910.1.trans h1011.1)
  have h311 : StateExtGood s3 s11 := h411.of_allocBus_covered (fun u hu => by
    rcases h910.2.1 u hu with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g hg, hgu⟩)
  have h211 : StateExtGood s2 s11 := h311.of_allocBus_covered (fun u hu => by
    rcases h89.2 u hu with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g (h910.1.gates_sub g hg), hgu⟩)
  exact ⟨h02.trans h211, h1011.2⟩

lemma mulModGadget_ext (N : ℕ) (s : CircuitState) (as bs cs : List ℕ)
    (hW : 16 ≤ as.length) (hN : N < 2 ^ as.length)
    (hab : as.length = bs.length) (hac : as.length = cs.length)
    (has : ∀ w ∈ as, w < s.nWires) (hbs : ∀ w ∈ bs, w < s.nWires) (hcs : ∀ w ∈ cs, w < s.nWires) :
    StateExtGood s (mulModGadget N s as bs cs hab hac has hbs hcs) ∧
    (∀ u ∈ cs, ∃ g ∈ (mulModGadget N s as bs cs hab hac has hbs hcs).gates, u ∈ g.wires) := by
  unfold mulModGadget; dsimp only
  set W := as.length
  set s1 := (s.allocBus W).2; set nBus := (s.allocBus W).1
  have hn_len : nBus.length = W := allocBus_length W s
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have h12 := clampConstGadget_ext nBus hn_lt1 N (by rw [hn_len]; exact hN)
  set s2 := clampConstGadget s1 nBus hn_lt1 N
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  set s3 := (s2.allocBus W).2; set qBus := (s2.allocBus W).1
  have hq_len : qBus.length = W := allocBus_length W s2
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set s4 := (s3.allocBus (2 * W)).2; set abBus := (s3.allocBus (2 * W)).1
  have hab_len : abBus.length = 2 * W := allocBus_length (2 * W) s3
  have hab_lt4 : ∀ u ∈ abBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set s5 := (s4.allocBus (2 * W)).2; set qnBus := (s4.allocBus (2 * W)).1
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s4
  have hqn_lt5 : ∀ u ∈ qnBus, u < s5.nWires := fun u hu => (allocBus_bounds (2 * W) s4 u hu).2
  set s6 := (s5.allocBus W).2; set z1 := (s5.allocBus W).1
  have hz1_len : z1.length = W := allocBus_length W s5
  have hz1_lt6 : ∀ u ∈ z1, u < s6.nWires := fun u hu => (allocBus_bounds W s5 u hu).2
  have h67 := clampConstGadget_ext z1 hz1_lt6 0 (Nat.two_pow_pos _)
  set s7 := clampConstGadget s6 z1 hz1_lt6 0
  have h57 : StateExtGood s5 s7 := h67.1.of_allocBus_covered h67.2
  have hs07 : s.nWires ≤ s7.nWires := le_trans h02.nw_le (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h57.nw_le)))
  have has7 : ∀ u ∈ as, u < s7.nWires := fun u hu => lt_of_lt_of_le (has u hu) hs07
  have hbs7 : ∀ u ∈ bs, u < s7.nWires := fun u hu => lt_of_lt_of_le (hbs u hu) hs07
  have hab7 : ∀ u ∈ abBus, u < s7.nWires := fun u hu =>
    lt_of_lt_of_le (hab_lt4 u hu) (le_trans (Nat.le_add_right _ _) h57.nw_le)
  have h78 := mulGadget_ge16_ext (s := s7) as bs abBus hW hab (by rw [hab_len]) has7 hbs7 hab7
  set s8 := mulGadget s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7
  have hq8 : ∀ u ∈ qBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hq_lt3 u hu) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans h57.nw_le h78.1.nw_le)))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hn_lt1 u hu) (le_trans h12.1.nw_le (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans h57.nw_le h78.1.nw_le)))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires := fun u hu =>
    lt_of_lt_of_le (hqn_lt5 u hu) (le_trans h57.nw_le h78.1.nw_le)
  have h89 := mulGadget_ge16_ext (s := s8) qBus nBus qnBus (by rw [hq_len]; exact hW)
    (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) h89.1.nw_le
  have hcz9 : ∀ u ∈ cs ++ z1, u < s9.nWires := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact lt_of_lt_of_le (hcs u h) (le_trans hs07 (le_trans h78.1.nw_le h89.1.nw_le))
    · exact lt_of_lt_of_le (hz1_lt6 u h) (le_trans h67.1.nw_le (le_trans h78.1.nw_le h89.1.nw_le))
  have hab9 : ∀ u ∈ abBus, u < s9.nWires := fun u hu =>
    lt_of_lt_of_le (hab7 u hu) (le_trans h78.1.nw_le h89.1.nw_le)
  have h910 := addGadget_ext (s := s9) qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9
  set s10 := addGadget s9 qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9
  have hcs10 : ∀ u ∈ cs, u < s10.nWires := fun u hu =>
    lt_of_lt_of_le (hcs u hu) (le_trans hs07 (le_trans h78.1.nw_le (le_trans h89.1.nw_le h910.1.nw_le)))
  have hn10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu =>
    lt_of_lt_of_le (hn8 u hu) (le_trans h89.1.nw_le h910.1.nw_le)
  have h1011 := orderGadget_ext (s := s10) true cs nBus (by rw [← hac, hn_len]) hcs10 hn10
  set s11 := ltGadget s10 cs nBus (by rw [← hac, hn_len]) hcs10 hn10
  have h511 : StateExtGood s5 s11 := ((h57.trans h78.1).trans h89.1).trans (h910.1.trans h1011.1)
  have h411 : StateExtGood s4 s11 := h511.of_allocBus_covered (fun u hu => by
    rcases h910.2.1 u hu with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g hg, hgu⟩)
  have h311 : StateExtGood s3 s11 := h411.of_allocBus_covered (fun u hu => by
    rcases h910.2.2 u hu with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g hg, hgu⟩)
  have h211 : StateExtGood s2 s11 := h311.of_allocBus_covered (fun u hu => by
    rcases h89.2 u hu with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g (h910.1.gates_sub g hg), hgu⟩)
  exact ⟨h02.trans h211, h1011.2⟩

lemma powerModAux_ext (N : ℕ) :
    ∀ (j : ℕ) (hj : 1 ≤ j) (s : CircuitState) (rs zs : List ℕ)
      (_hW : 16 ≤ rs.length) (_hN : N < 2 ^ rs.length)
      (hlen : rs.length = zs.length) (hrs : ∀ w ∈ rs, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires),
      StateExtGood s (powerModAux j hj N s rs zs hlen hrs hzs).1 ∧
      (∀ u ∈ zs, ∃ g ∈ (powerModAux j hj N s rs zs hlen hrs hzs).1.gates, u ∈ g.wires) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj s rs zs hW hN hlen hrs hzs
    rw [powerModAux]
    by_cases hj1 : j = 1
    · rw [dite_eq_left hj1]; exact eqBusGadget_ext rs zs hlen hrs hzs
    · rw [dite_eq_right hj1]
      set W := rs.length; set k := j / 2
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < j := Nat.div_lt_self (by omega) (by decide)
      set s1 := (s.allocBus W).2; set tBus := (s.allocBus W).1
      have ht_len : tBus.length = W := allocBus_length W s
      have hrs1 : ∀ u ∈ rs, u < s1.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) (Nat.le_add_right _ _)
      have ht1 : ∀ u ∈ tBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
      have hrec := ih k hk_lt hk1 s1 rs tBus hW hN ht_len.symm hrs1 ht1
      set s2 := (powerModAux k hk1 N s1 rs tBus ht_len.symm hrs1 ht1).1
      have h02 : StateExtGood s s2 := hrec.1.of_allocBus_covered hrec.2
      have ht2 : ∀ u ∈ tBus, u < s2.nWires := fun u hu => lt_of_lt_of_le (ht1 u hu) hrec.1.nw_le
      have hrs2 : ∀ u ∈ rs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hrs1 u hu) hrec.1.nw_le
      have hzs2 : ∀ u ∈ zs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hzs u hu) h02.nw_le
      by_cases hpar : j % 2 = 0
      · rw [dite_eq_left hpar]
        have hmm := mulModGadget_ext N s2 tBus tBus zs
          (by rw [ht_len]; exact hW) (by rw [ht_len]; exact hN) rfl (by rw [ht_len]; exact hlen) ht2 ht2 hzs2
        exact ⟨h02.trans hmm.1, hmm.2⟩
      · rw [dite_eq_right hpar]
        set s3 := (s2.allocBus W).2; set t2Bus := (s2.allocBus W).1
        have ht2_len : t2Bus.length = W := allocBus_length W s2
        have ht3 : ∀ u ∈ tBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (ht2 u hu) (Nat.le_add_right _ _)
        have ht23 : ∀ u ∈ t2Bus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
        have hmm1 := mulModGadget_ext N s3 tBus tBus t2Bus
          (by rw [ht_len]; exact hW) (by rw [ht_len]; exact hN) rfl (by rw [ht_len, ht2_len]) ht3 ht3 ht23
        set s4 := mulModGadget N s3 tBus tBus t2Bus rfl (by rw [ht_len, ht2_len]) ht3 ht3 ht23
        have h24 : StateExtGood s2 s4 := hmm1.1.of_allocBus_covered hmm1.2
        have ht24 : ∀ u ∈ t2Bus, u < s4.nWires := fun u hu => lt_of_lt_of_le (ht23 u hu) hmm1.1.nw_le
        have hrs4 : ∀ u ∈ rs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hrs2 u hu) h24.nw_le
        have hzs4 : ∀ u ∈ zs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hzs2 u hu) h24.nw_le
        have hmm2 := mulModGadget_ext N s4 t2Bus rs zs
          (by rw [ht2_len]; exact hW) (by rw [ht2_len]; exact hN) (by rw [ht2_len])
          (by rw [ht2_len]; exact hlen) ht24 hrs4 hzs4
        exact ⟨(h02.trans h24).trans hmm2.1, hmm2.2⟩

theorem stateGood_powerModGadget {s : CircuitState} (hs : StateGood s)
    (j : ℕ) (hj : 1 ≤ j) (N k : ℕ) (ys : List ℕ)
    (hW : 16 ≤ ys.length) (hN : N < 2 ^ ys.length) (hNpos : 1 ≤ N)
    (hys : ∀ w ∈ ys, w < s.nWires) :
    StateGood (powerModGadget j hj N k s ys hys) := by
  unfold powerModGadget; dsimp only
  set W := ys.length
  set s1 := (s.allocBus W).2; set rBus := (s.allocBus W).1
  have hr_len : rBus.length = W := allocBus_length W s
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) (Nat.le_add_right _ _)
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have h12 := modReduceGadget_ext N s1 ys rBus hW hN hr_len.symm hys1 hr1
  set s2 := modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  set s3 := (s2.allocBus W).2; set zBus := (s2.allocBus W).1
  have hz_len : zBus.length = W := allocBus_length W s2
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (hr1 u hu) (le_trans h12.1.nw_le (Nat.le_add_right _ _))
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  have h34 := powerModAux_ext N j hj s3 rBus zBus
    (by rw [hr_len]; exact hW) (by rw [hr_len]; exact hN) (by rw [hr_len, hz_len]) hr3 hz3
  set s4 := (powerModAux j hj N s3 rBus zBus (by rw [hr_len, hz_len]) hr3 hz3).1
  have h24 : StateExtGood s2 s4 := h34.1.of_allocBus_covered h34.2
  have hz4 : ∀ u ∈ zBus, u < s4.nWires := fun u hu => lt_of_lt_of_le (hz3 u hu) h34.1.nw_le
  have hk_lt : k % N < 2 ^ zBus.length := by
    rw [hz_len]; exact lt_trans (Nat.mod_lt k (by omega)) hN
  have h45 := clampConstGadget_ext zBus hz4 (k % N) hk_lt
  exact ((h02.trans h24).trans h45.1).stateGood hs

end PrimeDirichletTM2.TM2.SubexpLeastPrime
