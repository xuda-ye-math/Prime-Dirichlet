import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersBasicTM2
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftGood

/-!
# FFT Multiplication Grid-Base Characterization & Exact `RawState` Mirror (`GadgetBuildersFftSpec`)

Proves:
1. Contiguous wire-index characterization of every intermediate FFT grid (`dftLoopAux_grid_eq`,
   `twiddleLoopAux_grid_eq`, `pointwiseMulLoopAux_grid_eq`), so each 2D grid is determined by its
   single starting wire index `base : ℕ`.
2. Pure `RawState` mirror `rawFftMul` and exact equality `rawFftMul_eq`:
   for `16 ≤ xs.length` and `F := leastFFTPrimeData hW`,
   `rawFftMul (stateToRaw s) xs ys zs F.p F.ρ.val F.D_inv.val = stateToRaw (mulGadget s xs ys zs ...)`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 2: Contiguous Grid-Base Lemmas & Pure `RawState` FFT Mirror -/

/-- Exact contiguous wire-index layout of `rangeFrom base len`. -/
def rangeFrom (base len : ℕ) : List ℕ :=
  (List.range len).map (fun i => base + i)

lemma rangeFrom_length (base len : ℕ) : (rangeFrom base len).length = len := by
  simp [rangeFrom]

lemma rangeFrom_drop_take (base R w k : ℕ) (hk : k < R) :
    ((rangeFrom base (R * w)).drop (k * w)).take w = rangeFrom (base + k * w) w := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, rangeFrom_length, rangeFrom_length]
    have : k * w + w ≤ R * w := by
      calc k * w + w = (k + 1) * w := by ring
        _ ≤ R * w := Nat.mul_le_mul_right w hk
    omega
  · intro r hr1 hr2
    have hr : r < w := by simpa [rangeFrom_length] using hr2
    have hlt : k * w + r < R * w := by
      calc k * w + r < k * w + w := by omega
        _ = (k + 1) * w := by ring
        _ ≤ R * w := Nat.mul_le_mul_right w hk
    simp only [List.getElem_take, List.getElem_drop, rangeFrom, List.getElem_map, List.getElem_range]
    omega

lemma rangeFrom_flatMap_eq (base R w : ℕ) :
    (List.range R).flatMap (fun j => rangeFrom (base + j * w) w) = rangeFrom base (R * w) := by
  induction R generalizing base with
  | zero => simp [rangeFrom]
  | succ R ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, zero_mul, add_zero]
    have hmap : (List.range R).flatMap (fun x => rangeFrom (base + (x + 1) * w) w) =
        (List.range R).flatMap (fun x => rangeFrom ((base + w) + x * w) w) := by
      apply List.flatMap_congr; intro x _; congr 1; ring
    rw [hmap, ih (base + w)]
    apply List.ext_getElem
    · simp only [List.length_append, rangeFrom_length]; ring
    · intro i hi1 hi2
      by_cases hiw : i < w
      · rw [List.getElem_append_left (by rw [rangeFrom_length]; exact hiw)]
        simp [rangeFrom]
      · rw [List.getElem_append_right (by rw [rangeFrom_length]; omega)]
        simp only [rangeFrom, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        omega

/-- Grid-base characterization of `dftLoopAux`: `nWires` advances by `k * (R_inner * wOut)` and
each output bus `(o, j)` is `rangeFrom (s.nWires + (o * R_inner + j) * wOut) wOut`. -/
lemma dftLoopAux_grid_eq (p R_inner wIn wOut ω scale : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState) :
    ∀ (k : ℕ) (hInLen : ∀ o < k, ∀ i < R_inner, (inBus o i).length = wIn)
      (hInBnd : ∀ o < k, ∀ i < R_inner, ∀ u ∈ inBus o i, u < s.nWires),
      let res := (dftLoopAux p R_inner wIn wOut ω scale inBus s k hInLen hInBnd).val
      res.2.nWires = s.nWires + k * (R_inner * wOut) ∧
      (∀ o < k, ∀ j < R_inner, res.1 o j = rangeFrom (s.nWires + (o * R_inner + j) * wOut) wOut)
  | 0, _, _ => ⟨by simp [dftLoopAux], fun _ h => by omega⟩
  | k + 1, hInLen, hInBnd => by
    have ih := dftLoopAux_grid_eq p R_inner wIn wOut ω scale inBus s k
      (fun o ho => hInLen o (Nat.lt_succ_of_lt ho)) (fun o ho => hInBnd o (Nat.lt_succ_of_lt ho))
    dsimp only [dftLoopAux]
    refine ⟨?_, ?_⟩
    · change (dftLoopAux p R_inner wIn wOut ω scale inBus s k _ _).val.2.nWires + R_inner * wOut = _
      rw [ih.1]; ring
    · intro o ho j hj
      by_cases hok : o = k
      · subst hok; simp only [↓reduceIte, allocDftLayer]
        change ((rangeFrom _ (R_inner * wOut)).drop (j * wOut)).take wOut = _
        rw [rangeFrom_drop_take _ R_inner wOut j hj, ih.1]
        congr 1; ring
      · simp only [ite_eq_right hok]
        exact ih.2 o (by omega) j hj

/-- Grid-base characterization of `twiddleLoopAux`. -/
lemma twiddleLoopAux_grid_eq (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ)
    (inBus : ℕ → ℕ → List ℕ) (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState) (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      let res := (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k hk).val
      res.2.nWires = s.nWires + k * w ∧
      (∀ a < R₁, ∀ b < R₂, a * R₂ + b < k → res.1 a b = rangeFrom (s.nWires + (a * R₂ + b) * w) w)
  | 0, _ => ⟨by simp [twiddleLoopAux], fun _ _ _ _ h => by omega⟩
  | k + 1, hk => by
    have ih := twiddleLoopAux_grid_eq p R₁ R₂ w twiddle inBus hInLen s hInBnd k (by omega)
    dsimp only [twiddleLoopAux]
    have hR₂pos : 0 < R₂ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    refine ⟨?_, ?_⟩
    · change (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k _).val.2.nWires + 1 * w = _
      rw [ih.1]; ring
    · intro a ha b hb hab
      by_cases hcur : a = k / R₂ ∧ b = k % R₂
      · rw [ite_eq_left hcur]
        have hkeq : a * R₂ + b = k := by rcases hcur with ⟨rfl, rfl⟩; rw [mul_comm]; exact Nat.div_add_mod k R₂
        simp only [allocDftLayer]
        change ((rangeFrom _ (1 * w)).drop (0 * w)).take w = _
        rw [rangeFrom_drop_take _ 1 w 0 (by omega), ih.1, hkeq]; congr 1; ring
      · rw [ite_eq_right hcur]
        have hne : a * R₂ + b ≠ k := by
          intro h; apply hcur
          have h1 := congrArg (· / R₂) h; have h2 := congrArg (· % R₂) h
          rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at h1
          rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at h2
          exact ⟨h1, h2⟩
        exact ih.2 a ha b hb (by omega)

/-- Grid-base characterization of `pointwiseMulLoopAux`. -/
lemma pointwiseMulLoopAux_grid_eq (p R₁ R₂ w : ℕ) (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (s : CircuitState)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      let res := (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k hk).val
      res.2.nWires = s.nWires + k * w ∧
      (∀ a < R₁, ∀ b < R₂, a * R₂ + b < k → res.1 a b = rangeFrom (s.nWires + (a * R₂ + b) * w) w)
  | 0, _ => ⟨by simp [pointwiseMulLoopAux], fun _ _ _ _ h => by omega⟩
  | k + 1, hk => by
    have ih := pointwiseMulLoopAux_grid_eq p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k (by omega)
    dsimp only [pointwiseMulLoopAux]
    have hR₂pos : 0 < R₂ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    refine ⟨?_, ?_⟩
    · change (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k _).val.2.nWires + w = _
      rw [ih.1]; ring
    · intro a ha b hb hab
      by_cases hcur : a = k / R₂ ∧ b = k % R₂
      · rw [ite_eq_left hcur]
        have hkeq : a * R₂ + b = k := by rcases hcur with ⟨rfl, rfl⟩; rw [mul_comm]; exact Nat.div_add_mod k R₂
        change rangeFrom (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k _).val.2.nWires w = _
        rw [ih.1, hkeq]
      · rw [ite_eq_right hcur]
        have hne : a * R₂ + b ≠ k := by
          intro h; apply hcur
          have h1 := congrArg (· / R₂) h; have h2 := congrArg (· % R₂) h
          rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at h1
          rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at h2
          exact ⟨h1, h2⟩
        exact ih.2 a ha b hb (by omega)

/-! ### Pure `RawState` Mirrors of the Six FFT Stages -/

/-- Exact `natPowMod` match with `(x ^ e : ZMod p).val` for `x : ZMod p` and `p ≥ 2`. -/
lemma natPowMod_zmod_val {p : ℕ} (hp : 2 ≤ p) (x : ZMod p) (e : ℕ) :
    natPowMod x.val e p = (x ^ e).val := by
  have : NeZero p := ⟨by omega⟩
  rw [natPowMod_eq_pow_mod (by omega)]
  have h1 : ((x.val ^ e % p : ℕ) : ZMod p) = x ^ e := by
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h2
  exact h2

lemma fftPrimeData_inv_eq_pow {W : ℕ} (F : FFTPrimeData W) (hD : 1 ≤ (FFTParams W).D) :
    haveI : Fact F.p.Prime := ⟨F.hp⟩
    F.ρ⁻¹ = F.ρ ^ ((FFTParams W).D - 1) := by
  have : Fact F.p.Prime := ⟨F.hp⟩
  have hpow : F.ρ * F.ρ ^ ((FFTParams W).D - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hD, F.hρ.pow_eq_one]
  exact inv_eq_of_mul_eq_one_right hpow

/-- Stage L1 raw gates: `R₂` DFT gates of size `R₁` reading transposed chunks from `inFull`. -/
def rawDftL1Loop (p R₁ R₂ b w ω₁ : ℕ) (inFull : List ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawDftL1Loop p R₁ R₂ b w ω₁ inFull s k
    let xFlat := (List.range R₁).flatMap (fun j₁ => (inFull.drop ((j₁ * R₂ + k) * b)).take b)
    let yFlat := rangeFrom s1.1 (R₁ * w)
    (s1.1 + R₁ * w, s1.2 ++ [((8, [p, R₁, b, w, ω₁, 1]), xFlat ++ yFlat)])

/-- Stage L2 raw gates: `R₁ * R₂` twiddle gates reading transposed `base1` grid. -/
def rawTwiddleL2Loop (p R₁ R₂ w ρVal base1 : ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawTwiddleL2Loop p R₁ R₂ w ρVal base1 s k
    let k₁ := k / R₂; let j₂ := k % R₂
    let tw := natPowMod ρVal (k₁ * j₂) p
    let xFlat := rangeFrom (base1 + (j₂ * R₁ + k₁) * w) w
    let yFlat := rangeFrom s1.1 w
    (s1.1 + w, s1.2 ++ [((8, [p, 1, w, w, 1, tw]), xFlat ++ yFlat)])

/-- Stage L3 / L5a raw gates: `R₁` DFT gates of size `R₂` reading contiguous blocks from `baseIn`. -/
def rawDftContigLoop (p R₂ w ω scale baseIn : ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawDftContigLoop p R₂ w ω scale baseIn s k
    let xFlat := rangeFrom (baseIn + k * (R₂ * w)) (R₂ * w)
    let yFlat := rangeFrom s1.1 (R₂ * w)
    (s1.1 + R₂ * w, s1.2 ++ [((8, [p, R₂, w, w, ω, scale]), xFlat ++ yFlat)])

/-- Stage L4 raw gates: `R₁ * R₂` pointwise `mulModEq p w` gates on contiguous `baseX, baseY`. -/
def rawPointwiseMulLoop (p w baseX baseY : ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawPointwiseMulLoop p w baseX baseY s k
    let aBus := rangeFrom (baseX + k * w) w
    let bBus := rangeFrom (baseY + k * w) w
    let cBus := rangeFrom s1.1 w
    (s1.1 + w, s1.2 ++ [((7, [p, w]), aBus ++ bBus ++ cBus)])

/-- Stage L5b raw gates: `R₁ * R₂` inverse twiddle gates reading contiguous `base5a`. -/
def rawTwiddleL5bLoop (p R₂ w ηVal base5a : ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawTwiddleL5bLoop p R₂ w ηVal base5a s k
    let k₁ := k / R₂; let j₂ := k % R₂
    let tw := natPowMod ηVal (k₁ * j₂) p
    let xFlat := rangeFrom (base5a + k * w) w
    let yFlat := rangeFrom s1.1 w
    (s1.1 + w, s1.2 ++ [((8, [p, 1, w, w, 1, tw]), xFlat ++ yFlat)])

/-- Stage L5c raw gates: `R₂` inverse DFT gates of size `R₁` reading transposed `base5b`. -/
def rawDftL5cLoop (p R₁ R₂ w η₂ D_inv base5b : ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | k + 1 =>
    let s1 := rawDftL5cLoop p R₁ R₂ w η₂ D_inv base5b s k
    let xFlat := (List.range R₁).flatMap (fun k₁ => rangeFrom (base5b + (k₁ * R₂ + k) * w) w)
    let yFlat := rangeFrom s1.1 (R₁ * w)
    (s1.1 + R₁ * w, s1.2 ++ [((8, [p, R₁, w, w, η₂, D_inv]), xFlat ++ yFlat)])

/-- Stage L6 raw carry-propagation loop. -/
def rawCarryLoop (R₁ R₂ b w base5c carBase : ℕ) (zFull : List ℕ) (s : RawState) : ℕ → RawState
  | 0 => s
  | L + 1 =>
    let s1 := rawCarryLoop R₁ R₂ b w base5c carBase zFull s L
    let pad1 := rangeFrom s1.1 b
    let pad2 := rangeFrom (s1.1 + b) b
    let s3 : RawState := (s1.1 + b + b, s1.2)
    let s4 := rawClampConst s3 pad1 0
    let s5 := rawClampConst s4 pad2 0
    let cBus := rangeFrom (base5c + ((L % R₂) * R₁ + L / R₂) * w) w
    let zBus := (zFull.drop (L * b)).take b
    let carL := rangeFrom (carBase + L * w) w
    let carL1 := rangeFrom (carBase + (L + 1) * w) w
    rawAdd s5 (cBus ++ pad1) (carL ++ pad2) (zBus ++ carL1)

/-- Full raw-state forward Cooley–Tukey NTT returning `(outBase, newState)`. -/
def rawFftForward (p R₁ R₂ b w ρVal : ℕ) (s : RawState) (inFull : List ℕ) : ℕ × RawState :=
  let base1 := s.1
  let ω₁ := natPowMod ρVal R₂ p
  let s1 := rawDftL1Loop p R₁ R₂ b w ω₁ inFull s R₂
  let base2 := s1.1
  let s2 := rawTwiddleL2Loop p R₁ R₂ w ρVal base1 s1 (R₁ * R₂)
  let base3 := s2.1
  let ω₂ := natPowMod ρVal R₁ p
  let s3 := rawDftContigLoop p R₂ w ω₂ 1 base2 s2 R₁
  (base3, s3)

/-- Full raw-state pointwise multiply + inverse Cooley–Tukey NTT returning `(outBase, newState)`. -/
def rawFftMulInv (p R₁ R₂ D w ρVal D_inv baseX baseY : ℕ) (s : RawState) : ℕ × RawState :=
  let ηVal := natPowMod ρVal (D - 1) p
  let base4 := s.1
  let s4 := rawPointwiseMulLoop p w baseX baseY s (R₁ * R₂)
  let base5a := s4.1
  let η₁ := natPowMod ηVal R₁ p
  let s5a := rawDftContigLoop p R₂ w η₁ 1 base4 s4 R₁
  let base5b := s5a.1
  let s5b := rawTwiddleL5bLoop p R₂ w ηVal base5a s5a (R₁ * R₂)
  let base5c := s5b.1
  let η₂ := natPowMod ηVal R₂ p
  let s5c := rawDftL5cLoop p R₁ R₂ w η₂ D_inv base5b s5b R₂
  (base5c, s5c)

/-- Full raw-state carry propagation stage. -/
def rawFftCarry (K₀ R₁ R₂ b w base5c : ℕ) (s : RawState) (zFull : List ℕ) : RawState :=
  let carBase := s.1
  let s1 : RawState := (s.1 + (2 * K₀ + 1) * w, s.2)
  let s2 := rawClampConst s1 (rangeFrom carBase w) 0
  let s3 := rawClampConst s2 (rangeFrom (carBase + 2 * K₀ * w) w) 0
  rawCarryLoop R₁ R₂ b w base5c carBase zFull s3 (2 * K₀)

/-- Exact raw-state mirror of `fftMulGadget` (and `mulGadget` for `16 ≤ xs.length`). -/
def rawFftMul (s : RawState) (xs ys zs : List ℕ) (p ρVal D_inv : ℕ) : RawState :=
  let W := xs.length
  let P := FFTParams W
  let w := Nat.clog 2 p
  let xPad := rangeFrom s.1 (P.D * P.b - W)
  let yPad := rangeFrom (s.1 + (P.D * P.b - W)) (P.D * P.b - W)
  let zPad := rangeFrom (s.1 + (P.D * P.b - W) + (P.D * P.b - W)) (2 * P.K₀ * P.b - 2 * W)
  let s3 : RawState := (s.1 + (P.D * P.b - W) + (P.D * P.b - W) + (2 * P.K₀ * P.b - 2 * W), s.2)
  let s4 := rawClampConst s3 xPad 0
  let s5 := rawClampConst s4 yPad 0
  let s6 := rawClampConst s5 zPad 0
  let fx := rawFftForward p P.R₁ P.R₂ P.b w ρVal s6 (xs ++ xPad)
  let fy := rawFftForward p P.R₁ P.R₂ P.b w ρVal fx.2 (ys ++ yPad)
  let inv := rawFftMulInv p P.R₁ P.R₂ P.D w ρVal D_inv fx.1 fy.1 fy.2
  rawFftCarry P.K₀ P.R₁ P.R₂ P.b w inv.1 inv.2 (zs ++ zPad)

/-! ### Exact Stage-by-Stage Equality Proofs -/

private lemma rawDftL1Loop_eq (p R₁ R₂ b w ω₁ : ℕ) (inFull : List ℕ) (s : CircuitState)
    (inWord : ℕ → ℕ → List ℕ) (hin : ∀ j₂ j₁, inWord j₂ j₁ = (inFull.drop ((j₁ * R₂ + j₂) * b)).take b) :
    ∀ (k : ℕ) (hInLen : ∀ o < k, ∀ i < R₁, (inWord o i).length = b)
      (hInBnd : ∀ o < k, ∀ i < R₁, ∀ u ∈ inWord o i, u < s.nWires),
      rawDftL1Loop p R₁ R₂ b w ω₁ inFull (stateToRaw s) k =
        stateToRaw (dftLoopAux p R₁ b w ω₁ 1 inWord s k hInLen hInBnd).val.2
  | 0, _, _ => rfl
  | k + 1, hInLen, hInBnd => by
    unfold rawDftL1Loop dftLoopAux; dsimp only
    rw [rawDftL1Loop_eq p R₁ R₂ b w ω₁ inFull s inWord hin k
      (fun o ho => hInLen o (Nat.lt_succ_of_lt ho)) (fun o ho => hInBnd o (Nat.lt_succ_of_lt ho))]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
      rangeFrom]
    have hflat : (List.range R₁).flatMap (fun j₁ => (inFull.drop ((j₁ * R₂ + k) * b)).take b) =
        (List.range R₁).flatMap (inWord k) :=
      List.flatMap_congr (fun j₁ _ => (hin k j₁).symm)
    rw [hflat]

private lemma rawTwiddleL2Loop_eq (p R₁ R₂ w : ℕ) (hp : 2 ≤ p) (ρ : ZMod p) (base1 : ℕ)
    (inBus : ℕ → ℕ → List ℕ)
    (hgrid : ∀ k₁ < R₁, ∀ j₂ < R₂, inBus k₁ j₂ = rangeFrom (base1 + (j₂ * R₁ + k₁) * w) w)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState) (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      rawTwiddleL2Loop p R₁ R₂ w ρ.val base1 (stateToRaw s) k =
        stateToRaw (twiddleLoopAux p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) inBus hInLen s hInBnd k hk).val.2
  | 0, _ => rfl
  | k + 1, hk => by
    have hR₂pos : 0 < R₂ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    have hk₁ : k / R₂ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hj₂ : k % R₂ < R₂ := Nat.mod_lt k hR₂pos
    unfold rawTwiddleL2Loop twiddleLoopAux; dsimp only
    rw [rawTwiddleL2Loop_eq p R₁ R₂ w hp ρ base1 inBus hgrid hInLen s hInBnd k (by omega)]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
      rangeFrom, one_mul, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hgrid (k / R₂) hk₁ (k % R₂) hj₂, natPowMod_zmod_val hp ρ ((k / R₂) * (k % R₂))]
    rfl

private lemma rawDftContigLoop_eq (p R₂ w ω scale baseIn : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState)
    (hgrid : ∀ o, ∀ j < R₂, inBus o j = rangeFrom (baseIn + (o * R₂ + j) * w) w) :
    ∀ (k : ℕ) (hInLen : ∀ o < k, ∀ i < R₂, (inBus o i).length = w)
      (hInBnd : ∀ o < k, ∀ i < R₂, ∀ u ∈ inBus o i, u < s.nWires),
      rawDftContigLoop p R₂ w ω scale baseIn (stateToRaw s) k =
        stateToRaw (dftLoopAux p R₂ w w ω scale inBus s k hInLen hInBnd).val.2
  | 0, _, _ => rfl
  | k + 1, hInLen, hInBnd => by
    unfold rawDftContigLoop dftLoopAux; dsimp only
    rw [rawDftContigLoop_eq p R₂ w ω scale baseIn inBus s hgrid k]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
    have hflat : (List.range R₂).flatMap (inBus k) = rangeFrom (baseIn + k * (R₂ * w)) (R₂ * w) := by
      rw [← rangeFrom_flatMap_eq (baseIn + k * (R₂ * w)) R₂ w]
      apply List.flatMap_congr; intro j hj
      rw [hgrid k j (List.mem_range.mp hj)]; congr 1; ring
    rw [hflat]; rfl

private lemma rawPointwiseMulLoop_eq (p R₁ R₂ w baseX baseY : ℕ)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haGrid : ∀ k₁ < R₁, ∀ k₂ < R₂, aBus k₁ k₂ = rangeFrom (baseX + (k₁ * R₂ + k₂) * w) w)
    (hbGrid : ∀ k₁ < R₁, ∀ k₂ < R₂, bBus k₁ k₂ = rangeFrom (baseY + (k₁ * R₂ + k₂) * w) w)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (s : CircuitState)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      rawPointwiseMulLoop p w baseX baseY (stateToRaw s) k =
        stateToRaw (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k hk).val.2
  | 0, _ => rfl
  | k + 1, hk => by
    have hR₂pos : 0 < R₂ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    have hk₁ : k / R₂ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hk₂ : k % R₂ < R₂ := Nat.mod_lt k hR₂pos
    have hkeq : k / R₂ * R₂ + k % R₂ = k := by rw [mul_comm]; exact Nat.div_add_mod k R₂
    unfold rawPointwiseMulLoop pointwiseMulLoopAux; dsimp only
    rw [rawPointwiseMulLoop_eq p R₁ R₂ w baseX baseY aBus bBus haGrid hbGrid haLen hbLen s haBnd hbBnd k (by omega)]
    simp only [stateToRaw, CircuitState.addGate, allocBus, List.map_append, List.map_cons,
      List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
    rw [haGrid _ hk₁ _ hk₂, hbGrid _ hk₁ _ hk₂, hkeq]; rfl

private lemma rawTwiddleL5bLoop_eq (p R₁ R₂ w : ℕ) (hp : 2 ≤ p) (η : ZMod p) (base5a : ℕ)
    (inBus : ℕ → ℕ → List ℕ)
    (hgrid : ∀ k₁ < R₁, ∀ j₂ < R₂, inBus k₁ j₂ = rangeFrom (base5a + (k₁ * R₂ + j₂) * w) w)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState) (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    ∀ (k : ℕ) (hk : k ≤ R₁ * R₂),
      rawTwiddleL5bLoop p R₂ w η.val base5a (stateToRaw s) k =
        stateToRaw (twiddleLoopAux p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) inBus hInLen s hInBnd k hk).val.2
  | 0, _ => rfl
  | k + 1, hk => by
    have hR₂pos : 0 < R₂ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    have hk₁ : k / R₂ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hj₂ : k % R₂ < R₂ := Nat.mod_lt k hR₂pos
    have hkeq : k / R₂ * R₂ + k % R₂ = k := by rw [mul_comm]; exact Nat.div_add_mod k R₂
    unfold rawTwiddleL5bLoop twiddleLoopAux; dsimp only
    rw [rawTwiddleL5bLoop_eq p R₁ R₂ w hp η base5a inBus hgrid hInLen s hInBnd k (by omega)]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
      one_mul, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hgrid _ hk₁ _ hj₂, hkeq, natPowMod_zmod_val hp η ((k / R₂) * (k % R₂))]; rfl

private lemma rawDftL5cLoop_eq (p R₁ R₂ w η₂ D_inv base5b : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState)
    (hgrid : ∀ j₂ < R₂, ∀ k₁ < R₁, inBus j₂ k₁ = rangeFrom (base5b + (k₁ * R₂ + j₂) * w) w) :
    ∀ (k : ℕ) (_hk : k ≤ R₂) (hInLen : ∀ o < k, ∀ i < R₁, (inBus o i).length = w)
      (hInBnd : ∀ o < k, ∀ i < R₁, ∀ u ∈ inBus o i, u < s.nWires),
      rawDftL5cLoop p R₁ R₂ w η₂ D_inv base5b (stateToRaw s) k =
        stateToRaw (dftLoopAux p R₁ w w η₂ D_inv inBus s k hInLen hInBnd).val.2
  | 0, _, _, _ => rfl
  | k + 1, _hk, hInLen, hInBnd => by
    unfold rawDftL5cLoop dftLoopAux; dsimp only
    rw [rawDftL5cLoop_eq p R₁ R₂ w η₂ D_inv base5b inBus s hgrid k (by omega)]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
    have hflat : (List.range R₁).flatMap (inBus k) =
        (List.range R₁).flatMap (fun k₁ => rangeFrom (base5b + (k₁ * R₂ + k) * w) w) := by
      apply List.flatMap_congr; intro k₁ hk₁
      exact hgrid k (by omega) k₁ (List.mem_range.mp hk₁)
    rw [hflat]; rfl

private lemma rawCarryLoop_eq (K₀ R₁ R₂ b w base5c carBase : ℕ) (zFull : List ℕ)
    (cBus zBus carryBus : ℕ → List ℕ)
    (hcEq : ∀ j < 2 * K₀, cBus j = rangeFrom (base5c + ((j % R₂) * R₁ + j / R₂) * w) w)
    (hzEq : ∀ j < 2 * K₀, zBus j = (zFull.drop (j * b)).take b)
    (hcarEq : ∀ j ≤ 2 * K₀, carryBus j = rangeFrom (carBase + j * w) w)
    (hcLen : ∀ j, (cBus j).length = w) (hzLen : ∀ j, (zBus j).length = b)
    (hcarLen : ∀ j, (carryBus j).length = w) (s : CircuitState) :
    ∀ (L : ℕ) (_hL : L ≤ 2 * K₀)
      (hcBnd : ∀ j < L, ∀ u ∈ cBus j, u < s.nWires)
      (hzBnd : ∀ j < L, ∀ u ∈ zBus j, u < s.nWires)
      (hcarBnd : ∀ j ≤ L, ∀ u ∈ carryBus j, u < s.nWires),
      rawCarryLoop R₁ R₂ b w base5c carBase zFull (stateToRaw s) L =
        stateToRaw (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L hcBnd hzBnd hcarBnd).val
  | 0, _, _, _, _ => rfl
  | L + 1, hL, hcBnd, hzBnd, hcarBnd => by
    unfold rawCarryLoop carryChainAux; dsimp only
    rw [rawCarryLoop_eq K₀ R₁ R₂ b w base5c carBase zFull cBus zBus carryBus hcEq hzEq hcarEq hcLen hzLen hcarLen s L (by omega)]
    set s1 := (carryChainAux w b cBus zBus carryBus hcLen hzLen hcarLen s L _ _ _).val
    set pad1 := (s1.allocBus b).1; set s2 := (s1.allocBus b).2
    set pad2 := (s2.allocBus b).1; set s3 := (s2.allocBus b).2
    have h1 : rangeFrom (stateToRaw s1).1 b = pad1 := rfl
    have h2 : rangeFrom ((stateToRaw s1).1 + b) b = pad2 := rfl
    have hs3 : (((stateToRaw s1).1 + b + b, (stateToRaw s1).2) : RawState) = stateToRaw s3 := rfl
    rw [h1, h2, hs3, rawClampConst_eq s3 pad1 _ 0, rawClampConst_eq _ pad2 _ 0]
    rw [← hcEq L (by omega), ← hzEq L (by omega), ← hcarEq L (by omega), ← hcarEq (L + 1) hL]
    exact rawAdd_eq _ _ _ _ _ _ _ _ _

private lemma runDftLoop_eq (p R_o R_i wIn wOut ω scale : ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ) (hInLen hInBnd) :
    (runDftLoop p R_o R_i wIn wOut ω scale s inBus hInLen hInBnd).state =
      (dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd).val.2 ∧
    (runDftLoop p R_o R_i wIn wOut ω scale s inBus hInLen hInBnd).grid =
      (dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd).val.1 := by
  unfold runDftLoop
  generalize dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd = x
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact ⟨rfl, rfl⟩

private lemma runTwiddleLoop_eq (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ) (hInLen hInBnd) :
    (runTwiddleLoop p R₁ R₂ w twiddle s inBus hInLen hInBnd).state =
      (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl).val.2 ∧
    (runTwiddleLoop p R₁ R₂ w twiddle s inBus hInLen hInBnd).grid =
      (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl).val.1 := by
  unfold runTwiddleLoop; dsimp only
  generalize twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl = x
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact ⟨rfl, rfl⟩

private lemma runPointwiseMulLoop_eq (p R₁ R₂ w : ℕ) (s : CircuitState)
    (aBus bBus : ℕ → ℕ → List ℕ) (haLen hbLen haBnd hbBnd) :
    (runPointwiseMulLoop p R₁ R₂ w s aBus bBus haLen hbLen haBnd hbBnd).state =
      (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl).val.2 ∧
    (runPointwiseMulLoop p R₁ R₂ w s aBus bBus haLen hbLen haBnd hbBnd).grid =
      (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl).val.1 := by
  unfold runPointwiseMulLoop; dsimp only
  generalize pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl = x
  rcases x with ⟨⟨_, _⟩, _, _, _⟩; exact ⟨rfl, rfl⟩

private lemma rawDftContigLoop_eq_of_grid (p R₁ R₂ w ω scale baseIn : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState)
    (hgrid : ∀ o < R₁, ∀ j < R₂, inBus o j = rangeFrom (baseIn + (o * R₂ + j) * w) w) :
    ∀ (k : ℕ) (_hk : k ≤ R₁) (hInLen : ∀ o < k, ∀ i < R₂, (inBus o i).length = w)
      (hInBnd : ∀ o < k, ∀ i < R₂, ∀ u ∈ inBus o i, u < s.nWires),
      rawDftContigLoop p R₂ w ω scale baseIn (stateToRaw s) k =
        stateToRaw (dftLoopAux p R₂ w w ω scale inBus s k hInLen hInBnd).val.2
  | 0, _, _, _ => rfl
  | k + 1, _hk, hInLen, hInBnd => by
    unfold rawDftContigLoop dftLoopAux; dsimp only
    rw [rawDftContigLoop_eq_of_grid p R₁ R₂ w ω scale baseIn inBus s hgrid k (by omega)]
    simp only [allocDftLayer, stateToRaw, CircuitState.addGate, allocBus, List.map_append,
      List.map_cons, List.map_nil, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams]
    have hflat : (List.range R₂).flatMap (inBus k) = rangeFrom (baseIn + k * (R₂ * w)) (R₂ * w) := by
      rw [← rangeFrom_flatMap_eq (baseIn + k * (R₂ * w)) R₂ w]
      apply List.flatMap_congr; intro j hj
      rw [hgrid k (by omega) j (List.mem_range.mp hj)]; congr 1; ring
    rw [hflat]; rfl

lemma rawFftForward_eq (p R₁ R₂ D b w : ℕ) (hp : 2 ≤ p) (ρ : ZMod p) (hR12 : R₁ * R₂ = D)
    (s : CircuitState) (inFull : List ℕ) (hLen : inFull.length = D * b)
    (hBnd : ∀ u ∈ inFull, u < s.nWires) :
    let res := fftForwardCore p R₁ R₂ D b w ρ hR12 s inFull hLen hBnd
    let raw := rawFftForward p R₁ R₂ b w ρ.val (stateToRaw s) inFull
    raw.2 = stateToRaw res.state ∧
    (∀ k₁ < R₁, ∀ k₂ < R₂, res.grid k₁ k₂ = rangeFrom (raw.1 + (k₁ * R₂ + k₂) * w) w) := by
  unfold rawFftForward fftForwardCore; dsimp only
  set inWord : ℕ → ℕ → List ℕ := fun j₂ j₁ => (inFull.drop ((j₁ * R₂ + j₂) * b)).take b
  have hin_len : ∀ j₂ < R₂, ∀ j₁ < R₁, (inWord j₂ j₁).length = b := fun j₂ hj₂ j₁ hj₁ => by
    rw [List.length_take, List.length_drop, hLen]
    have h1 : j₁ * R₂ + j₂ < D := by
      have : (j₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hj₁; nlinarith
    have : (j₁ * R₂ + j₂) * b + b ≤ D * b := by
      calc (j₁ * R₂ + j₂) * b + b = (j₁ * R₂ + j₂ + 1) * b := by ring
        _ ≤ D * b := Nat.mul_le_mul_right b h1
    omega
  have hin_bnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ inWord j₂ j₁, u < s.nWires := fun _ _ _ _ u hu =>
    hBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  set R_L1 := runDftLoop p R₂ R₁ b w (ρ ^ R₂).val 1 s inWord hin_len hin_bnd
  have h1eq := runDftLoop_eq p R₂ R₁ b w (ρ ^ R₂).val 1 s inWord hin_len hin_bnd
  have h1grid := dftLoopAux_grid_eq p R₁ b w (ρ ^ R₂).val 1 inWord s R₂ hin_len hin_bnd
  have h1raw : rawDftL1Loop p R₁ R₂ b w (natPowMod ρ.val R₂ p) inFull (stateToRaw s) R₂ =
      stateToRaw R_L1.state := by
    rw [natPowMod_zmod_val hp ρ R₂, h1eq.1]
    exact rawDftL1Loop_eq p R₁ R₂ b w (ρ ^ R₂).val inFull s inWord (fun _ _ => rfl) R₂ hin_len hin_bnd
  set R_L2 := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) R_L1.state
    (fun k₁ j₂ => R_L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => R_L1.hlen j₂ hj₂ k₁ hk₁)
    (fun k₁ hk₁ j₂ hj₂ u hu => R_L1.hbnd j₂ hj₂ k₁ hk₁ u hu)
  have h2eq := runTwiddleLoop_eq p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) R_L1.state
    (fun k₁ j₂ => R_L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => R_L1.hlen j₂ hj₂ k₁ hk₁)
    (fun k₁ hk₁ j₂ hj₂ u hu => R_L1.hbnd j₂ hj₂ k₁ hk₁ u hu)
  have h2grid := twiddleLoopAux_grid_eq p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val)
    (fun k₁ j₂ => R_L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => R_L1.hlen j₂ hj₂ k₁ hk₁) R_L1.state
    (fun k₁ hk₁ j₂ hj₂ u hu => R_L1.hbnd j₂ hj₂ k₁ hk₁ u hu) (R₁ * R₂) le_rfl
  have h2raw : rawTwiddleL2Loop p R₁ R₂ w ρ.val (stateToRaw s).1
      (rawDftL1Loop p R₁ R₂ b w (natPowMod ρ.val R₂ p) inFull (stateToRaw s) R₂) (R₁ * R₂) =
      stateToRaw R_L2.state := by
    rw [h1raw, h2eq.1]
    exact rawTwiddleL2Loop_eq p R₁ R₂ w hp ρ s.nWires (fun k₁ j₂ => R_L1.grid j₂ k₁)
      (fun k₁ hk₁ j₂ hj₂ => by rw [h1eq.2]; exact h1grid.2 j₂ hj₂ k₁ hk₁)
      (fun k₁ hk₁ j₂ hj₂ => R_L1.hlen j₂ hj₂ k₁ hk₁) R_L1.state
      (fun k₁ hk₁ j₂ hj₂ u hu => R_L1.hbnd j₂ hj₂ k₁ hk₁ u hu) (R₁ * R₂) le_rfl
  set R_L3 := runDftLoop p R₁ R₂ w w (ρ ^ R₁).val 1 R_L2.state R_L2.grid R_L2.hlen R_L2.hbnd
  have h3eq := runDftLoop_eq p R₁ R₂ w w (ρ ^ R₁).val 1 R_L2.state R_L2.grid R_L2.hlen R_L2.hbnd
  have h3grid := dftLoopAux_grid_eq p R₂ w w (ρ ^ R₁).val 1 R_L2.grid R_L2.state R₁ R_L2.hlen R_L2.hbnd
  have h3raw : rawDftContigLoop p R₂ w (natPowMod ρ.val R₁ p) 1
      (rawDftL1Loop p R₁ R₂ b w (natPowMod ρ.val R₂ p) inFull (stateToRaw s) R₂).1
      (rawTwiddleL2Loop p R₁ R₂ w ρ.val (stateToRaw s).1
        (rawDftL1Loop p R₁ R₂ b w (natPowMod ρ.val R₂ p) inFull (stateToRaw s) R₂) (R₁ * R₂)) R₁ =
      stateToRaw R_L3.state := by
    rw [h2raw, h1raw, natPowMod_zmod_val hp ρ R₁, h3eq.1]
    exact rawDftContigLoop_eq_of_grid p R₁ R₂ w (ρ ^ R₁).val 1 R_L1.state.nWires R_L2.grid R_L2.state
      (fun o ho j hj => by
        rw [h2eq.2]; exact h2grid.2 o ho j hj (by
          have : (o + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ ho; nlinarith))
      R₁ le_rfl R_L2.hlen R_L2.hbnd
  refine ⟨h3raw, fun k₁ hk₁ k₂ hk₂ => ?_⟩
  rw [h2raw, h3eq.2]; exact h3grid.2 k₁ hk₁ k₂ hk₂

lemma rawFftMulInv_eq (p R₁ R₂ D w : ℕ) (hp : 2 ≤ p) (ρ η D_inv : ZMod p)
    (hη : η = ρ ^ (D - 1)) (baseX baseY : ℕ)
    (s : CircuitState) (xHat yHat : ℕ → ℕ → List ℕ)
    (hxGrid : ∀ k₁ < R₁, ∀ k₂ < R₂, xHat k₁ k₂ = rangeFrom (baseX + (k₁ * R₂ + k₂) * w) w)
    (hyGrid : ∀ k₁ < R₁, ∀ k₂ < R₂, yHat k₁ k₂ = rangeFrom (baseY + (k₁ * R₂ + k₂) * w) w)
    (hxLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (xHat k₁ k₂).length = w)
    (hyLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (yHat k₁ k₂).length = w)
    (hxBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ xHat k₁ k₂, u < s.nWires)
    (hyBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ yHat k₁ k₂, u < s.nWires) :
    let res := fftMulInvCore p R₁ R₂ w η D_inv s xHat yHat hxLen hyLen hxBnd hyBnd
    let raw := rawFftMulInv p R₁ R₂ D w ρ.val D_inv.val baseX baseY (stateToRaw s)
    raw.2 = stateToRaw res.state ∧
    (∀ j₂ < R₂, ∀ j₁ < R₁, res.grid j₂ j₁ = rangeFrom (raw.1 + (j₂ * R₁ + j₁) * w) w) := by
  unfold rawFftMulInv fftMulInvCore; dsimp only
  have hηVal : natPowMod ρ.val (D - 1) p = η.val := by rw [natPowMod_zmod_val hp ρ (D - 1), hη]
  rw [hηVal]
  set R_L4 := runPointwiseMulLoop p R₁ R₂ w s xHat yHat hxLen hyLen hxBnd hyBnd
  have h4eq := runPointwiseMulLoop_eq p R₁ R₂ w s xHat yHat hxLen hyLen hxBnd hyBnd
  have h4grid := pointwiseMulLoopAux_grid_eq p R₁ R₂ w xHat yHat hxLen hyLen s hxBnd hyBnd (R₁ * R₂) le_rfl
  have h4raw : rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂) = stateToRaw R_L4.state := by
    rw [h4eq.1]
    exact rawPointwiseMulLoop_eq p R₁ R₂ w baseX baseY xHat yHat hxGrid hyGrid hxLen hyLen s hxBnd hyBnd (R₁ * R₂) le_rfl
  set R_L5a := runDftLoop p R₁ R₂ w w (η ^ R₁).val 1 R_L4.state R_L4.grid R_L4.hlen R_L4.hbnd
  have h5aeq := runDftLoop_eq p R₁ R₂ w w (η ^ R₁).val 1 R_L4.state R_L4.grid R_L4.hlen R_L4.hbnd
  have h5agrid := dftLoopAux_grid_eq p R₂ w w (η ^ R₁).val 1 R_L4.grid R_L4.state R₁ R_L4.hlen R_L4.hbnd
  have h5araw : rawDftContigLoop p R₂ w (natPowMod η.val R₁ p) 1 (stateToRaw s).1
      (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)) R₁ = stateToRaw R_L5a.state := by
    rw [h4raw, natPowMod_zmod_val hp η R₁, h5aeq.1]
    exact rawDftContigLoop_eq_of_grid p R₁ R₂ w (η ^ R₁).val 1 s.nWires R_L4.grid R_L4.state
      (fun o ho j hj => by
        rw [h4eq.2]; exact h4grid.2 o ho j hj (by
          have : (o + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ ho; nlinarith))
      R₁ le_rfl R_L4.hlen R_L4.hbnd
  set R_L5b := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) R_L5a.state R_L5a.grid R_L5a.hlen R_L5a.hbnd
  have h5beq := runTwiddleLoop_eq p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) R_L5a.state R_L5a.grid R_L5a.hlen R_L5a.hbnd
  have h5bgrid := twiddleLoopAux_grid_eq p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) R_L5a.grid R_L5a.hlen R_L5a.state R_L5a.hbnd (R₁ * R₂) le_rfl
  have h5braw : rawTwiddleL5bLoop p R₂ w η.val
      (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)).1
      (rawDftContigLoop p R₂ w (natPowMod η.val R₁ p) 1 (stateToRaw s).1
        (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)) R₁) (R₁ * R₂) =
      stateToRaw R_L5b.state := by
    rw [h5araw, h4raw, h5beq.1]
    exact rawTwiddleL5bLoop_eq p R₁ R₂ w hp η R_L4.state.nWires R_L5a.grid
      (fun k₁ hk₁ j₂ hj₂ => by rw [h5aeq.2]; exact h5agrid.2 k₁ hk₁ j₂ hj₂) R_L5a.hlen R_L5a.state R_L5a.hbnd (R₁ * R₂) le_rfl
  set R_L5c := runDftLoop p R₂ R₁ w w (η ^ R₂).val D_inv.val R_L5b.state
    (fun j₂ k₁ => R_L5b.grid k₁ j₂)
    (fun j₂ hj₂ k₁ hk₁ => R_L5b.hlen k₁ hk₁ j₂ hj₂)
    (fun j₂ hj₂ k₁ hk₁ u hu => R_L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  have h5ceq := runDftLoop_eq p R₂ R₁ w w (η ^ R₂).val D_inv.val R_L5b.state
    (fun j₂ k₁ => R_L5b.grid k₁ j₂)
    (fun j₂ hj₂ k₁ hk₁ => R_L5b.hlen k₁ hk₁ j₂ hj₂)
    (fun j₂ hj₂ k₁ hk₁ u hu => R_L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  have h5cgrid := dftLoopAux_grid_eq p R₁ w w (η ^ R₂).val D_inv.val
    (fun j₂ k₁ => R_L5b.grid k₁ j₂) R_L5b.state R₂
    (fun j₂ hj₂ k₁ hk₁ => R_L5b.hlen k₁ hk₁ j₂ hj₂)
    (fun j₂ hj₂ k₁ hk₁ u hu => R_L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  have h5craw : rawDftL5cLoop p R₁ R₂ w (natPowMod η.val R₂ p) D_inv.val
      (rawDftContigLoop p R₂ w (natPowMod η.val R₁ p) 1 (stateToRaw s).1
        (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)) R₁).1
      (rawTwiddleL5bLoop p R₂ w η.val
        (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)).1
        (rawDftContigLoop p R₂ w (natPowMod η.val R₁ p) 1 (stateToRaw s).1
          (rawPointwiseMulLoop p w baseX baseY (stateToRaw s) (R₁ * R₂)) R₁) (R₁ * R₂)) R₂ =
      stateToRaw R_L5c.state := by
    rw [h5braw, h5araw, natPowMod_zmod_val hp η R₂, h5ceq.1]
    exact rawDftL5cLoop_eq p R₁ R₂ w (η ^ R₂).val D_inv.val R_L5a.state.nWires
      (fun j₂ k₁ => R_L5b.grid k₁ j₂) R_L5b.state
      (fun j₂ hj₂ k₁ hk₁ => by
        rw [h5beq.2]; exact h5bgrid.2 k₁ hk₁ j₂ hj₂ (by
          have : (k₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hk₁; nlinarith))
      R₂ le_rfl _ _
  refine ⟨h5craw, fun j₂ hj₂ j₁ hj₁ => ?_⟩
  rw [h5braw, h5ceq.2]; exact h5cgrid.2 j₂ hj₂ j₁ hj₁

private lemma rawFftMulPipeline_eq (p K₀ D R₁ R₂ b w : ℕ) (hp : 2 ≤ p) (ρ η D_inv : ZMod p)
    (hη : η = ρ ^ (D - 1)) (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D) (hR₂pos : 0 < R₂)
    (s : CircuitState) (xFull yFull zFull : List ℕ)
    (hxLen : xFull.length = D * b) (hyLen : yFull.length = D * b) (hzLen : zFull.length = 2 * K₀ * b)
    (hxBnd : ∀ u ∈ xFull, u < s.nWires) (hyBnd : ∀ u ∈ yFull, u < s.nWires)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) :
    let fx := rawFftForward p R₁ R₂ b w ρ.val (stateToRaw s) xFull
    let fy := rawFftForward p R₁ R₂ b w ρ.val fx.2 yFull
    let inv := rawFftMulInv p R₁ R₂ D w ρ.val D_inv.val fx.1 fy.1 fy.2
    rawFftCarry K₀ R₁ R₂ b w inv.1 inv.2 zFull =
      stateToRaw (fftMulPipeline p K₀ D R₁ R₂ b w ρ η D_inv h2KD hR12 hR₂pos s xFull yFull zFull
        hxLen hyLen hzLen hxBnd hyBnd hzBnd) := by
  dsimp only
  unfold fftMulPipeline; dsimp only
  have hfx := rawFftForward_eq p R₁ R₂ D b w hp ρ hR12 s xFull hxLen hxBnd
  set fx := fftForwardCore p R₁ R₂ D b w ρ hR12 s xFull hxLen hxBnd
  have hfy := rawFftForward_eq p R₁ R₂ D b w hp ρ hR12 fx.state yFull hyLen
    (fun u hu => lt_of_lt_of_le (hyBnd u hu) fx.hnWires)
  set fy := fftForwardCore p R₁ R₂ D b w ρ hR12 fx.state yFull hyLen
    (fun u hu => lt_of_lt_of_le (hyBnd u hu) fx.hnWires)
  rw [hfx.1, hfy.1]
  have hinv := rawFftMulInv_eq p R₁ R₂ D w hp ρ η D_inv hη
    (rawFftForward p R₁ R₂ b w ρ.val (stateToRaw s) xFull).1
    (rawFftForward p R₁ R₂ b w ρ.val (stateToRaw fx.state) yFull).1
    fy.state fx.grid fy.grid hfx.2 hfy.2 fx.hlen fy.hlen
    (fun k₁ hk₁ k₂ hk₂ u hu => lt_of_lt_of_le (fx.hbnd k₁ hk₁ k₂ hk₂ u hu) fy.hnWires) fy.hbnd
  set inv := fftMulInvCore p R₁ R₂ w η D_inv fy.state fx.grid fy.grid fx.hlen fy.hlen
    (fun k₁ hk₁ k₂ hk₂ u hu => lt_of_lt_of_le (fx.hbnd k₁ hk₁ k₂ hk₂ u hu) fy.hnWires) fy.hbnd
  rw [hinv.1]
  unfold rawFftCarry fftCarryCore; dsimp only
  set carBase := inv.state.nWires
  set cs1 := (inv.state.allocBus ((2 * K₀ + 1) * w)).2
  have hcs1 : ((carBase + (2 * K₀ + 1) * w, (stateToRaw inv.state).2) : RawState) = stateToRaw cs1 := rfl
  have hc0 : rangeFrom carBase w = ((inv.state.allocBus ((2 * K₀ + 1) * w)).1.drop (0 * w)).take w := by
    change rangeFrom carBase w = ((rangeFrom carBase ((2 * K₀ + 1) * w)).drop (0 * w)).take w
    simpa [zero_mul, add_zero] using (rangeFrom_drop_take carBase (2 * K₀ + 1) w 0 (by omega)).symm
  have hcTop : rangeFrom (carBase + 2 * K₀ * w) w =
      ((inv.state.allocBus ((2 * K₀ + 1) * w)).1.drop (2 * K₀ * w)).take w := by
    symm; exact rangeFrom_drop_take carBase (2 * K₀ + 1) w (2 * K₀) (by omega)
  change rawCarryLoop R₁ R₂ b w _ carBase zFull
      (rawClampConst (rawClampConst (carBase + (2 * K₀ + 1) * w, (stateToRaw inv.state).2)
        (rangeFrom carBase w) 0) (rangeFrom (carBase + 2 * K₀ * w) w) 0) (2 * K₀) = _
  rw [hcs1, hc0, hcTop, rawClampConst_eq cs1 _ _ 0, rawClampConst_eq _ _ _ 0]
  exact rawCarryLoop_eq K₀ R₁ R₂ b w _ carBase zFull _ _ _
    (fun j hj => by
      rw [ite_eq_left hj]
      have hj1 : j / R₂ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD)
      exact hinv.2 (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂) hj1)
    (fun j hj => by rw [ite_eq_left hj])
    (fun j hj => by rw [ite_eq_left hj]; exact rangeFrom_drop_take carBase (2 * K₀ + 1) w j (by omega))
    _ _ _ _ (2 * K₀) le_rfl _ _ _

private lemma rawFftPad_eq (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    let W := xs.length; let P := FFTParams W
    let xPad := rangeFrom s.nWires (P.D * P.b - W)
    let yPad := rangeFrom (s.nWires + (P.D * P.b - W)) (P.D * P.b - W)
    let zPad := rangeFrom (s.nWires + (P.D * P.b - W) + (P.D * P.b - W)) (2 * P.K₀ * P.b - 2 * W)
    let s3 : RawState := (s.nWires + (P.D * P.b - W) + (P.D * P.b - W) + (2 * P.K₀ * P.b - 2 * W),
      (stateToRaw s).2)
    let pad := fftPadStage s xs ys zs hW hxy hxz hxs hys hzs
    xPad = pad.xPad ∧ yPad = pad.yPad ∧ zPad = pad.zPad ∧
    rawClampConst (rawClampConst (rawClampConst s3 xPad 0) yPad 0) zPad 0 = stateToRaw pad.state := by
  dsimp only
  unfold fftPadStage; dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  set W := xs.length; set P := FFTParams W
  set p1 := s.allocBus (P.D * P.b - W); set s1 := p1.2
  set p2 := s1.allocBus (P.D * P.b - W); set s2 := p2.2
  set p3 := s2.allocBus (2 * P.K₀ * P.b - 2 * W); set s3 := p3.2
  have hs3 : ((s.nWires + (P.D * P.b - W) + (P.D * P.b - W) + (2 * P.K₀ * P.b - 2 * W),
      (stateToRaw s).2) : RawState) = stateToRaw s3 := rfl
  change rawClampConst (rawClampConst (rawClampConst
    (s.nWires + (P.D * P.b - W) + (P.D * P.b - W) + (2 * P.K₀ * P.b - 2 * W), (stateToRaw s).2) p1.1 0) p2.1 0) p3.1 0 = _
  rw [hs3, rawClampConst_eq s3 p1.1 _ 0, rawClampConst_eq _ p2.1 _ 0, rawClampConst_eq _ p3.1 _ 0]

/-- Master equality theorem: `rawFftMul` matches `mulGadget` on the nose for every `W ≥ 16`. -/
theorem rawFftMul_eq (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    let F := leastFFTPrimeData hW
    rawFftMul (stateToRaw s) xs ys zs F.p F.ρ.val F.D_inv.val =
      stateToRaw (mulGadget s xs ys zs hxy hxz hxs hys hzs) := by
  dsimp only
  set F := leastFFTPrimeData hW
  have : Fact F.p.Prime := ⟨F.hp⟩
  have hp2 : 2 ≤ F.p := F.hp.two_le
  have hDpos : 1 ≤ (FFTParams xs.length).D := by have := FFTParams.D_ge_four hW; omega
  have hη : F.ρ⁻¹ = F.ρ ^ ((FFTParams xs.length).D - 1) := fftPrimeData_inv_eq_pow F hDpos
  unfold mulGadget; rw [dite_eq_left hW]
  unfold rawFftMul fftMulGadget; dsimp only
  have hpad := rawFftPad_eq s xs ys zs hW hxy hxz hxs hys hzs
  dsimp only at hpad
  set pad := fftPadStage s xs ys zs hW hxy hxz hxs hys hzs
  have h1 : (stateToRaw s).1 = s.nWires := rfl
  rw [h1, hpad.2.2.2, hpad.1, hpad.2.1, hpad.2.2.1, show Nat.clog 2 F.p = F.w from rfl]
  exact rawFftMulPipeline_eq F.p (FFTParams xs.length).K₀ (FFTParams xs.length).D
    (FFTParams xs.length).R₁ (FFTParams xs.length).R₂ (FFTParams xs.length).b F.w hp2
    F.ρ F.ρ⁻¹ F.D_inv hη (FFTParams.two_mul_K₀_le_D xs.length) (FFTParams.R₁_mul_R₂ xs.length)
    (FFTParams.R₂_pos xs.length) pad.state (xs ++ pad.xPad) (ys ++ pad.yPad) (zs ++ pad.zPad)
    pad.hxFullLen pad.hyFullLen pad.hzFullLen pad.hxFullBnd pad.hyFullBnd pad.hzFullBnd

end PrimeDirichletTM2.TM2.SubexpLeastPrime
