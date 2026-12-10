import PrimeDirichletTM2.BTNMath.FFTMulConstruction

/-!
# Proposition 1 (`prop:fft-mul`) — Modular Proofs for `fftMulGadget` and `mulGadget`

Breaks the verification of `fftMulGadget` into independent stage specifications
(`fftPadStage_spec`, `fftForwardCore_spec`, `fftMulInvCore_spec`, `fftCarryCore_spec`,
`fftMulPipeline_spec`) and proves `fftMulGadget_spec` and `mulGadget_spec`.
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-! ### Helper Lemmas (Gate Preservation, Bus Uniqueness, Base-`2^b` Digits) -/

private lemma gatesSat_pres_of_agree {sa sb : CircuitState} {gs : List GateSpec} {va vb : ℕ → Bool}
    (hgs : sb.gates = sa.gates ++ gs) (hab : ∀ i < sb.nWires, vb i = va i)
    (hsat : GatesSat gs va) : GatesSat gs vb := by
  intro g hg
  have hmap : g.wires.map vb = g.wires.map va :=
    List.map_congr_left (fun u hu => hab u (sb.hBounds g (by rw [hgs]; exact List.mem_append_right _ hg) u hu))
  rw [hmap]; exact hsat g hg

private lemma allocBus_uniq {s : CircuitState} {L : ℕ} {v₁ v₂ : ℕ → Bool}
    (hbv : busVal (s.allocBus L).1 v₁ = busVal (s.allocBus L).1 v₂)
    (hprev : ∀ j < s.nWires, v₁ j = v₂ j) :
    ∀ j < (s.allocBus L).2.nWires, v₁ j = v₂ j := by
  intro j hj
  by_cases hj0 : j < s.nWires
  · exact hprev j hj0
  · have hjL : j - s.nWires < L := by change j < s.nWires + L at hj; omega
    have hjeq : j = (s.allocBus L).1[j - s.nWires]'(by rw [allocBus_length]; exact hjL) := by
      rw [allocBus_getElem L s (j - s.nWires) hjL]; omega
    rw [hjeq]
    rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hbv
    have hbit := congrFun (bitsToNat_injective (s.allocBus L).1.length hbv)
      ⟨j - s.nWires, by rw [allocBus_length]; exact hjL⟩
    simpa [List.get_eq_getElem] using hbit

private lemma base_b_digits_lt (b L : ℕ) (f : Fin L → ℕ) (hf : ∀ j, f j < 2 ^ b) :
    ∑ j : Fin L, f j * 2 ^ (b * j.val) < 2 ^ (b * L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hp := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have hl : f (Fin.last L) ≤ 2 ^ b - 1 := Nat.le_sub_one_of_lt (hf (Fin.last L))
    have hpow : (2 ^ b - 1) * 2 ^ (b * L) + 2 ^ (b * L) = 2 ^ (b * (L + 1)) := by
      calc (2 ^ b - 1) * 2 ^ (b * L) + 2 ^ (b * L)
          = (2 ^ b - 1 + 1) * 2 ^ (b * L) := by ring
        _ = 2 ^ b * 2 ^ (b * L) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        _ = 2 ^ (b * (L + 1)) := by rw [← pow_add]; congr 1; ring
    have := Nat.mul_le_mul_right (2 ^ (b * L)) hl
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

private lemma base_b_digits_injective (b L : ℕ) (f g : Fin L → ℕ)
    (hf : ∀ j, f j < 2 ^ b) (hg : ∀ j, g j < 2 ^ b)
    (heq : ∑ j : Fin L, f j * 2 ^ (b * j.val) = ∑ j : Fin L, g j * 2 ^ (b * j.val)) :
    f = g := by
  induction L with
  | zero => funext j; exact Fin.elim0 j
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hlt_f := base_b_digits_lt b L (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have hlt_g := base_b_digits_lt b L (fun j => g j.castSucc) (fun j => hg j.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at heq ⊢
    have hlast : f (Fin.last L) = g (Fin.last L) := by
      have hdiv := congrArg (· / 2 ^ (b * L)) heq
      have hpos := Nat.two_pow_pos (b * L)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt hlt_f, Nat.div_eq_of_lt hlt_g, zero_add, zero_add] at hdiv
      exact hdiv
    have hlow := ih (fun j => f j.castSucc) (fun j => g j.castSucc)
      (fun j => hf j.castSucc) (fun j => hg j.castSucc) (by rw [hlast] at heq; omega)
    funext j
    cases j using Fin.lastCases with
    | last => exact hlast
    | cast j' => exact congrFun hlow j'

private lemma chunk_len_of_mul {L : List ℕ} {N b : ℕ} (hL : L.length = N * b)
    {idx : ℕ} (hidx : idx < N) : ((L.drop (idx * b)).take b).length = b := by
  rw [List.length_take, List.length_drop, hL]
  have : idx * b + b ≤ N * b := by
    calc idx * b + b = (idx + 1) * b := by ring
      _ ≤ N * b := Nat.mul_le_mul_right b hidx
  omega

private lemma bitsToNatList_replicate_false_aux (n : ℕ) :
    bitsToNatList (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNatList, ih]

private lemma zero_padded_word_hi {xs xPad : List ℕ} {K₀ D b : ℕ} {val : ℕ → Bool}
    (hFull : (xs ++ xPad).length = D * b) (hMK : xs.length ≤ K₀ * b)
    (hpad0 : busVal xPad val = 0) {u : ℕ} (huD : u < D) (huK : K₀ ≤ u) :
    busVal (((xs ++ xPad).drop (u * b)).take b) val = 0 := by
  have hlen_u : (((xs ++ xPad).drop (u * b)).take b).length = b := chunk_len_of_mul hFull huD
  have hmap : (((xs ++ xPad).drop (u * b)).take b).map val = List.replicate b false := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_replicate, hlen_u]
    · intro r hr1 _
      have hr : r < b := by simpa only [List.length_map, hlen_u] using hr1
      simp only [List.getElem_map, List.getElem_replicate, List.getElem_take, List.getElem_drop]
      have hgeW : xs.length ≤ u * b + r := by
        have : K₀ * b ≤ u * b := Nat.mul_le_mul_right b huK
        omega
      rw [List.getElem_append_right hgeW]
      rw [busVal_eq_bitsToNat] at hpad0
      have hz0 : bitsToNat xPad.length (fun _ => false) = 0 := by simp [bitsToNat]
      have hbits := bitsToNat_injective xPad.length (hpad0.trans hz0.symm)
      have hltP : u * b + r - xs.length < xPad.length := by
        have hlen_sum : xs.length + xPad.length = D * b := by simpa [List.length_append] using hFull
        have h1 : (u + 1) * b ≤ D * b := Nat.mul_le_mul_right b huD
        have h2 : u * b + b = (u + 1) * b := by ring
        omega
      have hb := congrFun hbits ⟨u * b + r - xs.length, hltP⟩
      simpa [List.get_eq_getElem] using hb
  unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false_aux b

private lemma zero_padded_word_sum {xs xPad : List ℕ} {K₀ D b : ℕ} {val : ℕ → Bool}
    (hFull : (xs ++ xPad).length = D * b) (hMK : xs.length ≤ K₀ * b) (hKD : K₀ ≤ D)
    (hpad0 : busVal xPad val = 0) :
    ∑ u : Fin K₀, busVal (((xs ++ xPad).drop (u.val * b)).take b) val * 2 ^ (b * u.val) =
      busVal xs val := by
  have hlen_pre : ((xs ++ xPad).take (K₀ * b)).length = K₀ * b := by
    rw [List.length_take, hFull]; exact min_eq_left (Nat.mul_le_mul_right b hKD)
  have h1 := busVal_eq_chunk_sum hlen_pre val
  have hchunks : ∀ u : Fin K₀,
      (((xs ++ xPad).take (K₀ * b)).drop (u.val * b)).take b =
        ((xs ++ xPad).drop (u.val * b)).take b := by
    intro u
    rw [List.drop_take, List.take_take]
    have : u.val * b + b ≤ K₀ * b := by
      calc u.val * b + b = (u.val + 1) * b := by ring
        _ ≤ K₀ * b := Nat.mul_le_mul_right b u.isLt
    rw [min_eq_left (by omega)]
  simp_rw [hchunks] at h1
  rw [← h1]
  have hsplit : (xs ++ xPad).take (K₀ * b) = xs ++ xPad.take (K₀ * b - xs.length) := by
    rw [List.take_append]; simp [hMK]
  rw [hsplit, busVal_append]
  have hpad_sub : busVal (xPad.take (K₀ * b - xs.length)) val = 0 := by
    have := busVal_append (xPad.take (K₀ * b - xs.length)) (xPad.drop (K₀ * b - xs.length)) val
    rw [List.take_append_drop, hpad0] at this; omega
  rw [hpad_sub, mul_zero, add_zero]

/-! ### Stage Wrapper Specifications -/

private lemma runDftLoop_spec (p R_o R_i wIn wOut ω scale : ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ o < R_o, ∀ i < R_i, (inBus o i).length = wIn)
    (hInBnd : ∀ o < R_o, ∀ i < R_i, ∀ u ∈ inBus o i, u < s.nWires) :
    let res := runDftLoop p R_o R_i wIn wOut ω scale s inBus hInLen hInBnd
    res.state.edgeCount = s.edgeCount + R_o * (R_i * wIn + R_i * wOut) ∧
    res.state.maxGateArity ≤ max s.maxGateArity (R_i * wIn + R_i * wOut) ∧
    (0 < p → p ≤ 2 ^ wOut →
      ∃ gs, res.state.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ (o : ℕ) (_ho : o < R_o) (j : Fin R_i),
            busVal (res.grid o j.val) val < p ∧
            busVal (res.grid o j.val) val =
              (scale * ∑ i : Fin R_i, busVal (inBus o i.val) val * ω ^ (i.val * j.val)) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.state.nWires, v₁ i = v₂ i)) := by
  have hsp := dftLoopAux_spec p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd
  dsimp only [runDftLoop]
  generalize h : dftLoopAux p R_i wIn wOut ω scale inBus s R_o hInLen hInBnd = x at hsp ⊢
  rcases x with ⟨⟨g, s'⟩, hnw, hlen, hbnd⟩
  exact hsp

private lemma runTwiddleLoop_spec (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ) (s : CircuitState)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    let res := runTwiddleLoop p R₁ R₂ w twiddle s inBus hInLen hInBnd
    res.state.edgeCount = s.edgeCount + R₁ * R₂ * (2 * w) ∧
    res.state.maxGateArity ≤ max s.maxGateArity (2 * w) ∧
    (0 < p → p ≤ 2 ^ w → 0 < R₂ →
      ∃ gs, res.state.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ k₁ < R₁, ∀ j₂ < R₂,
            busVal (res.grid k₁ j₂) val < p ∧
            busVal (res.grid k₁ j₂) val = (twiddle k₁ j₂ * busVal (inBus k₁ j₂) val) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.state.nWires, v₁ i = v₂ i)) := by
  have hsp := twiddleLoopAux_spec p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl
  dsimp only [runTwiddleLoop]
  generalize h : twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd (R₁ * R₂) le_rfl = x at hsp ⊢
  rcases x with ⟨⟨g, s'⟩, hnw, hlen, hbnd⟩
  refine ⟨hsp.1, hsp.2.1, fun hp hpw hR₂ => ?_⟩
  obtain ⟨gs, hgs, hind, hex, hval, huniq⟩ := hsp.2.2 hp hpw hR₂
  refine ⟨gs, hgs, hind, hex, fun val hsat k₁ hk₁ j₂ hj₂ => hval val hsat k₁ hk₁ j₂ hj₂ ?_, huniq⟩
  have : (k₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hk₁
  nlinarith

private lemma runPointwiseMulLoop_spec (p R₁ R₂ w : ℕ) (s : CircuitState)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    let res := runPointwiseMulLoop p R₁ R₂ w s aBus bBus haLen hbLen haBnd hbBnd
    res.state.edgeCount = s.edgeCount + R₁ * R₂ * (3 * w) ∧
    res.state.maxGateArity ≤ max s.maxGateArity (3 * w) ∧
    (0 < p → p ≤ 2 ^ w → 0 < R₂ →
      ∃ gs, res.state.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool,
          (∀ k₁ < R₁, ∀ k₂ < R₂, busVal (aBus k₁ k₂) val < p ∧ busVal (bBus k₁ k₂) val < p) →
          ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ k₁ < R₁, ∀ k₂ < R₂,
            busVal (res.grid k₁ k₂) val < p ∧
            busVal (res.grid k₁ k₂) val = (busVal (aBus k₁ k₂) val * busVal (bBus k₁ k₂) val) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.state.nWires, v₁ i = v₂ i)) := by
  have hsp := pointwiseMulLoopAux_spec p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl
  dsimp only [runPointwiseMulLoop]
  generalize h : pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd (R₁ * R₂) le_rfl = x at hsp ⊢
  rcases x with ⟨⟨g, s'⟩, hnw, hlen, hbnd⟩
  refine ⟨hsp.1, hsp.2.1, fun hp hpw hR₂ => ?_⟩
  obtain ⟨gs, hgs, hind, hex, hval, huniq⟩ := hsp.2.2 hp hpw hR₂
  refine ⟨gs, hgs, hind, fun val hlt => hex val (fun k₁ hk₁ k₂ hk₂ _ => hlt k₁ hk₁ k₂ hk₂),
    fun val hsat k₁ hk₁ k₂ hk₂ => hval val hsat k₁ hk₁ k₂ hk₂ ?_, huniq⟩
  have : (k₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hk₁
  nlinarith

/-! ### Modular Specifications for the Four FFT Stages -/

private lemma fftPadStage_spec (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    let pad := fftPadStage s xs ys zs hW hxy hxz hxs hys hzs
    pad.state.edgeCount ≤ s.edgeCount + 2 * ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) +
      (2 * (FFTParams xs.length).K₀ * (FFTParams xs.length).b - 2 * xs.length) + 3 ∧
    pad.state.maxGateArity ≤ max s.maxGateArity 1 ∧
    ∃ gs, pad.state.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
      (∀ val, GatesSat gs val →
        busVal pad.xPad val = 0 ∧ busVal pad.yPad val = 0 ∧ busVal pad.zPad val = 0) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < pad.state.nWires, v₁ i = v₂ i) := by
  dsimp only [fftPadStage]
  set W := xs.length
  set b := (FFTParams W).b
  set K₀ := (FFTParams W).K₀
  set D := (FFTParams W).D
  set xPad := (s.allocBus (D * b - W)).1
  set s1 := (s.allocBus (D * b - W)).2
  set yPad := (s1.allocBus (D * b - W)).1
  set s2 := (s1.allocBus (D * b - W)).2
  set zPad := (s2.allocBus (2 * K₀ * b - 2 * W)).1
  set s3 := (s2.allocBus (2 * K₀ * b - 2 * W)).2
  have hxp_lt : ∀ u ∈ xPad, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s u hu).2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hyp_lt : ∀ u ∈ yPad, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (allocBus_bounds _ s1 u hu).2 (Nat.le_add_right _ _)
  have hzp_lt : ∀ u ∈ zPad, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
  have hclX := clampConstGadget_spec s3 xPad hxp_lt 0
  set s4 := clampConstGadget s3 xPad hxp_lt 0
  have hclY := clampConstGadget_spec s4 yPad (fun u hu => lt_of_lt_of_le (hyp_lt u hu) hclX.1.1) 0
  set s5 := clampConstGadget s4 yPad (fun u hu => lt_of_lt_of_le (hyp_lt u hu) hclX.1.1) 0
  have hclZ := clampConstGadget_spec s5 zPad (fun u hu => lt_of_lt_of_le (hzp_lt u hu) (le_trans hclX.1.1 hclY.1.1)) 0
  set s6 := clampConstGadget s5 zPad (fun u hu => lt_of_lt_of_le (hzp_lt u hu) (le_trans hclX.1.1 hclY.1.1)) 0
  obtain ⟨gX, hgX, hindX, hexX, huniqX⟩ := hclX.1.2
  obtain ⟨gY, hgY, hindY, hexY, huniqY⟩ := hclY.1.2
  obtain ⟨gZ, hgZ, hindZ, hexZ, huniqZ⟩ := hclZ.1.2
  refine ⟨?_, ?_, gX ++ gY ++ gZ, ?_, ?_, ?_, ?_, ?_⟩
  · have h4 : s4.edgeCount ≤ s.edgeCount + (D * b - W) + 1 := by
      simpa [s4, s3, s2, s1, xPad, allocBus_edgeCount, allocBus_length] using hclX.2.1
    have h5 : s5.edgeCount ≤ s4.edgeCount + (D * b - W) + 1 := by
      simpa [s5, yPad, allocBus_length] using hclY.2.1
    have h6 : s6.edgeCount ≤ s5.edgeCount + (2 * K₀ * b - 2 * W) + 1 := by
      simpa [s6, zPad, allocBus_length] using hclZ.2.1
    change s6.edgeCount ≤ s.edgeCount + 2 * (D * b - W) + (2 * K₀ * b - 2 * W) + 3
    omega
  · have h4 : s4.maxGateArity ≤ max s.maxGateArity 1 := by
      simpa [s4, s3, s2, s1, allocBus_maxGateArity] using hclX.2.2
    have h5 : s5.maxGateArity ≤ max s4.maxGateArity 1 := by simpa [s5] using hclY.2.2
    have h6 : s6.maxGateArity ≤ max s5.maxGateArity 1 := by simpa [s6] using hclZ.2.2
    omega
  · rw [hgZ, hgY, hgX]; change s.gates ++ gX ++ gY ++ gZ = _; simp [List.append_assoc]
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with (h | h) | h; exact hindX g h; exact hindY g h; exact hindZ g h
  · intro val
    let v3 : ℕ → Bool := fun i => if i < s.nWires then val i else false
    have hzeroBus : ∀ (l : List ℕ), (∀ u ∈ l, s.nWires ≤ u) → busVal l v3 = 0 := fun l hl => by
      have hmap : l.map v3 = List.replicate l.length false := by
        apply List.ext_getElem; · simp
        · intro r hr1 _
          have hr : r < l.length := by simpa using hr1
          simp only [List.getElem_map, List.getElem_replicate]
          have hge := hl _ (List.getElem_mem hr)
          simp [v3, show ¬ (l[r] < s.nWires) by omega]
      unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false_aux l.length
    have hxp3 := hzeroBus xPad (fun u hu => (allocBus_bounds _ s u hu).1)
    have hyp3 := hzeroBus yPad (fun u hu => le_trans (Nat.le_add_right _ _) (allocBus_bounds _ s1 u hu).1)
    have hzp3 := hzeroBus zPad (fun u hu => le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (allocBus_bounds _ s2 u hu).1)
    obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hexX v3).mp hxp3
    obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hexY v4).mp (by
      change busVal yPad v4 = 0; rw [busVal_congr (fun u hu => hv4_eq u (hyp_lt u hu))]; exact hyp3)
    obtain ⟨v6, hv6_eq, hv6_sat⟩ := (hexZ v5).mp (by
      change busVal zPad v5 = 0
      rw [busVal_congr (fun u hu => (hv5_eq u (lt_of_lt_of_le (hzp_lt u hu) hclX.1.1)).trans (hv4_eq u (hzp_lt u hu)))]
      exact hzp3)
    have hs03 : s.nWires ≤ s3.nWires :=
      le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    refine ⟨v6, fun i hi => by
      have h1 := hv6_eq i (lt_of_lt_of_le hi (le_trans hs03 (le_trans hclX.1.1 hclY.1.1)))
      have h2 := hv5_eq i (lt_of_lt_of_le hi (le_trans hs03 hclX.1.1))
      have h3 := hv4_eq i (lt_of_lt_of_le hi hs03)
      simpa [v3, hi] using h1.trans (h2.trans h3), ?_⟩
    rw [gatesSat_append, gatesSat_append]
    exact ⟨⟨gatesSat_pres_of_agree hgX (fun i hi => (hv6_eq i (lt_of_lt_of_le hi hclY.1.1)).trans (hv5_eq i hi)) hv4_sat,
      gatesSat_pres_of_agree hgY hv6_eq hv5_sat⟩, hv6_sat⟩
  · intro val hsat
    rw [gatesSat_append, gatesSat_append] at hsat
    exact ⟨(hexX val).mpr ⟨val, fun _ _ => rfl, hsat.1.1⟩,
      (hexY val).mpr ⟨val, fun _ _ => rfl, hsat.1.2⟩,
      (hexZ val).mpr ⟨val, fun _ _ => rfl, hsat.2⟩⟩
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
    have heq1 := allocBus_uniq (((hexX v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1⟩).trans
      ((hexX v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1⟩).symm) heq
    have heq2 := allocBus_uniq (((hexY v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.2⟩).trans
      ((hexY v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.2⟩).symm) heq1
    have heq3 := allocBus_uniq (((hexZ v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2⟩).trans
      ((hexZ v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2⟩).symm) heq2
    exact huniqZ v₁ v₂ (huniqY v₁ v₂ (huniqX v₁ v₂ heq3 hsat1.1.1 hsat2.1.1) hsat1.1.2 hsat2.1.2) hsat1.2 hsat2.2 i hi

private lemma fftForwardCore_spec (p R₁ R₂ D b w : ℕ) [Fact p.Prime] (ρ : ZMod p)
    (hR12 : R₁ * R₂ = D) (hρD : ρ ^ D = 1) (hpw : p ≤ 2 ^ w) (hR₂pos : 0 < R₂)
    (s : CircuitState) (inFull : List ℕ)
    (hLen : inFull.length = D * b) (hBnd : ∀ u ∈ inFull, u < s.nWires) :
    let res := fftForwardCore p R₁ R₂ D b w ρ hR12 s inFull hLen hBnd
    res.state.edgeCount = s.edgeCount + D * (w + b) + 4 * D * w ∧
    res.state.maxGateArity ≤ max s.maxGateArity (max (R₁ * b + R₁ * w) (max (2 * R₂ * w) (2 * w))) ∧
    ∃ gs, res.state.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
      (∀ val, GatesSat gs val →
        ∀ (k₁ : Fin R₁) (k₂ : Fin R₂),
          busVal (res.grid k₁.val k₂.val) val < p ∧
          (busVal (res.grid k₁.val k₂.val) val : ZMod p) =
            ∑ u : Fin D, (busVal ((inFull.drop (u.val * b)).take b) val : ZMod p) *
              ρ ^ (u.val * (k₂.val * R₁ + k₁.val))) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < res.state.nWires, v₁ i = v₂ i) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  dsimp only [fftForwardCore]
  set inWord : ℕ → ℕ → List ℕ := fun j₂ j₁ => (inFull.drop ((j₁ * R₂ + j₂) * b)).take b
  have hin_len : ∀ j₂ < R₂, ∀ j₁ < R₁, (inWord j₂ j₁).length = b := fun j₂ hj₂ j₁ hj₁ => by
    have h1 : j₁ * R₂ + j₂ < D := by
      have : (j₁ + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ hj₁
      nlinarith
    exact chunk_len_of_mul hLen h1
  have hin_bnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ inWord j₂ j₁, u < s.nWires := fun _ _ _ _ u hu =>
    hBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  set L1 := runDftLoop p R₂ R₁ b w ((ρ ^ R₂).val) 1 s inWord hin_len hin_bnd
  set L2 := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) L1.state
    (fun k₁ j₂ => L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => L1.hlen j₂ hj₂ k₁ hk₁)
    (fun k₁ hk₁ j₂ hj₂ u hu => L1.hbnd j₂ hj₂ k₁ hk₁ u hu)
  set L3 := runDftLoop p R₁ R₂ w w ((ρ ^ R₁).val) 1 L2.state L2.grid L2.hlen L2.hbnd
  have h1 := runDftLoop_spec p R₂ R₁ b w ((ρ ^ R₂).val) 1 s inWord hin_len hin_bnd
  have h2 := runTwiddleLoop_spec p R₁ R₂ w (fun k₁ j₂ => (ρ ^ (k₁ * j₂)).val) L1.state
    (fun k₁ j₂ => L1.grid j₂ k₁) (fun k₁ hk₁ j₂ hj₂ => L1.hlen j₂ hj₂ k₁ hk₁)
    (fun k₁ hk₁ j₂ hj₂ u hu => L1.hbnd j₂ hj₂ k₁ hk₁ u hu)
  have h3 := runDftLoop_spec p R₁ R₂ w w ((ρ ^ R₁).val) 1 L2.state L2.grid L2.hlen L2.hbnd
  obtain ⟨g1, hg1, hind1, hex1, hval1, huniq1⟩ := h1.2.2 hp_pos hpw
  obtain ⟨g2, hg2, hind2, hex2, hval2, huniq2⟩ := h2.2.2 hp_pos hpw hR₂pos
  obtain ⟨g3, hg3, hind3, hex3, hval3, huniq3⟩ := h3.2.2 hp_pos hpw
  refine ⟨?_, ?_, g1 ++ g2 ++ g3, by rw [hg3, hg2, hg1]; simp [List.append_assoc], ?_, ?_, ?_, ?_⟩
  · have he1 : R₂ * (R₁ * b + R₁ * w) = D * (w + b) := by
      calc R₂ * (R₁ * b + R₁ * w) = (R₁ * R₂) * (w + b) := by ring
        _ = D * (w + b) := by rw [hR12]
    have he2 : R₁ * R₂ * (2 * w) = 2 * D * w := by rw [hR12]; ring
    have he3 : R₁ * (R₂ * w + R₂ * w) = 2 * D * w := by
      calc R₁ * (R₂ * w + R₂ * w) = 2 * (R₁ * R₂) * w := by ring
        _ = 2 * D * w := by rw [hR12]
    have e1 : L1.state.edgeCount = s.edgeCount + D * (w + b) := by simpa [L1, he1] using h1.1
    have e2 : L2.state.edgeCount = L1.state.edgeCount + 2 * D * w := by simpa [L2, he2] using h2.1
    have e3 : L3.state.edgeCount = L2.state.edgeCount + 2 * D * w := by simpa [L3, he3] using h3.1
    have h4D : 4 * D * w = 2 * D * w + 2 * D * w := by ring
    change L3.state.edgeCount = s.edgeCount + D * (w + b) + 4 * D * w
    omega
  · have h2r : R₂ * w + R₂ * w = 2 * R₂ * w := by ring
    have m1 : L1.state.maxGateArity ≤ max s.maxGateArity (R₁ * b + R₁ * w) := h1.2.1
    have m2 : L2.state.maxGateArity ≤ max L1.state.maxGateArity (2 * w) := h2.2.1
    have m3 : L3.state.maxGateArity ≤ max L2.state.maxGateArity (2 * R₂ * w) := by
      simpa [L3, h2r] using h3.2.1
    change L3.state.maxGateArity ≤ _
    omega
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with (h | h) | h; exact hind1 g h; exact hind2 g h; exact hind3 g h
  · intro val
    obtain ⟨v1, hv1_eq, hv1_sat⟩ := hex1 val
    obtain ⟨v2, hv2_eq, hv2_sat⟩ := hex2 v1
    obtain ⟨v3, hv3_eq, hv3_sat⟩ := hex3 v2
    refine ⟨v3, fun i hi =>
      (hv3_eq i (lt_of_lt_of_le hi (le_trans L1.hnWires L2.hnWires))).trans
        ((hv2_eq i (lt_of_lt_of_le hi L1.hnWires)).trans (hv1_eq i hi)), ?_⟩
    rw [gatesSat_append, gatesSat_append]
    exact ⟨⟨gatesSat_pres_of_agree hg1 (fun i hi => (hv3_eq i (lt_of_lt_of_le hi L2.hnWires)).trans (hv2_eq i hi)) hv1_sat,
      gatesSat_pres_of_agree hg2 hv3_eq hv2_sat⟩, hv3_sat⟩
  · intro val hsat k₁ k₂
    rw [gatesSat_append, gatesSat_append] at hsat
    refine ⟨(hval3 val hsat.2 k₁.val k₁.isLt k₂).1, ?_⟩
    rw [cooley_tukey_dft hR12 ρ hρD (fun u : Fin D => (busVal ((inFull.drop (u.val * b)).take b) val : ZMod p)) k₁ k₂]
    have h3v := (hval3 val hsat.2 k₁.val k₁.isLt k₂).2
    rw [h3v, ZMod.natCast_mod]
    simp only [one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    apply Finset.sum_congr rfl; intro j₂ _
    congr 1
    have h2v := (hval2 val hsat.1.2 k₁.val k₁.isLt j₂.val j₂.isLt).2
    rw [h2v, ZMod.natCast_mod]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    congr 1
    have h1v := (hval1 val hsat.1.1 j₂.val j₂.isLt k₁).2
    rw [h1v, ZMod.natCast_mod]
    simp only [one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
    exact huniq3 v₁ v₂ (huniq2 v₁ v₂ (huniq1 v₁ v₂ heq hsat1.1.1 hsat2.1.1) hsat1.1.2 hsat2.1.2) hsat1.2 hsat2.2 i hi

private lemma fftMulInvCore_spec (p R₁ R₂ D w : ℕ) [Fact p.Prime] (η D_inv : ZMod p)
    (hR12 : R₁ * R₂ = D) (hpw : p ≤ 2 ^ w) (hR₂pos : 0 < R₂)
    (s : CircuitState) (xHat yHat : ℕ → ℕ → List ℕ)
    (hxLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (xHat k₁ k₂).length = w)
    (hyLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (yHat k₁ k₂).length = w)
    (hxBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ xHat k₁ k₂, u < s.nWires)
    (hyBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ yHat k₁ k₂, u < s.nWires) :
    let res := fftMulInvCore p R₁ R₂ w η D_inv s xHat yHat hxLen hyLen hxBnd hyBnd
    res.state.edgeCount = s.edgeCount + 9 * D * w ∧
    res.state.maxGateArity ≤ max s.maxGateArity (max (2 * R₂ * w) (max (2 * R₁ * w) (3 * w))) ∧
    ∃ gs, res.state.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool,
        (∀ k₁ < R₁, ∀ k₂ < R₂, busVal (xHat k₁ k₂) val < p ∧ busVal (yHat k₁ k₂) val < p) →
        ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
      (∀ val, GatesSat gs val →
        ∀ (j₂ : Fin R₂) (j₁ : Fin R₁),
          busVal (res.grid j₂.val j₁.val) val < p ∧
          (busVal (res.grid j₂.val j₁.val) val : ZMod p) =
            D_inv * ∑ k₁ : Fin R₁, η ^ (k₁.val * j₂.val) *
              (∑ k₂ : Fin R₂, ((busVal (xHat k₁.val k₂.val) val : ZMod p) *
                (busVal (yHat k₁.val k₂.val) val : ZMod p)) * (η ^ R₁) ^ (k₂.val * j₂.val)) *
              (η ^ R₂) ^ (k₁.val * j₁.val)) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < res.state.nWires, v₁ i = v₂ i) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  dsimp only [fftMulInvCore]
  set L4 := runPointwiseMulLoop p R₁ R₂ w s xHat yHat hxLen hyLen hxBnd hyBnd
  set L5a := runDftLoop p R₁ R₂ w w ((η ^ R₁).val) 1 L4.state L4.grid L4.hlen L4.hbnd
  set L5b := runTwiddleLoop p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) L5a.state L5a.grid L5a.hlen L5a.hbnd
  set L5c := runDftLoop p R₂ R₁ w w ((η ^ R₂).val) D_inv.val L5b.state (fun j₂ k₁ => L5b.grid k₁ j₂)
    (fun j₂ hj₂ k₁ hk₁ => L5b.hlen k₁ hk₁ j₂ hj₂) (fun j₂ hj₂ k₁ hk₁ u hu => L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  have h4 := runPointwiseMulLoop_spec p R₁ R₂ w s xHat yHat hxLen hyLen hxBnd hyBnd
  have h5a := runDftLoop_spec p R₁ R₂ w w ((η ^ R₁).val) 1 L4.state L4.grid L4.hlen L4.hbnd
  have h5b := runTwiddleLoop_spec p R₁ R₂ w (fun k₁ j₂ => (η ^ (k₁ * j₂)).val) L5a.state L5a.grid L5a.hlen L5a.hbnd
  have h5c := runDftLoop_spec p R₂ R₁ w w ((η ^ R₂).val) D_inv.val L5b.state (fun j₂ k₁ => L5b.grid k₁ j₂)
    (fun j₂ hj₂ k₁ hk₁ => L5b.hlen k₁ hk₁ j₂ hj₂) (fun j₂ hj₂ k₁ hk₁ u hu => L5b.hbnd k₁ hk₁ j₂ hj₂ u hu)
  obtain ⟨g4, hg4, hind4, hex4, hval4, huniq4⟩ := h4.2.2 hp_pos hpw hR₂pos
  obtain ⟨g5a, hg5a, hind5a, hex5a, hval5a, huniq5a⟩ := h5a.2.2 hp_pos hpw
  obtain ⟨g5b, hg5b, hind5b, hex5b, hval5b, huniq5b⟩ := h5b.2.2 hp_pos hpw hR₂pos
  obtain ⟨g5c, hg5c, hind5c, hex5c, hval5c, huniq5c⟩ := h5c.2.2 hp_pos hpw
  refine ⟨?_, ?_, g4 ++ g5a ++ g5b ++ g5c, by rw [hg5c, hg5b, hg5a, hg4]; simp [List.append_assoc],
    ?_, ?_, ?_, ?_⟩
  · have e4' : R₁ * R₂ * (3 * w) = 3 * D * w := by rw [hR12]; ring
    have e5a' : R₁ * (R₂ * w + R₂ * w) = 2 * D * w := by
      calc R₁ * (R₂ * w + R₂ * w) = 2 * (R₁ * R₂) * w := by ring
        _ = 2 * D * w := by rw [hR12]
    have e5b' : R₁ * R₂ * (2 * w) = 2 * D * w := by rw [hR12]; ring
    have e5c' : R₂ * (R₁ * w + R₁ * w) = 2 * D * w := by
      calc R₂ * (R₁ * w + R₁ * w) = 2 * (R₁ * R₂) * w := by ring
        _ = 2 * D * w := by rw [hR12]
    have e4 : L4.state.edgeCount = s.edgeCount + 3 * D * w := by simpa [L4, e4'] using h4.1
    have e5a : L5a.state.edgeCount = L4.state.edgeCount + 2 * D * w := by simpa [L5a, e5a'] using h5a.1
    have e5b : L5b.state.edgeCount = L5a.state.edgeCount + 2 * D * w := by simpa [L5b, e5b'] using h5b.1
    have e5c : L5c.state.edgeCount = L5b.state.edgeCount + 2 * D * w := by simpa [L5c, e5c'] using h5c.1
    have h9D : 9 * D * w = 3 * D * w + 2 * D * w + 2 * D * w + 2 * D * w := by ring
    change L5c.state.edgeCount = s.edgeCount + 9 * D * w
    omega
  · have r2w : R₂ * w + R₂ * w = 2 * R₂ * w := by ring
    have r1w : R₁ * w + R₁ * w = 2 * R₁ * w := by ring
    have m4 : L4.state.maxGateArity ≤ max s.maxGateArity (3 * w) := h4.2.1
    have m5a : L5a.state.maxGateArity ≤ max L4.state.maxGateArity (2 * R₂ * w) := by simpa [L5a, r2w] using h5a.2.1
    have m5b : L5b.state.maxGateArity ≤ max L5a.state.maxGateArity (2 * w) := h5b.2.1
    have m5c : L5c.state.maxGateArity ≤ max L5b.state.maxGateArity (2 * R₁ * w) := by simpa [L5c, r1w] using h5c.2.1
    change L5c.state.maxGateArity ≤ _
    omega
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h; exact hind4 g h; exact hind5a g h; exact hind5b g h; exact hind5c g h
  · intro val hlt
    obtain ⟨v4, hv4_eq, hv4_sat⟩ := hex4 val hlt
    obtain ⟨v5a, hv5a_eq, hv5a_sat⟩ := hex5a v4
    obtain ⟨v5b, hv5b_eq, hv5b_sat⟩ := hex5b v5a
    obtain ⟨v5c, hv5c_eq, hv5c_sat⟩ := hex5c v5b
    have hv5c_5a : ∀ i < L5a.state.nWires, v5c i = v5a i := fun i hi =>
      (hv5c_eq i (lt_of_lt_of_le hi L5b.hnWires)).trans (hv5b_eq i hi)
    have hv5c_4 : ∀ i < L4.state.nWires, v5c i = v4 i := fun i hi =>
      (hv5c_5a i (lt_of_lt_of_le hi L5a.hnWires)).trans (hv5a_eq i hi)
    refine ⟨v5c, fun i hi => (hv5c_4 i (lt_of_lt_of_le hi L4.hnWires)).trans (hv4_eq i hi), ?_⟩
    simp only [gatesSat_append]
    exact ⟨⟨⟨gatesSat_pres_of_agree hg4 hv5c_4 hv4_sat,
      gatesSat_pres_of_agree hg5a hv5c_5a hv5a_sat⟩,
      gatesSat_pres_of_agree hg5b hv5c_eq hv5b_sat⟩, hv5c_sat⟩
  · intro val hsat j₂ j₁
    simp only [gatesSat_append] at hsat
    refine ⟨(hval5c val hsat.2 j₂.val j₂.isLt j₁).1, ?_⟩
    have h5cv := (hval5c val hsat.2 j₂.val j₂.isLt j₁).2
    rw [h5cv, ZMod.natCast_mod]
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, ZMod.natCast_zmod_val]
    congr 1; apply Finset.sum_congr rfl; intro k₁ _; congr 1
    have h5bv := (hval5b val hsat.1.2 k₁.val k₁.isLt j₂.val j₂.isLt).2
    rw [h5bv, ZMod.natCast_mod]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    congr 1
    have h5av := (hval5a val hsat.1.1.2 k₁.val k₁.isLt j₂).2
    rw [h5av, ZMod.natCast_mod]
    simp only [one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    apply Finset.sum_congr rfl; intro k₂ _; congr 1
    have h4v := (hval4 val hsat.1.1.1 k₁.val k₁.isLt k₂.val k₂.isLt).2
    rw [h4v, ZMod.natCast_mod, Nat.cast_mul]
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    simp only [gatesSat_append] at hsat1 hsat2
    have e4 := huniq4 v₁ v₂ heq hsat1.1.1.1 hsat2.1.1.1
    have e5a := huniq5a v₁ v₂ e4 hsat1.1.1.2 hsat2.1.1.2
    have e5b := huniq5b v₁ v₂ e5a hsat1.1.2 hsat2.1.2
    exact huniq5c v₁ v₂ e5b hsat1.2 hsat2.2 i hi

private lemma fftCarryCore_spec (K₀ D R₁ R₂ b w : ℕ) (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D)
    (hR₂pos : 0 < R₂) (hb_pos : 1 ≤ b) (hw_pos : 0 < w)
    (s : CircuitState) (cGrid : ℕ → ℕ → List ℕ) (zFull : List ℕ)
    (hcLen : ∀ j₂ < R₂, ∀ j₁ < R₁, (cGrid j₂ j₁).length = w)
    (hcBnd : ∀ j₂ < R₂, ∀ j₁ < R₁, ∀ u ∈ cGrid j₂ j₁, u < s.nWires)
    (hzLen : zFull.length = 2 * K₀ * b)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) :
    let s' := fftCarryCore K₀ D R₁ R₂ b w h2KD hR12 hR₂pos s cGrid zFull hcLen hcBnd hzLen hzBnd
    s'.edgeCount ≤ s.edgeCount + 2 * w + 2 + 2 * K₀ * (7 * (w + b) + 6) ∧
    s'.maxGateArity ≤ max s.maxGateArity 5 ∧
    s.nWires ≤ s'.nWires ∧
    ∃ gs, s'.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool,
        (∀ j < 2 * K₀, busVal (cGrid (j % R₂) (j / R₂)) val < 2 ^ w) →
        ∑ j : Fin (2 * K₀), busVal (cGrid (j.val % R₂) (j.val / R₂)) val * 2 ^ (b * j.val) =
          busVal zFull val →
        ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
      (∀ val, GatesSat gs val →
        ∑ j : Fin (2 * K₀), busVal (cGrid (j.val % R₂) (j.val / R₂)) val * 2 ^ (b * j.val) =
          busVal zFull val) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < s'.nWires, v₁ i = v₂ i) := by
  dsimp only [fftCarryCore]
  set zWord : ℕ → List ℕ := fun j => (zFull.drop (j * b)).take b
  set cConv : ℕ → List ℕ := fun j => cGrid (j % R₂) (j / R₂)
  set carryFlat := (s.allocBus ((2 * K₀ + 1) * w)).1
  set s1 := (s.allocBus ((2 * K₀ + 1) * w)).2
  set carryBus : ℕ → List ℕ := fun j => (carryFlat.drop (j * w)).take w
  have hcarChunk := yFlat_eq_flatMap_chunks s (2 * K₀ + 1) w
  have hcar0_lt : ∀ u ∈ carryBus 0, u < s1.nWires := fun u hu => (hcarChunk.2.2 0 (by omega) u hu).2
  have hclC0 := clampConstGadget_spec s1 (carryBus 0) hcar0_lt 0
  set s2 := clampConstGadget s1 (carryBus 0) hcar0_lt 0
  have hcarCL_lt : ∀ u ∈ carryBus (2 * K₀), u < s2.nWires :=
    fun u hu => lt_of_lt_of_le (hcarChunk.2.2 (2 * K₀) (by omega) u hu).2 hclC0.1.1
  have hclCL := clampConstGadget_spec s2 (carryBus (2 * K₀)) hcarCL_lt 0
  set s3 := clampConstGadget s2 (carryBus (2 * K₀)) hcarCL_lt 0
  have hs03 : s.nWires ≤ s3.nWires := le_trans (Nat.le_add_right _ _) (le_trans hclC0.1.1 hclCL.1.1)
  have hcL : ∀ j, (if j < 2 * K₀ then cConv j else List.replicate w 0).length = w := fun j => by
    split_ifs with hj
    · exact hcLen (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
        ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD))
    · simp
  have hzL : ∀ j, (if j < 2 * K₀ then zWord j else List.replicate b 0).length = b := fun j => by
    split_ifs with hj; · exact chunk_len_of_mul hzLen hj
    · simp
  have hcarL : ∀ j, (if j ≤ 2 * K₀ then carryBus j else List.replicate w 0).length = w := fun j => by
    split_ifs with hj; · exact hcarChunk.1 j (by omega)
    · simp
  have hcB : ∀ j < 2 * K₀, ∀ u ∈ (if j < 2 * K₀ then cConv j else List.replicate w 0), u < s3.nWires :=
    fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcBnd (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
        ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD)) u hu) hs03
  have hzB : ∀ j < 2 * K₀, ∀ u ∈ (if j < 2 * K₀ then zWord j else List.replicate b 0), u < s3.nWires :=
    fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hzBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) hs03
  have hcarB : ∀ j ≤ 2 * K₀, ∀ u ∈ (if j ≤ 2 * K₀ then carryBus j else List.replicate w 0), u < s3.nWires :=
    fun j hj u hu => by
      rw [ite_eq_left hj] at hu
      exact lt_of_lt_of_le (hcarChunk.2.2 j (by omega) u hu).2 (le_trans hclC0.1.1 hclCL.1.1)
  have hL6 := carryChainAux_spec w b
    (fun j => if j < 2 * K₀ then cConv j else List.replicate w 0)
    (fun j => if j < 2 * K₀ then zWord j else List.replicate b 0)
    (fun j => if j ≤ 2 * K₀ then carryBus j else List.replicate w 0)
    hcL hzL hcarL s3 (2 * K₀) hcB hzB hcarB
  set L6 := carryChainAux w b
    (fun j => if j < 2 * K₀ then cConv j else List.replicate w 0)
    (fun j => if j < 2 * K₀ then zWord j else List.replicate b 0)
    (fun j => if j ≤ 2 * K₀ then carryBus j else List.replicate w 0)
    hcL hzL hcarL s3 (2 * K₀) hcB hzB hcarB
  obtain ⟨gC0, hgC0, hindC0, hexC0, huniqC0⟩ := hclC0.1.2
  obtain ⟨gCL, hgCL, hindCL, hexCL, huniqCL⟩ := hclCL.1.2
  obtain ⟨g6, hg6, hind6, hex6, huniq6⟩ := hL6.2.2.2
  refine ⟨?_, ?_, le_trans hs03 L6.property, gC0 ++ gCL ++ g6, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen0 : (carryBus 0).length = w := hcarChunk.1 0 (by omega)
    have hlenL : (carryBus (2 * K₀)).length = w := hcarChunk.1 (2 * K₀) (by omega)
    have h2 : s2.edgeCount ≤ s.edgeCount + w + 1 := by
      simpa [s2, s1, allocBus_edgeCount, hlen0] using hclC0.2.1
    have h3 : s3.edgeCount ≤ s2.edgeCount + w + 1 := by
      simpa [s3, hlenL] using hclCL.2.1
    have h6e : L6.val.edgeCount ≤ s3.edgeCount + 2 * K₀ * (7 * (w + b) + 6) := hL6.1
    change L6.val.edgeCount ≤ _
    omega
  · have h2 : s2.maxGateArity ≤ max s.maxGateArity 1 := by
      simpa [s2, s1, allocBus_maxGateArity] using hclC0.2.2
    have h3 : s3.maxGateArity ≤ max s2.maxGateArity 1 := by simpa [s3] using hclCL.2.2
    have h6m := hL6.2.1; omega
  · rw [hg6, hgCL, hgC0]; change s.gates ++ gC0 ++ gCL ++ g6 = _; simp [List.append_assoc]
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with (h | h) | h; exact hindC0 g h; exact hindCL g h; exact hind6 g h
  · intro val hc_lt hsum
    let cVal : ℕ → ℕ := fun j => busVal (cConv j) val
    let carVal : ℕ → ℕ := Nat.rec 0 (fun j acc => (cVal j + acc) / 2 ^ b)
    have hcar_lt : ∀ j ≤ 2 * K₀, carVal j < 2 ^ w := fun j => by
      induction j with
      | zero => intro _; exact Nat.two_pow_pos w
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hcj := hc_lt j (by omega)
        change (cVal j + carVal j) / 2 ^ b < 2 ^ w
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)]
        have h2b : 2 ≤ 2 ^ b := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hb_pos)
        nlinarith
    let zCalc : ℕ → ℕ := fun j => (cVal j + carVal j) % 2 ^ b
    have htele := carry_telescoping (2 * K₀) b cVal zCalc carVal rfl
      (fun j _ => (Nat.mod_add_div (cVal j + carVal j) (2 ^ b)).symm)
    have hzSum : ∑ j : Fin (2 * K₀), busVal (zWord j.val) val * 2 ^ (b * j.val) = busVal zFull val :=
      (busVal_eq_chunk_sum hzLen val).symm
    rw [hsum, ← hzSum] at htele
    have hlt_zFull : ∑ j : Fin (2 * K₀), busVal (zWord j.val) val * 2 ^ (b * j.val) < 2 ^ (b * (2 * K₀)) := by
      rw [hzSum]; simpa [hzLen, mul_comm b (2 * K₀)] using busVal_lt zFull val
    have hcar_end : carVal (2 * K₀) = 0 := by
      rcases Nat.eq_zero_or_pos (carVal (2 * K₀)) with h0 | hpos
      · exact h0
      · have : 2 ^ (b * (2 * K₀)) ≤ carVal (2 * K₀) * 2 ^ (b * (2 * K₀)) := Nat.le_mul_of_pos_left _ hpos
        omega
    rw [hcar_end, zero_mul, add_zero] at htele
    have hzW_lt : ∀ j : Fin (2 * K₀), busVal (zWord j.val) val < 2 ^ b := fun j => by
      have hlen_j : (zWord j.val).length = b := chunk_len_of_mul hzLen j.isLt
      simpa [hlen_j] using busVal_lt (zWord j.val) val
    have hzWord_eq := congrFun (base_b_digits_injective b (2 * K₀) (fun j => busVal (zWord j.val) val)
      (fun j => zCalc j.val) hzW_lt (fun j => Nat.mod_lt _ (Nat.two_pow_pos b)) htele)
    let v1 : ℕ → Bool := fun i =>
      if i < s.nWires then val i else (carVal ((i - s.nWires) / w)).testBit ((i - s.nWires) % w)
    have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
    have hv1_car : ∀ j ≤ 2 * K₀, busVal (carryBus j) v1 = carVal j := fun j hj => by
      have hlen_j : (carryBus j).length = w := hcarChunk.1 j (by omega)
      have hmap : (carryBus j).map v1 = (List.range w).map (fun r => (carVal j).testBit r) := by
        apply List.ext_getElem; · simp [hlen_j]
        · intro r hr1 _
          have hr : r < w := by simpa [hlen_j] using hr1
          simp only [List.getElem_map, List.getElem_range, carryBus, List.getElem_take, List.getElem_drop]
          have hidx_lt : j * w + r < (2 * K₀ + 1) * w := by
            calc j * w + r < j * w + w := by omega
              _ = (j + 1) * w := by ring
              _ ≤ (2 * K₀ + 1) * w := Nat.mul_le_mul_right w (by omega)
          rw [allocBus_getElem ((2 * K₀ + 1) * w) s (j * w + r) hidx_lt]
          simp only [v1, show ¬ (s.nWires + (j * w + r) < s.nWires) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [mul_comm j w, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit w (carVal j) (hcar_lt j hj)
    obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hexC0 v1).mp (hv1_car 0 (Nat.zero_le _))
    obtain ⟨v3, hv3_eq, hv3_sat⟩ := (hexCL v2).mp (by
      change busVal (carryBus (2 * K₀)) v2 = 0
      rw [busVal_congr (fun u hu => hv2_eq u (hcarChunk.2.2 (2 * K₀) (by omega) u hu).2),
          hv1_car (2 * K₀) le_rfl, hcar_end])
    have hv3_1 : ∀ i < s1.nWires, v3 i = v1 i := fun i hi =>
      (hv3_eq i (lt_of_lt_of_le hi hclC0.1.1)).trans (hv2_eq i hi)
    have hv3_0 : ∀ i < s.nWires, v3 i = val i := fun i hi =>
      (hv3_1 i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi)
    have hL6_cond : ∀ j < 2 * K₀,
        busVal (if j < 2 * K₀ then cConv j else List.replicate w 0) v3 +
        busVal (if j ≤ 2 * K₀ then carryBus j else List.replicate w 0) v3 =
        busVal (if j < 2 * K₀ then zWord j else List.replicate b 0) v3 +
        2 ^ b * busVal (if j + 1 ≤ 2 * K₀ then carryBus (j + 1) else List.replicate w 0) v3 := by
      intro j hj
      simp only [ite_eq_left hj, ite_eq_left (le_of_lt hj), ite_eq_left (show j + 1 ≤ 2 * K₀ by omega)]
      have hjD : j < D := lt_of_lt_of_le hj h2KD
      rw [busVal_congr (fun u hu => hv3_0 u (hcBnd (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
            ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact hjD)) u hu)),
          busVal_congr (fun u hu => hv3_1 u (hcarChunk.2.2 j (by omega) u hu).2),
          busVal_congr (fun u hu => hv3_1 u (hcarChunk.2.2 (j + 1) (by omega) u hu).2),
          busVal_congr (fun u hu => hv3_0 u (hzBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))]
      rw [hv1_car j (le_of_lt hj), hv1_car (j + 1) (by omega), hzWord_eq ⟨j, hj⟩]
      exact (Nat.mod_add_div (cVal j + carVal j) (2 ^ b)).symm
    obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex6 v3).mp hL6_cond
    refine ⟨v4, fun i hi => (hv4_eq i (lt_of_lt_of_le hi hs03)).trans (hv3_0 i hi), ?_⟩
    rw [gatesSat_append, gatesSat_append]
    exact ⟨⟨gatesSat_pres_of_agree hgC0 (fun i hi => (hv4_eq i (lt_of_lt_of_le hi hclCL.1.1)).trans (hv3_eq i hi)) hv2_sat,
      gatesSat_pres_of_agree hgCL hv4_eq hv3_sat⟩, hv4_sat⟩
  · intro val hsat
    rw [gatesSat_append, gatesSat_append] at hsat
    have hc0 : busVal (carryBus 0) val = 0 := (hexC0 val).mpr ⟨val, fun _ _ => rfl, hsat.1.1⟩
    have hcL : busVal (carryBus (2 * K₀)) val = 0 := (hexCL val).mpr ⟨val, fun _ _ => rfl, hsat.1.2⟩
    have hch := (hex6 val).mpr ⟨val, fun _ _ => rfl, hsat.2⟩
    have htele := carry_telescoping (2 * K₀) b (fun j => busVal (cConv j) val)
      (fun j => busVal (zWord j) val) (fun j => busVal (carryBus j) val) hc0 (fun j hj => by
        have h := hch j hj
        simpa only [ite_eq_left hj, ite_eq_left (le_of_lt hj), ite_eq_left (show j + 1 ≤ 2 * K₀ by omega)] using h)
    rw [hcL, zero_mul, add_zero, ← busVal_eq_chunk_sum hzLen val] at htele
    exact htele
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
    have hcar_eq : ∀ j ≤ 2 * K₀, busVal (carryBus j) v₁ = busVal (carryBus j) v₂ := fun j => by
      induction j with
      | zero =>
        intro _
        exact ((hexC0 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1⟩).trans
          ((hexC0 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1⟩).symm
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have h1 := (hex6 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2⟩ j (by omega)
        have h2 := (hex6 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2⟩ j (by omega)
        simp only [ite_eq_left (show j < 2 * K₀ by omega), ite_eq_left (show j ≤ 2 * K₀ by omega),
          ite_eq_left hj] at h1 h2
        have hjD : j < D := lt_of_lt_of_le (by omega) h2KD
        have hc_eq : busVal (cConv j) v₁ = busVal (cConv j) v₂ :=
          busVal_congr (fun u hu => heq u (hcBnd (j % R₂) (Nat.mod_lt j hR₂pos) (j / R₂)
            ((Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact hjD)) u hu))
        have hz_eq : busVal (zWord j) v₁ = busVal (zWord j) v₂ :=
          busVal_congr (fun u hu => heq u (hzBnd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (by omega)
    have heq1 : ∀ j < s1.nWires, v₁ j = v₂ j := fun j hj => by
      by_cases h0 : j < s.nWires
      · exact heq j h0
      · have hj_lt : j - s.nWires < (2 * K₀ + 1) * w := by change j < s.nWires + (2 * K₀ + 1) * w at hj; omega
        set idx := (j - s.nWires) / w
        set r := (j - s.nWires) % w
        have hidx_le : idx ≤ 2 * K₀ := by have := (Nat.div_lt_iff_lt_mul hw_pos).mpr hj_lt; omega
        have hr : r < w := Nat.mod_lt _ hw_pos
        have hkr_eq : idx * w + r = j - s.nWires := by rw [mul_comm]; exact Nat.div_add_mod _ _
        have hjeq : j = (carryBus idx)[r]'(by rw [hcarChunk.1 idx (by omega)]; exact hr) := by
          simp only [carryBus, List.getElem_take, List.getElem_drop]
          rw [allocBus_getElem ((2 * K₀ + 1) * w) s (idx * w + r) (by omega)]; omega
        have hbv := hcar_eq idx hidx_le
        rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hbv
        have hbit := congrFun (bitsToNat_injective (carryBus idx).length hbv)
          ⟨r, by rw [hcarChunk.1 idx (by omega)]; exact hr⟩
        rw [hjeq]; simpa [List.get_eq_getElem] using hbit
    exact huniq6 v₁ v₂ (huniqCL v₁ v₂ (huniqC0 v₁ v₂ heq1 hsat1.1.1 hsat2.1.1) hsat1.1.2 hsat2.1.2) hsat1.2 hsat2.2 i hi

/-! ### Pipeline Specification and Proposition 1 (`fftMulGadget_spec`, `mulGadget_spec`) -/

private lemma fftMulPipeline_spec (p K₀ D R₁ R₂ b w : ℕ) [Fact p.Prime] (ρ D_inv : ZMod p)
    (h2KD : 2 * K₀ ≤ D) (hR12 : R₁ * R₂ = D) (hR₁pos : 0 < R₁) (hR₂pos : 0 < R₂)
    (hK₀pos : 1 ≤ K₀) (hb_pos : 1 ≤ b) (hb_le_w : b ≤ w)
    (hρ : IsPrimitiveRoot ρ D) (hD_inv : (D : ZMod p) * D_inv = 1)
    (hp_gt : K₀ * 2 ^ (2 * b) < p) (hpw : p ≤ 2 ^ w)
    (s : CircuitState) (xFull yFull zFull : List ℕ)
    (hxLen : xFull.length = D * b) (hyLen : yFull.length = D * b) (hzLen : zFull.length = 2 * K₀ * b)
    (hxBnd : ∀ u ∈ xFull, u < s.nWires) (hyBnd : ∀ u ∈ yFull, u < s.nWires)
    (hzBnd : ∀ u ∈ zFull, u < s.nWires) :
    let s' := fftMulPipeline p K₀ D R₁ R₂ b w ρ ρ⁻¹ D_inv h2KD hR12 hR₂pos s
      xFull yFull zFull hxLen hyLen hzLen hxBnd hyBnd hzBnd
    s'.edgeCount ≤ s.edgeCount + 2 * D * (w + b) + 17 * D * w + 2 * w + 2 + 2 * K₀ * (7 * (w + b) + 6) ∧
    s'.maxGateArity ≤ max s.maxGateArity (max (R₁ * b + R₁ * w) (max (2 * R₂ * w) (max (2 * R₁ * w) (max (3 * w) 5)))) ∧
    s.nWires ≤ s'.nWires ∧
    ∃ gs, s'.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool,
        (∀ u : Fin D, K₀ ≤ u.val → busVal ((xFull.drop (u.val * b)).take b) val = 0 ∧
          busVal ((yFull.drop (u.val * b)).take b) val = 0) →
        ((∑ u : Fin K₀, busVal ((xFull.drop (u.val * b)).take b) val * 2 ^ (b * u.val)) *
         (∑ v : Fin K₀, busVal ((yFull.drop (v.val * b)).take b) val * 2 ^ (b * v.val)) = busVal zFull val ↔
         ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val')) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < s'.nWires, v₁ i = v₂ i) := by
  have hDpos : 0 < D := by rw [← hR12]; exact Nat.mul_pos hR₁pos hR₂pos
  have hηD : (ρ⁻¹ : ZMod p) ^ D = 1 := by rw [inv_pow, hρ.pow_eq_one, inv_one]
  dsimp only [fftMulPipeline]
  set fx := fftForwardCore p R₁ R₂ D b w ρ hR12 s xFull hxLen hxBnd
  have hyBnd1 : ∀ u ∈ yFull, u < fx.state.nWires := fun u hu => lt_of_lt_of_le (hyBnd u hu) fx.hnWires
  set fy := fftForwardCore p R₁ R₂ D b w ρ hR12 fx.state yFull hyLen hyBnd1
  have hfxBnd2 : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ fx.grid k₁ k₂, u < fy.state.nWires :=
    fun k₁ hk₁ k₂ hk₂ u hu => lt_of_lt_of_le (fx.hbnd k₁ hk₁ k₂ hk₂ u hu) fy.hnWires
  set inv := fftMulInvCore p R₁ R₂ w ρ⁻¹ D_inv fy.state fx.grid fy.grid fx.hlen fy.hlen hfxBnd2 fy.hbnd
  have hs0inv : s.nWires ≤ inv.state.nWires := le_trans fx.hnWires (le_trans fy.hnWires inv.hnWires)
  have hzBnd3 : ∀ u ∈ zFull, u < inv.state.nWires := fun u hu => lt_of_lt_of_le (hzBnd u hu) hs0inv
  have hfx := fftForwardCore_spec p R₁ R₂ D b w ρ hR12 hρ.pow_eq_one hpw hR₂pos s xFull hxLen hxBnd
  have hfy := fftForwardCore_spec p R₁ R₂ D b w ρ hR12 hρ.pow_eq_one hpw hR₂pos fx.state yFull hyLen hyBnd1
  have hinv := fftMulInvCore_spec p R₁ R₂ D w ρ⁻¹ D_inv hR12 hpw hR₂pos fy.state fx.grid fy.grid fx.hlen fy.hlen hfxBnd2 fy.hbnd
  have hcar := fftCarryCore_spec K₀ D R₁ R₂ b w h2KD hR12 hR₂pos hb_pos (by omega) inv.state inv.grid zFull inv.hlen inv.hbnd hzLen hzBnd3
  obtain ⟨gfx, hgfx, hindfx, hexfx, hvalfx, huniqfx⟩ := hfx.2.2
  obtain ⟨gfy, hgfy, hindfy, hexfy, hvalfy, huniqfy⟩ := hfy.2.2
  obtain ⟨ginv, hginv, hindinv, hexinv, hvalinv, huniqinv⟩ := hinv.2.2
  obtain ⟨gcar, hgcar, hindcar, hexcar, hvalcar, huniqcar⟩ := hcar.2.2.2
  -- Key algebraic identity: any assignment satisfying `gfx, gfy, ginv` with zero-padded high words
  -- recovers `linConv K₀ xW yW j` in `inv.grid (j % R₂) (j / R₂)`.
  have hconv : ∀ (val : ℕ → Bool),
      (∀ u : Fin D, K₀ ≤ u.val → busVal ((xFull.drop (u.val * b)).take b) val = 0 ∧
        busVal ((yFull.drop (u.val * b)).take b) val = 0) →
      GatesSat gfx val → GatesSat gfy val → GatesSat ginv val →
      ∀ j < D,
        busVal (inv.grid (j % R₂) (j / R₂)) val =
          linConv K₀ (fun u : Fin K₀ => busVal ((xFull.drop (u.val * b)).take b) val)
            (fun v : Fin K₀ => busVal ((yFull.drop (v.val * b)).take b) val) j := by
    intro val hzero h1 h2 h3 j hj
    let xW : Fin K₀ → ℕ := fun u => busVal ((xFull.drop (u.val * b)).take b) val
    let yW : Fin K₀ → ℕ := fun v => busVal ((yFull.drop (v.val * b)).take b) val
    let xPadZ : Fin D → ZMod p := fun u => if h : u.val < K₀ then (xW ⟨u.val, h⟩ : ZMod p) else 0
    let yPadZ : Fin D → ZMod p := fun v => if h : v.val < K₀ then (yW ⟨v.val, h⟩ : ZMod p) else 0
    have hxEq : ∀ u : Fin D, (busVal ((xFull.drop (u.val * b)).take b) val : ZMod p) = xPadZ u := fun u => by
      dsimp only [xPadZ]; by_cases hu : u.val < K₀
      · rw [dite_eq_left hu]
      · rw [dite_eq_right hu, (hzero u (by omega)).1]; simp
    have hyEq : ∀ v : Fin D, (busVal ((yFull.drop (v.val * b)).take b) val : ZMod p) = yPadZ v := fun v => by
      dsimp only [yPadZ]; by_cases hv : v.val < K₀
      · rw [dite_eq_left hv]
      · rw [dite_eq_right hv, (hzero v (by omega)).2]; simp
    let j₁ : Fin R₁ := ⟨j / R₂, (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact hj)⟩
    let j₂ : Fin R₂ := ⟨j % R₂, Nat.mod_lt j hR₂pos⟩
    have hj_decomp : j₁.val * R₂ + j₂.val = j := by dsimp [j₁, j₂]; rw [mul_comm]; exact Nat.div_add_mod j R₂
    have hZ : (busVal (inv.grid j₂.val j₁.val) val : ZMod p) = (linConv K₀ xW yW j : ZMod p) := by
      have hidft := idft_pointwise_mul_eq_linConv hDpos h2KD hρ hD_inv xW yW ⟨j, hj⟩
      dsimp only at hidft
      rw [← hidft]
      have hct := cooley_tukey_idft hR12 ρ⁻¹ hηD
        (fun k => (∑ u : Fin D, xPadZ u * ρ ^ (u.val * k.val)) *
          (∑ v : Fin D, yPadZ v * ρ ^ (v.val * k.val))) j₁ j₂
      rw [hj_decomp] at hct
      rw [hct, (hvalinv val h3 j₂ j₁).2]
      congr 1; apply Finset.sum_congr rfl; intro k₁ _; congr 2
      apply Finset.sum_congr rfl; intro k₂ _; congr 1
      rw [(hvalfx val h1 k₁ k₂).2, (hvalfy val h2 k₁ k₂).2]
      simp_rw [hxEq, hyEq]; rfl
    have hlt_lhs := (hvalinv val h3 j₂ j₁).1
    have hlt_rhs : linConv K₀ xW yW j < p := by
      have hxlt : ∀ u : Fin K₀, xW u < 2 ^ b := fun u => by
        simpa [chunk_len_of_mul hxLen (lt_of_lt_of_le u.isLt (by omega))] using
          busVal_lt ((xFull.drop (u.val * b)).take b) val
      have hylt : ∀ v : Fin K₀, yW v < 2 ^ b := fun v => by
        simpa [chunk_len_of_mul hyLen (lt_of_lt_of_le v.isLt (by omega))] using
          busVal_lt ((yFull.drop (v.val * b)).take b) val
      exact lt_trans (lt_of_le_of_lt (linConv_le_bound K₀ b xW yW hxlt hylt j)
        (K₀_mul_pred_sq_lt K₀ b hK₀pos hb_pos)) hp_gt
    have hmod : busVal (inv.grid j₂.val j₁.val) val % p = linConv K₀ xW yW j % p :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
    rwa [Nat.mod_eq_of_lt hlt_lhs, Nat.mod_eq_of_lt hlt_rhs] at hmod
  refine ⟨?_, ?_, le_trans hs0inv hcar.2.2.1, gfx ++ gfy ++ ginv ++ gcar,
    by rw [hgcar, hginv, hgfy, hgfx]; simp [List.append_assoc], ?_, ?_, ?_⟩
  · have e1 : fx.state.edgeCount = s.edgeCount + D * (w + b) + 4 * D * w := hfx.1
    have e2 : fy.state.edgeCount = fx.state.edgeCount + D * (w + b) + 4 * D * w := hfy.1
    have e3 : inv.state.edgeCount = fy.state.edgeCount + 9 * D * w := hinv.1
    have e4 := hcar.1
    have hsum_e : 2 * D * (w + b) + 17 * D * w =
        D * (w + b) + 4 * D * w + (D * (w + b) + 4 * D * w) + 9 * D * w := by ring
    exact le_trans e4 (by omega)
  · have m1 : fx.state.maxGateArity ≤ max s.maxGateArity (max (R₁ * b + R₁ * w) (max (2 * R₂ * w) (2 * w))) := hfx.2.1
    have m2 : fy.state.maxGateArity ≤ max fx.state.maxGateArity (max (R₁ * b + R₁ * w) (max (2 * R₂ * w) (2 * w))) := hfy.2.1
    have m3 : inv.state.maxGateArity ≤ max fy.state.maxGateArity (max (2 * R₂ * w) (max (2 * R₁ * w) (3 * w))) := hinv.2.1
    have m4 := hcar.2.1
    have h23 : 2 * w ≤ 3 * w := by omega
    refine le_trans m4 (max_le (le_trans m3 (max_le (le_trans m2 (max_le (le_trans m1 ?_) ?_)) ?_)) ?_)
    · exact max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          (le_trans h23 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
    · exact max_le (le_trans (le_max_left _ _) (le_max_right _ _))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          (le_trans h23 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    · exact max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h; exact hindfx g h; exact hindfy g h; exact hindinv g h; exact hindcar g h
  · intro val hzero
    constructor
    · intro hmul
      obtain ⟨v1, hv1_eq, hv1_sat⟩ := hexfx val
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := hexfy v1
      have hlt_p : ∀ k₁ < R₁, ∀ k₂ < R₂, busVal (fx.grid k₁ k₂) v2 < p ∧ busVal (fy.grid k₁ k₂) v2 < p :=
        fun k₁ hk₁ k₂ hk₂ => by
          rw [busVal_congr (fun u hu => hv2_eq u (fx.hbnd k₁ hk₁ k₂ hk₂ u hu))]
          exact ⟨(hvalfx v1 hv1_sat ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩).1, (hvalfy v2 hv2_sat ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩).1⟩
      obtain ⟨v3, hv3_eq, hv3_sat⟩ := hexinv v2 hlt_p
      have hv3_1 : ∀ i < fx.state.nWires, v3 i = v1 i := fun i hi =>
        (hv3_eq i (lt_of_lt_of_le hi fy.hnWires)).trans (hv2_eq i hi)
      have hv3_0 : ∀ i < s.nWires, v3 i = val i := fun i hi =>
        (hv3_1 i (lt_of_lt_of_le hi fx.hnWires)).trans (hv1_eq i hi)
      have h1_v3 := gatesSat_pres_of_agree hgfx hv3_1 hv1_sat
      have h2_v3 := gatesSat_pres_of_agree hgfy hv3_eq hv2_sat
      have hzero_v3 : ∀ u : Fin D, K₀ ≤ u.val → busVal ((xFull.drop (u.val * b)).take b) v3 = 0 ∧
          busVal ((yFull.drop (u.val * b)).take b) v3 = 0 := fun u hu => by
        rw [busVal_congr (fun w hw => hv3_0 w (hxBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))),
            busVal_congr (fun w hw => hv3_0 w (hyBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))]
        exact hzero u hu
      have hconv_v3 := hconv v3 hzero_v3 h1_v3 h2_v3 hv3_sat
      have hc_lt : ∀ j < 2 * K₀, busVal (inv.grid (j % R₂) (j / R₂)) v3 < 2 ^ w := fun j hj =>
        lt_of_lt_of_le (hvalinv v3 hv3_sat ⟨j % R₂, Nat.mod_lt j hR₂pos⟩
          ⟨j / R₂, (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by rw [hR12]; exact lt_of_lt_of_le hj h2KD)⟩).1 hpw
      have hsum_v3 : ∑ j : Fin (2 * K₀), busVal (inv.grid (j.val % R₂) (j.val / R₂)) v3 * 2 ^ (b * j.val) =
          busVal zFull v3 := by
        have hrew : ∀ j : Fin (2 * K₀), busVal (inv.grid (j.val % R₂) (j.val / R₂)) v3 =
            linConv K₀ (fun u : Fin K₀ => busVal ((xFull.drop (u.val * b)).take b) v3)
              (fun v : Fin K₀ => busVal ((yFull.drop (v.val * b)).take b) v3) j.val :=
          fun j => hconv_v3 j.val (lt_of_lt_of_le j.isLt h2KD)
        simp_rw [hrew, ← wordSum_mul_eq_linConv]
        rw [busVal_congr (fun w hw => hv3_0 w (hzBnd w hw))]
        have hxA : ∀ u : Fin K₀, busVal ((xFull.drop (u.val * b)).take b) v3 =
            busVal ((xFull.drop (u.val * b)).take b) val := fun u =>
          busVal_congr (fun w hw => hv3_0 w (hxBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
        have hyA : ∀ v : Fin K₀, busVal ((yFull.drop (v.val * b)).take b) v3 =
            busVal ((yFull.drop (v.val * b)).take b) val := fun v =>
          busVal_congr (fun w hw => hv3_0 w (hyBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
        simp_rw [hxA, hyA]; exact hmul
      obtain ⟨v4, hv4_eq, hv4_sat⟩ := hexcar v3 hc_lt hsum_v3
      refine ⟨v4, fun i hi => (hv4_eq i (lt_of_lt_of_le hi hs0inv)).trans (hv3_0 i hi), ?_⟩
      simp only [gatesSat_append]
      exact ⟨⟨⟨gatesSat_pres_of_agree hgfx (fun i hi => (hv4_eq i (lt_of_lt_of_le hi (le_trans fy.hnWires inv.hnWires))).trans (hv3_1 i hi)) hv1_sat,
        gatesSat_pres_of_agree hgfy (fun i hi => (hv4_eq i (lt_of_lt_of_le hi inv.hnWires)).trans (hv3_eq i hi)) hv2_sat⟩,
        gatesSat_pres_of_agree hginv hv4_eq hv3_sat⟩, hv4_sat⟩
    · rintro ⟨v4, hv4_old, hsat⟩
      simp only [gatesSat_append] at hsat
      have hzero_v4 : ∀ u : Fin D, K₀ ≤ u.val → busVal ((xFull.drop (u.val * b)).take b) v4 = 0 ∧
          busVal ((yFull.drop (u.val * b)).take b) v4 = 0 := fun u hu => by
        rw [busVal_congr (fun w hw => hv4_old w (hxBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))),
            busVal_congr (fun w hw => hv4_old w (hyBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))]
        exact hzero u hu
      have hconv_v4 := hconv v4 hzero_v4 hsat.1.1.1 hsat.1.1.2 hsat.1.2
      have hsum_v4 := hvalcar v4 hsat.2
      have hrew : ∀ j : Fin (2 * K₀), busVal (inv.grid (j.val % R₂) (j.val / R₂)) v4 =
          linConv K₀ (fun u : Fin K₀ => busVal ((xFull.drop (u.val * b)).take b) v4)
            (fun v : Fin K₀ => busVal ((yFull.drop (v.val * b)).take b) v4) j.val :=
        fun j => hconv_v4 j.val (lt_of_lt_of_le j.isLt h2KD)
      simp_rw [hrew, ← wordSum_mul_eq_linConv] at hsum_v4
      have hxA : ∀ u : Fin K₀, busVal ((xFull.drop (u.val * b)).take b) v4 =
          busVal ((xFull.drop (u.val * b)).take b) val := fun u =>
        busVal_congr (fun w hw => hv4_old w (hxBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      have hyA : ∀ v : Fin K₀, busVal ((yFull.drop (v.val * b)).take b) v4 =
          busVal ((yFull.drop (v.val * b)).take b) val := fun v =>
        busVal_congr (fun w hw => hv4_old w (hyBnd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      simp_rw [hxA, hyA] at hsum_v4
      rw [busVal_congr (fun w hw => hv4_old w (hzBnd w hw))] at hsum_v4
      exact hsum_v4
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    simp only [gatesSat_append] at hsat1 hsat2
    have e1 := huniqfx v₁ v₂ heq hsat1.1.1.1 hsat2.1.1.1
    have e2 := huniqfy v₁ v₂ e1 hsat1.1.1.2 hsat2.1.1.2
    have e3 := huniqinv v₁ v₂ e2 hsat1.1.2 hsat2.1.2
    exact huniqcar v₁ v₂ e3 hsat1.2 hsat2.2 i hi


private lemma fftMul_edge_bound {D K₀ b w W e0 e1 e2 : ℕ}
    (hDpos : 0 < D) (h2KD : 2 * K₀ ≤ D) (hb_pos : 1 ≤ b)
    (hpad : e1 ≤ e0 + 2 * (D * b - W) + (2 * K₀ * b - 2 * W) + 3)
    (hpipe : e2 ≤ e1 + 2 * D * (w + b) + 17 * D * w + 2 * w + 2 + 2 * K₀ * (7 * (w + b) + 6)) :
    e2 ≤ e0 + 36 * D * (w + b) + 20 * W + 30 := by
  have hDw : D * w ≤ D * (w + b) := Nat.mul_le_mul_left D (Nat.le_add_right w b)
  have hDb : D * b ≤ D * (w + b) := Nat.mul_le_mul_left D (Nat.le_add_left b w)
  have hwb : D * w + D * b = D * (w + b) := by ring
  have h2K : 2 * K₀ * (w + b) ≤ D * (w + b) := Nat.mul_le_mul_right (w + b) h2KD
  have h2Kb : 2 * K₀ * b ≤ D * b := Nat.mul_le_mul_right b h2KD
  have hD : D ≤ D * (w + b) := Nat.le_mul_of_pos_right D (by omega)
  have hw : w ≤ D * (w + b) := le_trans (Nat.le_mul_of_pos_left w hDpos) hDw
  have hsub1 : D * b - W ≤ D * b := Nat.sub_le _ _
  have hsub2 : 2 * K₀ * b - 2 * W ≤ 2 * K₀ * b := Nat.sub_le _ _
  have h1 : 2 * D * (w + b) = 2 * (D * (w + b)) := by ring
  have h2 : 17 * D * w = 17 * (D * w) := by ring
  have h3 : 2 * K₀ * (7 * (w + b) + 6) = 7 * (2 * K₀ * (w + b)) + 6 * (2 * K₀) := by ring
  have h4 : 36 * D * (w + b) = 36 * (D * (w + b)) := by ring
  omega

private lemma fftMul_arity_bound {R₁ R₂ b w a0 a1 a2 : ℕ}
    (hR12 : R₁ ≤ R₂) (hb_le_w : b ≤ w)
    (hpad : a1 ≤ max a0 1)
    (hpipe : a2 ≤ max a1 (max (R₁ * b + R₁ * w) (max (2 * R₂ * w) (max (2 * R₁ * w) (max (3 * w) 5))))) :
    a2 ≤ max a0 (max (2 * R₂ * w) (max (3 * w) 5)) := by
  have h1a : R₁ * b + R₁ * w ≤ 2 * R₂ * w := by nlinarith
  have h1c : 2 * R₁ * w ≤ 2 * R₂ * w := by nlinarith
  omega

/-- **Proposition 1 (`prop:fft-mul`)**: Exact unit-multiplicity semantics, `O(W)` edge count,
and `O(√(W log W))` max gate arity of `fftMulGadget`. -/
theorem fftMulGadget_spec (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (F : FFTPrimeData xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    let s' := fftMulGadget s xs ys zs hW F hxy hxz hxs hys hzs
    ExtendsUniquely s s' (fun val => busVal xs val * busVal ys val = busVal zs val) ∧
    s'.edgeCount ≤ s.edgeCount + 36 * (FFTParams xs.length).D * (F.w + (FFTParams xs.length).b) + 20 * xs.length + 30 ∧
    s'.maxGateArity ≤ max s.maxGateArity (max (2 * (FFTParams xs.length).R₂ * F.w) (max (3 * F.w) 5)) := by
  have hb4 : 4 ≤ (FFTParams xs.length).b := FFTParams.b_ge_four hW
  have hK₀pos : 1 ≤ (FFTParams xs.length).K₀ := FFTParams.K₀_pos hW
  have h2KD : 2 * (FFTParams xs.length).K₀ ≤ (FFTParams xs.length).D := FFTParams.two_mul_K₀_le_D xs.length
  have hKD : (FFTParams xs.length).K₀ ≤ (FFTParams xs.length).D := by omega
  have hMK : xs.length ≤ (FFTParams xs.length).K₀ * (FFTParams xs.length).b := FFTParams.M_le_K₀_mul_b hW
  have hMKY : ys.length ≤ (FFTParams xs.length).K₀ * (FFTParams xs.length).b := by rw [← hxy]; exact hMK
  have hR12 : (FFTParams xs.length).R₁ * (FFTParams xs.length).R₂ = (FFTParams xs.length).D := FFTParams.R₁_mul_R₂ xs.length
  have hR₁pos : 0 < (FFTParams xs.length).R₁ := FFTParams.R₁_pos xs.length
  have hR₂pos : 0 < (FFTParams xs.length).R₂ := FFTParams.R₂_pos xs.length
  have hDpos : 0 < (FFTParams xs.length).D := by rw [← hR12]; exact Nat.mul_pos hR₁pos hR₂pos
  have hb_le_w : (FFTParams xs.length).b ≤ F.w := by
    have h2b_le : 2 ^ (FFTParams xs.length).b ≤ F.p := by
      have h1 : 2 ^ (FFTParams xs.length).b ≤ 2 ^ (2 * (FFTParams xs.length).b) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (2 * (FFTParams xs.length).b) ≤ (FFTParams xs.length).K₀ * 2 ^ (2 * (FFTParams xs.length).b) :=
        Nat.le_mul_of_pos_left _ hK₀pos
      exact le_trans (le_trans h1 h2) (le_of_lt F.p_gt)
    calc (FFTParams xs.length).b = Nat.clog 2 (2 ^ (FFTParams xs.length).b) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ Nat.clog 2 F.p := Nat.clog_mono_right 2 h2b_le
  dsimp only [fftMulGadget]
  set pad := fftPadStage s xs ys zs hW hxy hxz hxs hys hzs
  have hpad := fftPadStage_spec s xs ys zs hW hxy hxz hxs hys hzs
  have hpipe := @fftMulPipeline_spec F.p (FFTParams xs.length).K₀ (FFTParams xs.length).D
    (FFTParams xs.length).R₁ (FFTParams xs.length).R₂ (FFTParams xs.length).b F.w
    ⟨F.hp⟩ F.ρ F.D_inv h2KD hR12 hR₁pos hR₂pos hK₀pos (by omega) hb_le_w F.hρ F.hD_inv F.p_gt
    F.p_le_two_pow_w pad.state (xs ++ pad.xPad) (ys ++ pad.yPad) (zs ++ pad.zPad)
    pad.hxFullLen pad.hyFullLen pad.hzFullLen pad.hxFullBnd pad.hyFullBnd pad.hzFullBnd
  obtain ⟨gPad, hgPad, hindPad, hexPad, hvalPad, huniqPad⟩ := hpad.2.2
  obtain ⟨gPipe, hgPipe, hindPipe, hexPipe, huniqPipe⟩ := hpipe.2.2.2
  refine ⟨⟨le_trans pad.hnWires hpipe.2.2.1, gPad ++ gPipe, by rw [hgPipe, hgPad, List.append_assoc],
    ?_, ?_, ?_⟩,
    fftMul_edge_bound hDpos h2KD (by omega) hpad.1 hpipe.1,
    fftMul_arity_bound (FFTParams.R₁_le_R₂ xs.length) hb_le_w hpad.2.1 hpipe.2.1⟩
  · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hindPad g h; exact hindPipe g h
  · intro val
    constructor
    · intro hmul
      obtain ⟨v1, hv1_eq, hv1_sat⟩ := hexPad val
      obtain ⟨hxp0, hyp0, hzp0⟩ := hvalPad v1 hv1_sat
      have hzero : ∀ u : Fin (FFTParams xs.length).D, (FFTParams xs.length).K₀ ≤ u.val →
          busVal (((xs ++ pad.xPad).drop (u.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v1 = 0 ∧
          busVal (((ys ++ pad.yPad).drop (u.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v1 = 0 :=
        fun u hu => ⟨zero_padded_word_hi pad.hxFullLen hMK hxp0 u.isLt hu,
          zero_padded_word_hi pad.hyFullLen hMKY hyp0 u.isLt hu⟩
      have hmul_v1 : (∑ u : Fin (FFTParams xs.length).K₀,
            busVal (((xs ++ pad.xPad).drop (u.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v1 *
              2 ^ ((FFTParams xs.length).b * u.val)) *
          (∑ v : Fin (FFTParams xs.length).K₀,
            busVal (((ys ++ pad.yPad).drop (v.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v1 *
              2 ^ ((FFTParams xs.length).b * v.val)) = busVal (zs ++ pad.zPad) v1 := by
        rw [zero_padded_word_sum pad.hxFullLen hMK hKD hxp0,
            zero_padded_word_sum pad.hyFullLen hMKY hKD hyp0,
            busVal_append, hzp0, mul_zero, add_zero,
            busVal_congr (fun u hu => hv1_eq u (hxs u hu)),
            busVal_congr (fun u hu => hv1_eq u (hys u hu)),
            busVal_congr (fun u hu => hv1_eq u (hzs u hu))]
        exact hmul
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hexPipe v1 hzero).mp hmul_v1
      refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi pad.hnWires)).trans (hv1_eq i hi), ?_⟩
      rw [gatesSat_append]
      exact ⟨gatesSat_pres_of_agree hgPad hv2_eq hv1_sat, hv2_sat⟩
    · rintro ⟨v2, hv2_old, hsat⟩
      rw [gatesSat_append] at hsat
      obtain ⟨hxp0, hyp0, hzp0⟩ := hvalPad v2 hsat.1
      have hzero : ∀ u : Fin (FFTParams xs.length).D, (FFTParams xs.length).K₀ ≤ u.val →
          busVal (((xs ++ pad.xPad).drop (u.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v2 = 0 ∧
          busVal (((ys ++ pad.yPad).drop (u.val * (FFTParams xs.length).b)).take (FFTParams xs.length).b) v2 = 0 :=
        fun u hu => ⟨zero_padded_word_hi pad.hxFullLen hMK hxp0 u.isLt hu,
          zero_padded_word_hi pad.hyFullLen hMKY hyp0 u.isLt hu⟩
      have hmul_v2 := (hexPipe v2 hzero).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
      rw [zero_padded_word_sum pad.hxFullLen hMK hKD hxp0,
          zero_padded_word_sum pad.hyFullLen hMKY hKD hyp0,
          busVal_append, hzp0, mul_zero, add_zero,
          busVal_congr (fun u hu => hv2_old u (hxs u hu)),
          busVal_congr (fun u hu => hv2_old u (hys u hu)),
          busVal_congr (fun u hu => hv2_old u (hzs u hu))] at hmul_v2
      exact hmul_v2
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append] at hsat1 hsat2
    exact huniqPipe v₁ v₂ (huniqPad v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi

end PrimeDirichletTM2.BTNMath
