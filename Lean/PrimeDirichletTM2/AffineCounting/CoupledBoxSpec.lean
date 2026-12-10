import PrimeDirichletTM2.AffineCounting.CoupledStages

/-!
# Concrete Coupled `r`-Form BTN Circuit Specifications (`CoupledBoxSpec`)

Concrete `CircuitDesc` families and structural/complexity bounds for Paper Lemma 12(b)
(coupled `r`-form affine counting `Σ_∅` and `Σ_I` on dyadic boxes, for any fixed `r ≥ 1`):
1. Empty-subset family (`I = ∅`): `CoupledEmptyInstance r M₀`, unary-`M'`-padded encoding
   `eCoupledEmptyInst`, `coupledEmptyCircuitState`, `coupledEmptyCircuitDesc` (`P = 2 * M'`),
   `AllWiresUsed`, `edgeCount ≤ C * (r * M')`, `maxGateArity ≤ ⌈(r * M')^(9/10)⌉₊`,
   `nWires + gates.length ≤ 2 * C * (r * M')`.
2. Non-empty-subset family (`I ≠ ∅`): `CoupledBoxInstance r M₀`, unary-`M'`-padded encoding
   `eCoupledBoxInst`, `coupledBoxCircuitState`, `coupledBoxCircuitDesc` (`P = 4 * r * M'`),
   `coupledBoxDesignatedWires` (`length = 4 * |I| * M'`), `AllWiresUsed`, and exact bounds
   ready for `BTNEngine.matrixChain_driver_tm2`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

private lemma stateExtGood_refl (s : CircuitState) : StateExtGood s s :=
  ⟨le_rfl, fun _ h => h, fun _ h => Or.inl h, fun _ h1 h2 => absurd h1 (by omega)⟩

private lemma affineFormStage_nWires_le (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j : ℕ)
    (hj1 : 1 ≤ j) (hM2 : 2 ≤ M') (hjM : j ≤ M')
    (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
    (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    s.nWires ≤ (affineFormStage s M' Ymax a b j hj1 hM2 hjM nBus yBus hnL hyL hn hy).nWires := by
  unfold affineFormStage; dsimp only
  set s1 := rangeGadget s yBus hy 4 Ymax
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s yBus hy 4 Ymax).1.1
  set aBus := (s1.allocBus M').1; set s2 := (s1.allocBus M').2
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  set s3 := clampConstGadget s2 aBus ha2 a
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 aBus ha2 a).1.1
  set anBus := (s3.allocBus (2 * M')).1; set s4 := (s3.allocBus (2 * M')).2
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have hs04 : s.nWires ≤ s4.nWires := le_trans hs01 (le_trans (Nat.le_add_right _ _) (le_trans hs23 (Nat.le_add_right _ _)))
  set s5 := mulGadget s4 aBus nBus anBus (by rw [allocBus_length, hnL]) (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans hs23 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hn w hw) hs04) han4
  have hs45 : s4.nWires ≤ s5.nWires := mulGadget_nWires_le s4 aBus nBus anBus _ _ _ _ _
  set s6 := clampConstGadget s5 (anBus.drop M') (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) hs45) 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 (anBus.drop M') _ 0).1.1
  set wBus := (s6.allocBus M').1; set s7 := (s6.allocBus M').2
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  set s8 := affineShiftGadget s7 (anBus.take M') wBus
    (by rw [List.length_take, allocBus_length, allocBus_length, Nat.min_eq_left (by omega)])
    (fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) (le_trans hs45 (le_trans hs56 (Nat.le_add_right _ _)))) hw7 b
  have hs78 : s7.nWires ≤ s8.nWires := (affineShiftGadget_spec s7 (anBus.take M') wBus _ _ hw7 b).1.1
  have hs89 : s8.nWires ≤ (exactPowerGadget j hj1 s8 yBus wBus (by rw [hyL]; exact hM2) (by rw [hyL]; exact hjM)
    (by rw [hyL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs04 (le_trans hs45 (le_trans hs56 (le_trans (Nat.le_add_right _ _) hs78)))))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) hs78)).nWires := exactPowerGadget_nWires_le j hj1 s8 yBus wBus _ _ _ _ _
  exact le_trans hs04 (le_trans hs45 (le_trans hs56 (le_trans (Nat.le_add_right _ _) (le_trans hs78 hs89))))

private lemma bezoutStage_nWires_le (s : CircuitState) (M' Ymax : ℕ)
    (dBus hBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    s.nWires ≤ (bezoutStage s M' Ymax dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).nWires := by
  unfold bezoutStage; dsimp only
  set s1 := rangeGadget s hBus hh 1 Ymax; have h1 : s.nWires ≤ s1.nWires := (rangeGadget_spec s hBus hh 1 Ymax).1.1
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) (fun w hw => lt_of_lt_of_le (hh w hw) h1) (fun w hw => lt_of_lt_of_le (hd w hw) h1)
  have h2 : s1.nWires ≤ s2.nWires := (orderGadget_spec true s1 hBus dBus _ _ _).1.1
  set s3 := rangeGadget s2 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1 h2)) 1 Ymax
  have h3 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 uBus _ 1 Ymax).1.1
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1 (le_trans h2 h3))) (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans h1 (le_trans h2 h3)))
  have h4 : s3.nWires ≤ s4.nWires := (orderGadget_spec true s3 uBus dBus _ _ _).1.1
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h1 (le_trans h2 (le_trans h3 h4)))) (fun w hw => lt_of_lt_of_le (hh w hw) (le_trans h1 (le_trans h2 (le_trans h3 h4))))
  have h5 : s4.nWires ≤ s5.nWires := (orderGadget_spec true s4 vBus hBus _ _ _).1.1
  have hs05 : s.nWires ≤ s5.nWires := le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  set s8 := mulGadget s7 uBus hBus uhBus (by rw [huL, hhL]) (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07) (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  have h8 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 uBus hBus uhBus _ _ _ _ _
  set s9 := mulGadget s8 vBus dBus vdBus (by rw [hvL, hdL]) (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 h8))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 h8))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) h8)
  have h9 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 vBus dBus vdBus _ _ _ _ _
  have h10 := (affineShiftGadget_spec s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8 h9))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8 h9)) 1).1.1
  exact le_trans hs07 (le_trans h8 (le_trans h9 h10))

private lemma coordBoxStage_nWires_le (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ)
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    s.nWires ≤ (coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus hdL hhL hmL hyL huL hvL hd hh hm hy hu hv).nWires := by
  unfold coordBoxStage coordBoxTail; dsimp only
  set s5 := coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  have hs05 : s.nWires ≤ s5.nWires := coordBoxRanges_nWires_le s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  set s7 := mulGadget s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs05 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs05 (Nat.le_add_right _ _))) hdm6
  have h7 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 dBus mBus dmBus _ _ _ _ _
  set s8 := eqBusGadget s7 (dmBus.take M') yBus (by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL])
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) h7)
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs05 (le_trans (Nat.le_add_right _ _) h7)))
  have h8 : s7.nWires ≤ s8.nWires := (eqBusGadget_spec s7 (dmBus.take M') yBus _ _ _).1.1
  set s9 := clampConstGadget s8 (dmBus.drop M') (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans h7 h8)) 0
  have h9 : s8.nWires ≤ s9.nWires := (clampConstGadget_spec s8 (dmBus.drop M') _ 0).1.1
  have hs09 : s.nWires ≤ s9.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (le_trans h7 (le_trans h8 h9)))
  exact le_trans hs09 (bezoutStage_nWires_le s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) hs09) (fun w hw => lt_of_lt_of_le (hh w hw) hs09)
    (fun w hw => lt_of_lt_of_le (hu w hw) hs09) (fun w hw => lt_of_lt_of_le (hv w hw) hs09))

private lemma natListBitEnc_len_le_of_bound (xs : List ℕ) (B : ℕ)
    (hB : ∀ x ∈ xs, (natEnc x).length ≤ B) :
    (BTNEngine.natListBitEnc xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp [BTNEngine.natListBitEnc, listBitEnc_nil_len]
  | cons x xs ih =>
    rw [BTNEngine.natListBitEnc, listBitEnc_cons_len]
    have hx := hB x (by simp)
    have hxs := ih (fun u hu => hB u (by simp [hu]))
    simp only [List.length_cons, Nat.add_mul, one_mul]
    change 2 * (natEnc x).length + 2 + (BTNEngine.natListBitEnc xs).length ≤ _
    omega

private lemma boolListBitEnc_len_le (xs : List Bool) :
    (boolListBitEnc xs).length ≤ 4 * xs.length + 1 := by
  induction xs with
  | nil => simp [boolListBitEnc, listBitEnc_nil_len]
  | cons b bs ih =>
    rw [boolListBitEnc, listBitEnc_cons_len]
    simp only [List.length_cons]
    have hb : (boolBitEnc b).length = 1 := by cases b <;> rfl
    change 2 * (boolBitEnc b).length + 2 + (boolListBitEnc bs).length ≤ _
    omega

/-! ## Section 1: Coupled `r`-Form Empty-Subset Circuit (`I = ∅`, `Σ_∅`) -/

/-- Validated coupled `r`-form empty-subset instance (`x.M + 1 ≤ M'`, `M₀ ≤ M'`). -/
structure CoupledEmptyInstance (r M₀ : ℕ) where
  x : AffineSpec r
  j : Fin r → ℕ
  M' : ℕ
  hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M
  hM'_x : x.M + 1 ≤ M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `CoupledEmptyInstance r M₀`. -/
def eCoupledEmptyInst {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) : List Bool :=
  pairBitEnc (pairBitEnc (encodeAffineSpec (r := r)) (pairBitEnc BTNEngine.natListBitEnc natEnc)) boolListBitEnc
    ((a.x, (List.ofFn a.j, a.M')), List.replicate a.M' false)

lemma eCoupledEmptyInst_len_bounds {r M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : CoupledEmptyInstance r M₀) :
    a.M' ≤ (eCoupledEmptyInst a).length ∧ (eCoupledEmptyInst a).length ≤ (40 * r + 60) * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hSpecL : (encodeAffineSpec a.x).length ≤ (3 * r + 1) * a.M' := by
    rw [encodeAffineSpec_length]
    have h1 : (2 * r + 1) * (a.x.M + 1) ≤ (2 * r + 1) * a.M' := Nat.mul_le_mul_left _ a.hM'_x
    have h2 : r ≤ r * a.M' := Nat.le_mul_of_pos_right r (by omega)
    nlinarith
  have hjL : (BTNEngine.natListBitEnc (List.ofFn a.j)).length ≤ r * (2 * a.M' + 2) := by
    have h := natListBitEnc_len_le_of_bound (List.ofFn a.j) a.M' (fun v hv => by
      rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
      exact le_trans (natEnc_length_le_self _) (le_trans (a.hj i).2 (by have := a.hM'_x; omega)))
    simpa [List.length_ofFn] using h
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eCoupledEmptyInst
  simp only [pairBitEnc_length, hrep]
  have h1 : r * (2 * a.M' + 2) ≤ 4 * r * a.M' := by nlinarith
  constructor <;> nlinarith

/-- Fold `affineFormStage` over coordinates `0 .. k - 1` onto primary buses `nBus` and `yBus i`. -/
noncomputable def affineFormsLoop {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) (M' : ℕ)
    (hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M) (hM'_x : x.M + 1 ≤ M')
    (nBus : List ℕ) (yBus : Fin r → List ℕ) (hnL : nBus.length = M') (hyL : ∀ i, (yBus i).length = M')
    (s0 : CircuitState) (hn0 : ∀ w ∈ nBus, w < s0.nWires) (hy0 : ∀ i, ∀ w ∈ yBus i, w < s0.nWires) :
    (k : ℕ) → k ≤ r → { s : CircuitState // s0.nWires ≤ s.nWires }
  | 0, _ => ⟨s0, le_rfl⟩
  | k + 1, hk =>
    let prev := affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    let i : Fin r := ⟨k, hk⟩
    have hM2 : 2 ≤ M' := by have := x.hM_ge; omega
    have hjM : j i ≤ M' := le_trans (hj i).2 (by omega)
    let sNext := affineFormStage prev.val M' (2 ^ x.M) (x.a i) (x.b i) (j i) (hj i).1 hM2 hjM
      nBus (yBus i) hnL (hyL i)
      (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
      (fun w hw => lt_of_lt_of_le (hy0 i w hw) prev.property)
    have hle : prev.val.nWires ≤ sNext.nWires :=
      affineFormStage_nWires_le prev.val M' (2 ^ x.M) (x.a i) (x.b i) (j i) (hj i).1 hM2 hjM
        nBus (yBus i) hnL (hyL i)
        (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
        (fun w hw => lt_of_lt_of_le (hy0 i w hw) prev.property)
    ⟨sNext, le_trans prev.property hle⟩

/-- Concrete `CircuitState` for coupled `r`-form empty subset (`I = ∅`):
`1 + r` primary `M'`-bit buses `(n, y_0, ..., y_{r-1})`. -/
noncomputable def coupledEmptyCircuitState {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) : CircuitState :=
  let s0 := initBusState (1 + r) a.M'
  let nBus := busAt a.M' 0
  have hn0 : ∀ w ∈ nBus, w < s0.nWires := busAt_bounds (by omega)
  let s1 := rangeGadget s0 nBus hn0 1 a.x.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 nBus hn0 1 a.x.N).1.1
  (affineFormsLoop a.x a.j a.M' a.hj a.hM'_x nBus (fun i => busAt a.M' (1 + i.val))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + i.val))
    s1 (fun w hw => lt_of_lt_of_le (hn0 w hw) hs01)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) hs01) r le_rfl).val

/-- Concrete `CircuitDesc` for coupled `r`-form empty subset (`I = ∅`, `P = 2 * M'`). -/
noncomputable def coupledEmptyCircuitDesc {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) : CircuitDesc :=
  (coupledEmptyCircuitState a).toCircuitDesc (2 * a.M')

lemma affineFormsLoop_ext {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) (M' : ℕ)
    (hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M) (hM'_x : x.M + 1 ≤ M') (hM16 : 16 ≤ M')
    (nBus : List ℕ) (yBus : Fin r → List ℕ) (hnL : nBus.length = M') (hyL : ∀ i, (yBus i).length = M')
    (s0 : CircuitState) (hn0 : ∀ w ∈ nBus, w < s0.nWires) (hy0 : ∀ i, ∀ w ∈ yBus i, w < s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      let res := (affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k hk).val
      StateExtGood s0 res ∧
      ∀ (i : Fin r), i.val < k → ∀ w ∈ yBus i, ∃ g ∈ res.gates, w ∈ g.wires
  | 0, _ => ⟨stateExtGood_refl s0, fun _ hi => by omega⟩
  | k + 1, hk => by
    have hprev := affineFormsLoop_ext x j M' hj hM'_x hM16 nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    have ha_lt : x.a i0 < 2 ^ M' := by
      have hb := x.hbound i0
      have hN : 1 ≤ x.N := x.hN_pos
      have hle : x.a i0 ≤ x.a i0 * x.N := Nat.le_mul_of_pos_right _ hN
      have h2m : (x.a i0 : ℤ) ≤ (2 ^ x.M : ℤ) := by
        have : (x.a i0 : ℤ) ≤ (x.a i0 * x.N : ℤ) := by exact_mod_cast hle
        linarith [abs_nonneg (x.b i0)]
      have hna : x.a i0 ≤ 2 ^ x.M := by exact_mod_cast h2m
      have hlt : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hb_lt : (x.b i0).natAbs < 2 ^ M' := by
      have hb := x.hbound i0
      have hle : |x.b i0| ≤ (2 ^ x.M : ℤ) := by
        have : (0 : ℤ) ≤ (x.a i0 * x.N : ℤ) := by positivity
        linarith
      have hna : (x.b i0).natAbs ≤ 2 ^ x.M := by
        have hcast : ((x.b i0).natAbs : ℤ) = |x.b i0| := Int.natCast_natAbs _
        have hle' : ((x.b i0).natAbs : ℤ) ≤ ((2 ^ x.M : ℕ) : ℤ) := by
          rw [hcast]; exact_mod_cast hle
        exact_mod_cast hle'
      have hlt : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hY4 : 4 ≤ 2 ^ x.M := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ x.M by have := x.hM_ge; omega)
      simpa using this
    have hY_lt : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
    set prev := affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    have hstep := affineFormStage_ext prev.val
      M' (2 ^ x.M) (x.a i0) (x.b i0) (j i0) (hj i0).1 hM16 (le_trans (hj i0).2 (by omega))
      ha_lt hb_lt hY4 hY_lt nBus (yBus i0) hnL (hyL i0)
      (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
      (fun w hw => lt_of_lt_of_le (hy0 i0 w hw) prev.property)
    refine ⟨hprev.1.trans hstep.1, fun i hi w hw => ?_⟩
    by_cases hik : i.val = k
    · have hi_eq : i = i0 := Fin.ext hik
      subst hi_eq; exact hstep.2 w hw
    · rcases hprev.2 i (by omega) w hw with ⟨g, hg, hgw⟩
      exact ⟨g, hstep.1.gates_sub g hg, hgw⟩

lemma affineFormsLoop_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧
      ∀ {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) (M' : ℕ)
        (hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M) (hM'_x : x.M + 1 ≤ M')
        (nBus : List ℕ) (yBus : Fin r → List ℕ) (hnL : nBus.length = M') (hyL : ∀ i, (yBus i).length = M')
        (s0 : CircuitState) (hn0 : ∀ w ∈ nBus, w < s0.nWires) (hy0 : ∀ i, ∀ w ∈ yBus i, w < s0.nWires)
        (k : ℕ) (hk : k ≤ r),
        let res := (affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k hk).val
        res.edgeCount ≤ s0.edgeCount + k * (C_e * M') ∧
        (res.maxGateArity : ℝ) ≤
          max (s0.maxGateArity : ℝ) ((C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Ce, Cd, hCe1, hCd1, hform⟩ := affineFormStage_cost hL
  refine ⟨Ce, Cd, hCe1, hCd1, fun {r} x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k hk => ?_⟩
  induction k with
  | zero => exact ⟨by simp [affineFormsLoop], le_max_left _ _⟩
  | succ k ih =>
    have hprev := ih (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    set prev := affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    have hstep := hform prev.val
      M' (2 ^ x.M) (x.a i0) (x.b i0) (j i0) (hj i0).1 (by have := x.hM_ge; omega) (le_trans (hj i0).2 (by omega))
      nBus (yBus i0) hnL (hyL i0)
      (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
      (fun w hw => lt_of_lt_of_le (hy0 i0 w hw) prev.property)
    refine ⟨?_, le_trans hstep.2 (max_le hprev.2 (le_max_right _ _))⟩
    dsimp only [affineFormsLoop] at hstep ⊢
    rw [Nat.add_mul, one_mul]
    exact le_trans hstep.1 (by have hp1 := hprev.1; omega)

lemma coupledEmptyCircuitState_stateGood {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledEmptyInstance r M₀) :
    StateGood (coupledEmptyCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN_lt : a.x.N < 2 ^ a.M' := lt_of_le_of_lt (affineSpec_N_le_two_pow hr a.x)
    (Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega))
  unfold coupledEmptyCircuitState; dsimp only
  set s0 := initBusState (1 + r) a.M'
  have h01 := rangeGadget_ext_covers_xs s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N a.x.hN_pos
    (by rw [busAt_length]; exact Nat.one_lt_two_pow (by omega)) (by rw [busAt_length]; exact hN_lt)
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have h12 := affineFormsLoop_ext a.x a.j a.M' a.hj a.hM'_x hM16
    (busAt a.M' 0) (fun i => busAt a.M' (1 + i.val)) (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + i.val))
    s1 (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h01.1.nw_le)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h01.1.nw_le) r le_rfl
  have hAll : StateExtGood s0 _ := h01.1.trans h12.1
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [s0, initBusState])
    · exact h⟩
  by_cases hw0 : w < (1 + r) * a.M'
  · by_cases c0 : w < a.M'
    · rcases h01.2 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega)) with ⟨g, hg, hgw⟩
      exact ⟨g, h12.1.gates_sub g hg, hgw⟩
    · let b := w / a.M'
      have hb_ge : 1 ≤ b := Nat.div_pos (by omega) (by omega)
      have hb_lt : b < 1 + r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw0)
      let i : Fin r := ⟨b - 1, by omega⟩
      have hw_mem : w ∈ busAt a.M' (1 + i.val) := by
        apply mem_busAt_of_bounds
        · have h1 : 1 + i.val = b := by dsimp only [i]; omega
          rw [h1]; exact Nat.div_mul_le_self w a.M'
        · have h1 : 1 + i.val + 1 = b + 1 := by dsimp only [i]; omega
          rw [h1]
          have hdm := Nat.div_add_mod w a.M'
          have hmod := Nat.mod_lt w (by omega : 0 < a.M')
          dsimp only [b]; nlinarith
      exact h12.2 i i.isLt w hw_mem
  · exact hAll.cov_new w (by change (1 + r) * a.M' ≤ w; omega) hw

theorem coupledEmptyCircuitDesc_allWiresUsed {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledEmptyInstance r M₀) :
    (coupledEmptyCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (coupledEmptyCircuitState_stateGood hr hM₀ a) (2 * a.M')

theorem coupledEmptyCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M₀ C_edge : ℕ), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : CoupledEmptyInstance r M₀,
        (coupledEmptyCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') ∧
        (coupledEmptyCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (r * a.M') ∧
        (coupledEmptyCircuitDesc a).maxGateArity ≤ ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledEmptyCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledEmptyCircuitDesc a).nWires + (coupledEmptyCircuitDesc a).gates.length ≤ 2 * C_edge * (r * a.M') ∧
        (coupledEmptyCircuitDesc a).P = 2 * a.M' := by
  obtain ⟨Ce, Cd, hCe1, _, hloop⟩ := affineFormsLoop_cost hL
  obtain ⟨M₀_raw, hM₀_16, hdeg⟩ := exists_deg_threshold Cd
  let M₀ := max M₀_raw 1024
  let C_edge := Ce + 30
  refine ⟨M₀, C_edge, le_max_right _ _, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans (by dsimp only [M₀]; omega) a.hM'
  have hrM_ge : M₀_raw ≤ r * a.M' :=
    le_trans (le_trans (le_max_left _ _) a.hM') (Nat.le_mul_of_pos_left _ hr)
  have hState : (coupledEmptyCircuitState a).edgeCount ≤ C_edge * (r * a.M') ∧
      ((coupledEmptyCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((Cd : ℝ) * Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2)) + 96) := by
    unfold coupledEmptyCircuitState; dsimp only
    set s0 := initBusState (1 + r) a.M'
    have h1 := rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
    set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
    have h2 := hloop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + i.val))
      (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + i.val)) s1
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h1.1.1)
      (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h1.1.1) r le_rfl
    constructor
    · have hs0e : s0.edgeCount = 0 := rfl
      have e1 : s1.edgeCount ≤ 14 * a.M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
      have hM_le : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
      have hring : C_edge * (r * a.M') = r * (Ce * a.M') + 30 * (r * a.M') := by dsimp only [C_edge]; ring
      exact le_trans h2.1 (by omega)
    · have ha0 : s0.maxGateArity = 0 := rfl
      have ha1 : (s1.maxGateArity : ℝ) ≤ 6 := by
        have : s1.maxGateArity ≤ 6 := by have := h1.2.2; omega
        exact_mod_cast this
      have hmono : Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) ≤
          Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2)) := by
        apply Real.sqrt_le_sqrt
        have hle : (a.M' : ℝ) ≤ ((r * a.M' : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left a.M' hr
        have hlog : Real.log ((a.M' : ℝ) + 2) ≤ Real.log (((r * a.M' : ℕ) : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlog0 : 0 ≤ Real.log ((a.M' : ℝ) + 2) := Real.log_nonneg (by linarith)
        exact mul_le_mul hle hlog hlog0 (by positivity)
      have hcd : (Cd : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤
          (Cd : ℝ) * Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2)) + 96 :=
        add_le_add (mul_le_mul_of_nonneg_left hmono (by positivity)) le_rfl
      exact le_trans h2.2 (max_le (le_trans ha1 (le_max_left _ _)) (le_trans hcd (le_max_right _ _)))
  have hGood := coupledEmptyCircuitState_stateGood hr (by dsimp only [M₀]; omega) a
  have hnw : (coupledEmptyCircuitDesc a).nWires ≤ (coupledEmptyCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M')
  have hgl : (coupledEmptyCircuitDesc a).gates.length ≤ (coupledEmptyCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M')
  have hDegRaw := hdeg (r * a.M') hrM_ge (coupledEmptyCircuitDesc a).maxGateArity hState.2
  refine ⟨hState.1, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (coupledEmptyCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (coupledEmptyCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (coupledEmptyCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') := hState.1
    have hring : 3 * (C_edge * (r * a.M')) = 3 * C_edge * (r * a.M') := by ring
    omega
  · have hce : (coupledEmptyCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') := hState.1
    have hring : 2 * (C_edge * (r * a.M')) = 2 * C_edge * (r * a.M') := by ring
    omega

/-! ## Section 2: Coupled `r`-Form Dyadic-Box Circuit (`I ≠ ∅`, `Σ_I`) -/

/-- Validated coupled `r`-form dyadic-box instance for a non-empty coordinate subset `I`
(`mask : Fin r → Bool`, `∃ i, mask i = true`). Inactive coordinates carry dummy `ℓ < M'`
(typically `0`), ensuring `poly(r * M')` encoding length. -/
structure CoupledBoxInstance (r M₀ : ℕ) where
  x : AffineSpec r
  j : Fin r → ℕ
  M' : ℕ
  mask : Fin r → Bool
  ℓd : Fin r → ℕ
  ℓm : Fin r → ℕ
  ℓy : Fin r → ℕ
  hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M
  hM'_x : x.M + 1 ≤ M'
  hM' : M₀ ≤ M'
  hMaskNonempty : ∃ i : Fin r, mask i = true
  hℓd_lt : ∀ i : Fin r, ℓd i < M'
  hℓm_lt : ∀ i : Fin r, ℓm i < M'
  hℓy_lt : ∀ i : Fin r, ℓy i < M'
  hℓd : ∀ i : Fin r, mask i = true → 1 ≤ ℓd i
  hℓm : ∀ i : Fin r, mask i = true → 1 ≤ ℓm i
  hℓy : ∀ i : Fin r, mask i = true → 2 ≤ ℓy i

/-- Unary-`M'`-padded binary encoding of `CoupledBoxInstance r M₀`. -/
def eCoupledBoxInst {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : List Bool :=
  let hdr := ((a.x, (List.ofFn a.j, a.M')),
    (List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy))))
  pairBitEnc
    (pairBitEnc (pairBitEnc (encodeAffineSpec (r := r)) (pairBitEnc BTNEngine.natListBitEnc natEnc))
      (pairBitEnc boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))))
    boolListBitEnc
    (hdr, List.replicate a.M' false)

lemma eCoupledBoxInst_len_bounds {r M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : CoupledBoxInstance r M₀) :
    a.M' ≤ (eCoupledBoxInst a).length ∧ (eCoupledBoxInst a).length ≤ (120 * r + 100) * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hSpecL : (encodeAffineSpec a.x).length ≤ (3 * r + 1) * a.M' := by
    rw [encodeAffineSpec_length]
    have h1 : (2 * r + 1) * (a.x.M + 1) ≤ (2 * r + 1) * a.M' := Nat.mul_le_mul_left _ a.hM'_x
    have h2 : r ≤ r * a.M' := Nat.le_mul_of_pos_right r (by omega)
    nlinarith
  have hlistB : ∀ f : Fin r → ℕ, (∀ i, f i ≤ a.M') →
      (BTNEngine.natListBitEnc (List.ofFn f)).length ≤ 4 * r * a.M' := fun f hf => by
    have h := natListBitEnc_len_le_of_bound (List.ofFn f) a.M' (fun v hv => by
      rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
      exact le_trans (natEnc_length_le_self _) (hf i))
    rw [List.length_ofFn] at h
    have h2 : r * (2 * a.M' + 2) ≤ 4 * r * a.M' := by nlinarith
    exact le_trans h h2
  have hjL := hlistB a.j (fun i => le_trans (a.hj i).2 (by have := a.hM'_x; omega))
  have hldL := hlistB a.ℓd (fun i => le_of_lt (a.hℓd_lt i))
  have hlmL := hlistB a.ℓm (fun i => le_of_lt (a.hℓm_lt i))
  have hlyL := hlistB a.ℓy (fun i => le_of_lt (a.hℓy_lt i))
  have hmaskL : (boolListBitEnc (List.ofFn a.mask)).length ≤ 4 * r + 1 := by
    simpa [List.length_ofFn] using boolListBitEnc_len_le (List.ofFn a.mask)
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eCoupledBoxInst
  simp only [pairBitEnc_length, hrep]
  have hrM : r ≤ r * a.M' := Nat.le_mul_of_pos_right r (by omega)
  constructor <;> nlinarith

/-- Fold `coordBoxStage` (if `mask i = true`) or `coordInactiveStage` (if `mask i = false`)
over coordinates `0 .. k - 1` onto primary buses `(d_i, h_i, m_i, y_i, u_i, v_i)`. -/
noncomputable def coordBoxLoop {r : ℕ} (Ymax M' : ℕ) (mask : Fin r → Bool)
    (ℓd ℓm ℓy : Fin r → ℕ) (s0 : CircuitState) (hs0 : (1 + 6 * r) * M' ≤ s0.nWires) :
    (k : ℕ) → k ≤ r → { s : CircuitState // s0.nWires ≤ s.nWires }
  | 0, _ => ⟨s0, le_rfl⟩
  | k + 1, hk =>
    let prev := coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k (by omega)
    let i : Fin r := ⟨k, hk⟩
    have hbi : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i.val + t), w < prev.val.nWires := fun t ht w hw => by
      have hlt : w < (1 + 6 * r) * M' := busAt_bounds (k := 1 + 6 * r) (by dsimp only [i]; omega) w hw
      exact lt_of_lt_of_le hlt (le_trans hs0 prev.property)
    if mask i then
      let sNext := coordBoxStage prev.val M' Ymax (ℓd i) (ℓm i) (ℓy i)
        (busAt M' (1 + 6 * i.val)) (busAt M' (1 + 6 * i.val + 1)) (busAt M' (1 + 6 * i.val + 2))
        (busAt M' (1 + 6 * i.val + 3)) (busAt M' (1 + 6 * i.val + 4)) (busAt M' (1 + 6 * i.val + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
      have hle : prev.val.nWires ≤ sNext.nWires :=
        coordBoxStage_nWires_le prev.val M' Ymax (ℓd i) (ℓm i) (ℓy i)
          (busAt M' (1 + 6 * i.val)) (busAt M' (1 + 6 * i.val + 1)) (busAt M' (1 + 6 * i.val + 2))
          (busAt M' (1 + 6 * i.val + 3)) (busAt M' (1 + 6 * i.val + 4)) (busAt M' (1 + 6 * i.val + 5))
          (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
          (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
          (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
          (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
      ⟨sNext, le_trans prev.property hle⟩
    else
      let sNext := coordInactiveStage prev.val
        (busAt M' (1 + 6 * i.val)) (busAt M' (1 + 6 * i.val + 1)) (busAt M' (1 + 6 * i.val + 2))
        (busAt M' (1 + 6 * i.val + 4)) (busAt M' (1 + 6 * i.val + 5))
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 4 (by omega)) (hbi 5 (by omega))
      have hle : prev.val.nWires ≤ sNext.nWires := by
        unfold sNext coordInactiveStage; dsimp only
        exact le_trans (clampConstGadget_spec _ _ _ _).1.1
          (le_trans (clampConstGadget_spec _ _ _ _).1.1
            (le_trans (clampConstGadget_spec _ _ _ _).1.1
              (le_trans (clampConstGadget_spec _ _ _ _).1.1 (clampConstGadget_spec _ _ _ _).1.1)))
      ⟨sNext, le_trans prev.property hle⟩

/-- Concrete `CircuitState` for coupled `r`-form dyadic-box subset (`I ≠ ∅`):
`1 + 6 * r` primary `M'`-bit buses `(n, (d_i, h_i, m_i, y_i, u_i, v_i)_{i < r})`. -/
noncomputable def coupledBoxCircuitState {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : CircuitState :=
  let s0 := initBusState (1 + 6 * r) a.M'
  let nBus := busAt a.M' 0
  have hn0 : ∀ w ∈ nBus, w < s0.nWires := busAt_bounds (by omega)
  let s1 := rangeGadget s0 nBus hn0 1 a.x.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 nBus hn0 1 a.x.N).1.1
  let p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x nBus (fun i => busAt a.M' (1 + 6 * i.val + 3))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3))
    s1 (fun w hw => lt_of_lt_of_le (hn0 w hw) hs01)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) hs01) r le_rfl
  (coordBoxLoop (2 ^ a.x.M) a.M' a.mask a.ℓd a.ℓm a.ℓy p2.val
    (le_trans (le_trans (le_refl _) hs01) p2.property) r le_rfl).val

/-- Concrete `CircuitDesc` for coupled `r`-form dyadic-box subset (`I ≠ ∅`, `P = 4 * r * M'`). -/
noncomputable def coupledBoxCircuitDesc {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : CircuitDesc :=
  (coupledBoxCircuitState a).toCircuitDesc (4 * r * a.M')

/-- Explicit designated wire list `(d_i, h_i, m_i, y_i)_{i ∈ I}` of length `4 * |I| * M'`. -/
def coupledBoxDesignatedWires {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : List ℕ :=
  ((List.finRange r).filter (fun i => a.mask i)).flatMap fun i =>
    busAt a.M' (1 + 6 * i.val) ++ busAt a.M' (1 + 6 * i.val + 1) ++
    busAt a.M' (1 + 6 * i.val + 2) ++ busAt a.M' (1 + 6 * i.val + 3)

lemma coupledBoxDesignatedWires_length {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) :
    (coupledBoxDesignatedWires a).length =
      4 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card * a.M' := by
  unfold coupledBoxDesignatedWires
  rw [List.length_flatMap]
  have hmap : ∀ xs : List (Fin r),
      (xs.map (fun i => (busAt a.M' (1 + 6 * i.val) ++ busAt a.M' (1 + 6 * i.val + 1) ++
        busAt a.M' (1 + 6 * i.val + 2) ++ busAt a.M' (1 + 6 * i.val + 3)).length)).sum =
      xs.length * (4 * a.M') := fun xs => by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]; simp only [List.length_append, busAt_length]; ring
  rw [hmap]
  have hcard : ((List.finRange r).filter (fun i => a.mask i)).length =
      ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card := by
    have hnd : ((List.finRange r).filter (fun i => a.mask i)).Nodup :=
      (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  rw [hcard]; ring

lemma coupledBoxDesignatedWires_bounds {r M₀ : ℕ} (hM₀ : 1 ≤ M₀) (a : CoupledBoxInstance r M₀) :
    1 ≤ (coupledBoxDesignatedWires a).length ∧
    (coupledBoxDesignatedWires a).length ≤ 4 * r * a.M' ∧
    ∀ w ∈ coupledBoxDesignatedWires a, w < (coupledBoxCircuitDesc a).nWires := by
  have hM1 : 1 ≤ a.M' := le_trans hM₀ a.hM'
  have hlen := coupledBoxDesignatedWires_length a
  obtain ⟨i0, hi0⟩ := a.hMaskNonempty
  have hcard_pos : 1 ≤ ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card :=
    Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
  have hcard_le : ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card ≤ r := by
    calc ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card
        ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  refine ⟨by rw [hlen]; nlinarith, by rw [hlen]; nlinarith, fun w hw => ?_⟩
  unfold coupledBoxDesignatedWires at hw
  rcases List.mem_flatMap.mp hw with ⟨i, _, hwi⟩
  have hlt0 : w < (1 + 6 * r) * a.M' := by
    simp only [List.mem_append] at hwi
    rcases hwi with ((h | h) | h) | h
    · exact busAt_bounds (k := 1 + 6 * r) (by omega) w h
    · exact busAt_bounds (k := 1 + 6 * r) (by omega) w h
    · exact busAt_bounds (k := 1 + 6 * r) (by omega) w h
    · exact busAt_bounds (k := 1 + 6 * r) (by omega) w h
  change w < (coupledBoxCircuitState a).nWires
  unfold coupledBoxCircuitState; dsimp only
  have h01 : (1 + 6 * r) * a.M' ≤ (rangeGadget (initBusState (1 + 6 * r) a.M') (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N).nWires :=
    (rangeGadget_spec (initBusState (1 + 6 * r) a.M') (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N).1.1
  set s1 := rangeGadget (initBusState (1 + 6 * r) a.M') (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  set p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3)) s1
    (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h01)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h01) r le_rfl
  exact lt_of_lt_of_le hlt0 (le_trans h01 (le_trans p2.property
    (coordBoxLoop (2 ^ a.x.M) a.M' a.mask a.ℓd a.ℓm a.ℓy p2.val (le_trans h01 p2.property) r le_rfl).property))

lemma coordBoxLoop_ext {r : ℕ} (Ymax M' : ℕ) (hM16 : 16 ≤ M') (hY2 : 2 ≤ Ymax) (hY_lt : Ymax < 2 ^ M')
    (mask : Fin r → Bool) (ℓd ℓm ℓy : Fin r → ℕ) (s0 : CircuitState) (hs0 : (1 + 6 * r) * M' ≤ s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      let res := (coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k hk).val
      StateExtGood s0 res ∧
      ∀ (i : Fin r), i.val < k → ∀ t < 6, t ≠ 3 → ∀ w ∈ busAt M' (1 + 6 * i.val + t), ∃ g ∈ res.gates, w ∈ g.wires
  | 0, _ => ⟨stateExtGood_refl s0, fun _ hi => by omega⟩
  | k + 1, hk => by
    have hprev := coordBoxLoop_ext Ymax M' hM16 hY2 hY_lt mask ℓd ℓm ℓy s0 hs0 k (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    set prev := coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k (by omega)
    have hbi : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i0.val + t), w < prev.val.nWires := fun t ht w hw =>
      lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by dsimp only [i0]; omega) w hw) (le_trans hs0 prev.property)
    dsimp only [coordBoxLoop]
    by_cases hm : mask ⟨k, hk⟩ = true
    · simp only [hm, ↓reduceIte]
      have hstep := coordBoxStage_ext prev.val
        M' Ymax (ℓd i0) (ℓm i0) (ℓy i0) hM16 hY2 hY_lt
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 3)) (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
      refine ⟨hprev.1.trans hstep.1, fun i hi t ht ht3 w hw => ?_⟩
      by_cases hik : i.val = k
      · have hi_eq : i = i0 := Fin.ext hik; subst hi_eq
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact hstep.2.1 w hw
        · exact hstep.2.2.1 w hw
        · exact hstep.2.2.2.1 w hw
        · exact hstep.2.2.2.2.1 w hw
        · exact hstep.2.2.2.2.2 w hw
      · rcases hprev.2 i (by omega) t ht ht3 w hw with ⟨g, hg, hgw⟩
        exact ⟨g, hstep.1.gates_sub g hg, hgw⟩
    · have hmf : mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hstep := coordInactiveStage_ext prev.val
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 4 (by omega)) (hbi 5 (by omega))
      refine ⟨hprev.1.trans hstep.1, fun i hi t ht ht3 w hw => ?_⟩
      by_cases hik : i.val = k
      · have hi_eq : i = i0 := Fin.ext hik; subst hi_eq
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact hstep.2.1 w hw
        · exact hstep.2.2.1 w hw
        · exact hstep.2.2.2.1 w hw
        · exact hstep.2.2.2.2.1 w hw
        · exact hstep.2.2.2.2.2 w hw
      · rcases hprev.2 i (by omega) t ht ht3 w hw with ⟨g, hg, hgw⟩
        exact ⟨g, hstep.1.gates_sub g hg, hgw⟩

lemma coordBoxLoop_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧
      ∀ {r : ℕ} (Ymax M' : ℕ) (_hM2 : 2 ≤ M') (mask : Fin r → Bool) (ℓd ℓm ℓy : Fin r → ℕ)
        (s0 : CircuitState) (hs0 : (1 + 6 * r) * M' ≤ s0.nWires) (k : ℕ) (hk : k ≤ r),
        let res := (coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k hk).val
        res.edgeCount ≤ s0.edgeCount + k * (C_e * M') ∧
        (res.maxGateArity : ℝ) ≤
          max (s0.maxGateArity : ℝ) ((C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Cb, Cdb, hCb1, hCdb1, hbox⟩ := coordBoxStage_cost hL
  refine ⟨Cb + 10, Cdb, by omega, hCdb1, fun {r} Ymax M' hM2 mask ℓd ℓm ℓy s0 hs0 k hk => ?_⟩
  set B_Δ : ℝ := (Cdb : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
  have hB1 : (1 : ℝ) ≤ B_Δ := by
    have : 0 ≤ (Cdb : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  induction k with
  | zero => exact ⟨by simp [coordBoxLoop], le_max_left _ _⟩
  | succ k ih =>
    have hprev := ih (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    set prev := coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k (by omega)
    have hbi : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i0.val + t), w < prev.val.nWires := fun t ht w hw =>
      lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by dsimp only [i0]; omega) w hw) (le_trans hs0 prev.property)
    dsimp only [coordBoxLoop]
    by_cases hm : mask ⟨k, hk⟩ = true
    · simp only [hm, ↓reduceIte]
      have hstep := hbox prev.val M' Ymax (ℓd i0) (ℓm i0) (ℓy i0) hM2
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 3)) (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
      refine ⟨?_, le_trans hstep.2 (max_le hprev.2 (le_max_right _ _))⟩
      have hring : (k + 1) * ((Cb + 10) * M') = k * ((Cb + 10) * M') + Cb * M' + 10 * M' := by ring
      exact le_trans hstep.1 (by have := hprev.1; omega)
    · have hmf : mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hstep := coordInactiveStage_cost prev.val M'
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 4 (by omega)) (hbi 5 (by omega))
      refine ⟨?_, ?_⟩
      · have hring : (k + 1) * ((Cb + 10) * M') = k * ((Cb + 10) * M') + Cb * M' + 10 * M' := by ring
        exact le_trans hstep.1 (by have := hprev.1; omega)
      · exact le_trans (by exact_mod_cast hstep.2) (max_le hprev.2 (le_trans hB1 (le_max_right _ _)))

lemma coupledBoxCircuitState_stateGood {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledBoxInstance r M₀) :
    StateGood (coupledBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN_lt : a.x.N < 2 ^ a.M' := lt_of_le_of_lt (affineSpec_N_le_two_pow hr a.x)
    (Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega))
  have hY2 : 2 ≤ 2 ^ a.x.M := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ a.x.M by have := a.x.hM_ge; omega)
    simpa using this
  have hY_lt : 2 ^ a.x.M < 2 ^ a.M' := Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega)
  unfold coupledBoxCircuitState; dsimp only
  set s0 := initBusState (1 + 6 * r) a.M'
  have h01 := rangeGadget_ext_covers_xs s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N a.x.hN_pos
    (by rw [busAt_length]; exact Nat.one_lt_two_pow (by omega)) (by rw [busAt_length]; exact hN_lt)
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have h12 := affineFormsLoop_ext a.x a.j a.M' a.hj a.hM'_x hM16
    (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3)) s1
    (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h01.1.nw_le)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h01.1.nw_le) r le_rfl
  set p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3)) _ _ s1 _ _ r le_rfl
  have h23 := coordBoxLoop_ext (2 ^ a.x.M) a.M' hM16 hY2 hY_lt a.mask a.ℓd a.ℓm a.ℓy p2.val (le_trans h01.1.nw_le p2.property) r le_rfl
  have hAll : StateExtGood s0 _ := (h01.1.trans h12.1).trans h23.1
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [s0, initBusState])
    · exact h⟩
  by_cases hw0 : w < (1 + 6 * r) * a.M'
  · by_cases c0 : w < a.M'
    · rcases h01.2 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega)) with ⟨g, hg, hgw⟩
      exact ⟨g, h23.1.gates_sub g (h12.1.gates_sub g hg), hgw⟩
    · let b := w / a.M'
      have hb_ge : 1 ≤ b := Nat.div_pos (by omega) (by omega)
      have hb_lt : b < 1 + 6 * r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw0)
      let i : Fin r := ⟨(b - 1) / 6, by omega⟩
      let t := (b - 1) % 6
      have ht : t < 6 := Nat.mod_lt _ (by decide)
      have hidx : 1 + 6 * i.val + t = b := by dsimp only [i, t]; omega
      have hw_mem : w ∈ busAt a.M' (1 + 6 * i.val + t) := by
        apply mem_busAt_of_bounds
        · rw [hidx]; exact Nat.div_mul_le_self w a.M'
        · rw [hidx]
          have hdm := Nat.div_add_mod w a.M'
          have hmod := Nat.mod_lt w (by omega : 0 < a.M')
          dsimp only [b]; nlinarith
      by_cases ht3 : t = 3
      · rw [ht3] at hw_mem
        rcases h12.2 i i.isLt w hw_mem with ⟨g, hg, hgw⟩
        exact ⟨g, h23.1.gates_sub g hg, hgw⟩
      · exact h23.2 i i.isLt t ht ht3 w hw_mem
  · exact hAll.cov_new w (by change (1 + 6 * r) * a.M' ≤ w; omega) hw

theorem coupledBoxCircuitDesc_allWiresUsed {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledBoxInstance r M₀) :
    (coupledBoxCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (coupledBoxCircuitState_stateGood hr hM₀ a) (4 * r * a.M')

theorem coupledBoxCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M₀ C_edge : ℕ), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : CoupledBoxInstance r M₀,
        (coupledBoxCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') ∧
        (coupledBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (r * a.M') ∧
        (coupledBoxCircuitDesc a).maxGateArity ≤ ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledBoxCircuitDesc a).nWires + (coupledBoxCircuitDesc a).gates.length ≤ 2 * C_edge * (r * a.M') ∧
        (coupledBoxCircuitDesc a).P = 4 * r * a.M' := by
  obtain ⟨Ce1, Cd1, hCe1, _, hloop1⟩ := affineFormsLoop_cost hL
  obtain ⟨Ce2, Cd2, hCe2, _, hloop2⟩ := coordBoxLoop_cost hL
  let Cd := max Cd1 Cd2
  obtain ⟨M₀_raw, hM₀_16, hdeg⟩ := exists_deg_threshold Cd
  let M₀ := max M₀_raw 1024
  let C_edge := Ce1 + Ce2 + 30
  refine ⟨M₀, C_edge, le_max_right _ _, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans (by dsimp only [M₀]; omega) a.hM'
  have hrM_ge : M₀_raw ≤ r * a.M' :=
    le_trans (le_trans (le_max_left _ _) a.hM') (Nat.le_mul_of_pos_left _ hr)
  have hState : (coupledBoxCircuitState a).edgeCount ≤ C_edge * (r * a.M') ∧
      ((coupledBoxCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((Cd : ℝ) * Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2)) + 96) := by
    unfold coupledBoxCircuitState; dsimp only
    set s0 := initBusState (1 + 6 * r) a.M'
    have h1 := rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
    set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
    have h2 := hloop1 a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3))
      (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3)) s1
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h1.1.1)
      (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h1.1.1) r le_rfl
    set p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3)) _ _ s1 _ _ r le_rfl
    have h3 := hloop2 (2 ^ a.x.M) a.M' (by omega) a.mask a.ℓd a.ℓm a.ℓy p2.val (le_trans h1.1.1 p2.property) r le_rfl
    constructor
    · have hs0e : s0.edgeCount = 0 := rfl
      have e1 : s1.edgeCount ≤ 14 * a.M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
      have hM_le : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
      have hring : C_edge * (r * a.M') = r * (Ce1 * a.M') + r * (Ce2 * a.M') + 30 * (r * a.M') := by
        dsimp only [C_edge]; ring
      exact le_trans h3.1 (le_trans (Nat.add_le_add_right h2.1 _) (by omega))
    · have ha0 : s0.maxGateArity = 0 := rfl
      have ha1 : (s1.maxGateArity : ℝ) ≤ 6 := by
        have : s1.maxGateArity ≤ 6 := by have := h1.2.2; omega
        exact_mod_cast this
      have hmono : Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) ≤
          Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2)) := by
        apply Real.sqrt_le_sqrt
        have hle : (a.M' : ℝ) ≤ ((r * a.M' : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left a.M' hr
        have hlog : Real.log ((a.M' : ℝ) + 2) ≤ Real.log (((r * a.M' : ℕ) : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlog0 : 0 ≤ Real.log ((a.M' : ℝ) + 2) := Real.log_nonneg (by linarith)
        exact mul_le_mul hle hlog hlog0 (by positivity)
      set Rr : ℝ := Real.sqrt (((r * a.M' : ℕ) : ℝ) * Real.log (((r * a.M' : ℕ) : ℝ) + 2))
      have hcd1 : (Cd1 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤ (Cd : ℝ) * Rr + 96 :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left hmono (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left Cd1 Cd2)) (Real.sqrt_nonneg _))) le_rfl
      have hcd2 : (Cd2 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤ (Cd : ℝ) * Rr + 96 :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left hmono (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right Cd1 Cd2)) (Real.sqrt_nonneg _))) le_rfl
      have ha2 : (p2.val.maxGateArity : ℝ) ≤ max 6 ((Cd : ℝ) * Rr + 96) :=
        le_trans h2.2 (max_le (le_trans ha1 (le_max_left _ _)) (le_trans hcd1 (le_max_right _ _)))
      exact le_trans h3.2 (max_le ha2 (le_trans hcd2 (le_max_right _ _)))
  have hGood := coupledBoxCircuitState_stateGood hr (by dsimp only [M₀]; omega) a
  have hnw : (coupledBoxCircuitDesc a).nWires ≤ (coupledBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (4 * r * a.M')
  have hgl : (coupledBoxCircuitDesc a).gates.length ≤ (coupledBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (4 * r * a.M')
  have hDegRaw := hdeg (r * a.M') hrM_ge (coupledBoxCircuitDesc a).maxGateArity hState.2
  refine ⟨hState.1, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (coupledBoxCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (coupledBoxCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (coupledBoxCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') := hState.1
    have hring : 3 * (C_edge * (r * a.M')) = 3 * C_edge * (r * a.M') := by ring
    omega
  · have hce : (coupledBoxCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') := hState.1
    have hring : 2 * (C_edge * (r * a.M')) = 2 * C_edge * (r * a.M') := by ring
    omega

end PrimeDirichletTM2.TM2.AffineCounting
