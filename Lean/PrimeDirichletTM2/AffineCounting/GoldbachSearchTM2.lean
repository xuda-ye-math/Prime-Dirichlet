import PrimeDirichletTM2.AffineCounting.GoldbachSearchLoopTM2

/-!
# Corollary 6 (`cor:goldbach`) `FinTM2` Reduction (`GoldbachSearchTM2`)

Given any `r = 2` Goldbach correlation-sum evaluation oracle `ora : GoldbachEvalOracleTM2`,
constructs all three deterministic `FinTM2` machines with `TM2IODiscipline` of
`Model.Corollary6_Goldbach` in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`:
1. `M₁` for the prefix Goldbach count `goldbachPrefix x.N x.N₀` on `encodeGoldbachPrefixInput`,
2. `M₂` for the full Goldbach count `goldbachCount x.N` on `encodeEvenGe4`, and
3. `M₃` for the lexicographically least prime pair `leastGoldbachPair x.N` (`Option (ℕ × ℕ)`)
   on `encodeEvenGe4` via `O(M)` binary search on `[2, ⌊N / 2⌋]`.
-/

open Turing Computability StateTransition BigOperators Finset
open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Input Decoders and Corollary 6 Conjuncts 1 & 2 -/

lemma encodeGoldbachPrefixInput_length (x : GoldbachPrefixInput) :
    (encodeGoldbachPrefixInput x).length = x.M := by
  simp [encodeGoldbachPrefixInput]

lemma encodeEvenGe4_length (x : EvenGe4) :
    (encodeEvenGe4 x).length = x.M := by
  simp [encodeEvenGe4, fixedWidthBits]

private noncomputable def ptmRawPairToNat2 :
    PTM2 (pairBitEnc _root_.id _root_.id) nat2Enc
      (fun p : List Bool × List Bool => (bitsToNatList p.1, bitsToNatList p.2)) :=
  let m1 := ((PTM2.fst _root_.id _root_.id).comp ptmRawToBoolList).comp ptmBitsToNatList
  let m2 := ((PTM2.snd _root_.id _root_.id).comp ptmRawToBoolList).comp ptmBitsToNatList
  m1.pair m2

private noncomputable def tmRawPairToNat2 := ptmRawPairToNat2.spec
private lemma polyTM2_rawPairToNat2 : PolyTM2 tmRawPairToNat2 := ptmRawPairToNat2.poly
attribute [irreducible] tmRawPairToNat2

/-- Polynomial-time decoder `encodeGoldbachPrefixInput x ↦ gmbKeyEnc x = nat2Enc (x.N, x.N₀)`. -/
private noncomputable def tmDecodeGoldbachPrefix :
    TM2Spec encodeGoldbachPrefixInput gmbKeyEnc _root_.id :=
  (TM2Spec.comp tmDecodeBoolPairRaw tmRawPairToNat2).pullback encodeGoldbachPrefixInput
    (fun _ => rfl) (fun x => by
      have hN : x.N < 2 ^ x.M := goldbachPrefixInput_N_lt_two_pow x
      have hN0 : x.N₀ < 2 ^ x.M := lt_of_le_of_lt (le_trans x.hN₀_hi (Nat.div_le_self _ _)) hN
      have hf1 : (encodeGoldbachPrefixInput x).map Prod.fst = fixedWidthBits x.M x.N := by
        simp [encodeGoldbachPrefixInput, fixedWidthBits, Function.comp_def]
      have hf2 : (encodeGoldbachPrefixInput x).map Prod.snd = fixedWidthBits x.M x.N₀ := by
        simp [encodeGoldbachPrefixInput, fixedWidthBits, Function.comp_def]
      dsimp only [id_eq, gmbKeyEnc]
      rw [hf1, hf2, bitsToNatList_fixedWidthBits hN, bitsToNatList_fixedWidthBits hN0])

private lemma tmDecodeGoldbachPrefix_poly :
    ∃ C d : ℕ, ∀ x : GoldbachPrefixInput,
      tmDecodeGoldbachPrefix.timeOf x ≤ C * x.M ^ d ∧
      tmDecodeGoldbachPrefix.spaceOf x ≤ C * x.M ^ d := by
  rcases polyTM2_rawPairToNat2 with ⟨C1, d1, hC1⟩
  set D := max d1 1
  set K := 10 * (C1 + 20) * 10 ^ D
  refine ⟨K, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := le_max_right _ _
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hD1
  have hInL : (encodeGoldbachPrefixInput x).length = M := encodeGoldbachPrefixInput_length x
  have hN : x.N < 2 ^ M := goldbachPrefixInput_N_lt_two_pow x
  have hN0 : x.N₀ < 2 ^ M := lt_of_le_of_lt (le_trans x.hN₀_hi (Nat.div_le_self _ _)) hN
  have hf1 : (encodeGoldbachPrefixInput x).map Prod.fst = fixedWidthBits M x.N := by
    simp [encodeGoldbachPrefixInput, fixedWidthBits, Function.comp_def]; rfl
  have hf2 : (encodeGoldbachPrefixInput x).map Prod.snd = fixedWidthBits M x.N₀ := by
    simp [encodeGoldbachPrefixInput, fixedWidthBits, Function.comp_def]; rfl
  have hMidL : (pairBitEnc _root_.id _root_.id
      ((encodeGoldbachPrefixInput x).map Prod.fst, (encodeGoldbachPrefixInput x).map Prod.snd)).length = 3 * M + 2 := by
    rw [pairBitEnc_length]; simp [hInL]; omega
  have hOutL : (nat2Enc (bitsToNatList ((encodeGoldbachPrefixInput x).map Prod.fst),
      bitsToNatList ((encodeGoldbachPrefixInput x).map Prod.snd))).length ≤ 3 * M + 4 := by
    rw [hf1, hf2, bitsToNatList_fixedWidthBits hN, bitsToNatList_fixedWidthBits hN0]
    exact goldbachKey_length_le x
  have h0 := tmDecodeBoolPairRaw_cost (encodeGoldbachPrefixInput x)
  have h1 := hC1 ((encodeGoldbachPrefixInput x).map Prod.fst, (encodeGoldbachPrefixInput x).map Prod.snd)
  have hpow : (3 * M + 2 + 1) ^ d1 ≤ 10 ^ D * M ^ D := by
    calc (3 * M + 2 + 1) ^ d1 ≤ (10 * M) ^ d1 := Nat.pow_le_pow_left (by omega) d1
      _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 10 ^ D * M ^ D := Nat.mul_pow 10 M D
  have h1t : tmRawPairToNat2.timeOf
      ((encodeGoldbachPrefixInput x).map Prod.fst, (encodeGoldbachPrefixInput x).map Prod.snd) ≤
      C1 * (10 ^ D * M ^ D) := by
    rw [hMidL] at h1; exact le_trans h1.1 (Nat.mul_le_mul_left C1 hpow)
  have h1s : tmRawPairToNat2.spaceOf
      ((encodeGoldbachPrefixInput x).map Prod.fst, (encodeGoldbachPrefixInput x).map Prod.snd) ≤
      C1 * (10 ^ D * M ^ D) := by
    rw [hMidL] at h1; exact le_trans h1.2 (Nat.mul_le_mul_left C1 hpow)
  have h10 : 10 * M ≤ 10 ^ D * M ^ D := by
    have : 10 ≤ 10 ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 10) hD1
    exact Nat.mul_le_mul this hMD
  have hKeq : K * M ^ D = 10 * C1 * (10 ^ D * M ^ D) + 200 * (10 ^ D * M ^ D) := by dsimp only [K]; ring
  have hC1eq : 10 * C1 * (10 ^ D * M ^ D) = 10 * (C1 * (10 ^ D * M ^ D)) := by ring
  have hMidL' : (pairBitEnc (fun l : List Bool => l) (fun l : List Bool => l)
      ((encodeGoldbachPrefixInput x).map Prod.fst, (encodeGoldbachPrefixInput x).map Prod.snd)).length = 3 * M + 2 := hMidL
  have hS := tm2Spec_comp_spaceOf_le tmDecodeBoolPairRaw tmRawPairToNat2 (encodeGoldbachPrefixInput x)
  change (TM2Spec.comp tmDecodeBoolPairRaw tmRawPairToNat2).timeOf (encodeGoldbachPrefixInput x) ≤ _ ∧
    (TM2Spec.comp tmDecodeBoolPairRaw tmRawPairToNat2).spaceOf (encodeGoldbachPrefixInput x) ≤ _
  rw [tm2Spec_comp_timeOf, hInL, hMidL']
  rw [hInL] at h0
  rw [hInL, hMidL'] at hS
  dsimp only at hS ⊢
  omega
attribute [irreducible] tmDecodeGoldbachPrefix

/-- **Corollary 6, Conjunct 1 (`M₁`)**: strict-IO `FinTM2` computing `goldbachPrefix x.N x.N₀`
on `encodeGoldbachPrefixInput` in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary6_prefix_of_goldbachEval (ora : GoldbachEvalOracleTM2) :
    ∃ M₁ : TM2ComputableInTimeSpace encodeGoldbachPrefixInput natBitEnc
        (fun x => goldbachPrefix x.N x.N₀),
      TM2IODiscipline M₁.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : GoldbachPrefixInput,
          (M₁.time (encodeGoldbachPrefixInput x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₁.space (encodeGoldbachPrefixInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  let Mspec := TM2Spec.comp tmDecodeGoldbachPrefix (tmGoldbachPrefixCore ora)
  obtain ⟨Cd, dd, hCd⟩ := tmDecodeGoldbachPrefix_poly
  obtain ⟨At, dt, As, ds, hCore⟩ := tmGoldbachPrefixCore_bounds ora
  set Dt := max (max dd dt) 1
  set Ds := max (max dd ds) 1
  set Kt := 2 * Cd + 2 * At + 100
  set Ks := Cd + As + 100
  refine strictIO_of_tm2Spec_subexp Mspec (fun x => x.M)
    (fun x => by have := goldbachPrefixInput_M_ge_3 x; omega)
    _root_.id encodeGoldbachPrefixInput_length 1
    (fun x => by rw [encodeGoldbachPrefixInput_length]; omega)
    ora.hc_t Kt Dt Ks Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDt1 : 1 ≤ Dt := le_max_right _ _
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hInL : (encodeGoldbachPrefixInput x).length = M := encodeGoldbachPrefixInput_length x
    have hMidL : (gmbKeyEnc x).length ≤ 3 * M + 4 := goldbachKey_length_le x
    have hOutL : (natEnc (goldbachPrefix x.N x.N₀)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N x) (le_of_lt (goldbachPrefixInput_N_lt_two_pow x)))
    have hdt : tmDecodeGoldbachPrefix.timeOf x ≤ Cd * M ^ Dt :=
      le_trans (hCd x).1 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)))
    have hNat : Mspec.timeOf x ≤ 2 * (tmGoldbachPrefixCore ora).timeOf x + 2 * Cd * M ^ Dt + 60 * M ^ Dt := by
      dsimp only [Mspec]; rw [tm2Spec_comp_timeOf]; dsimp only [id_eq]
      have : 2 * Cd * M ^ Dt = 2 * (Cd * M ^ Dt) := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hCoreR : ((tmGoldbachPrefixCore ora).timeOf x : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by
      have hp : (M : ℝ) ^ dt ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ (by exact_mod_cast hM1) (by dsimp only [Dt]; omega)
      exact le_trans (hCore x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
    have hNatR : (Mspec.timeOf x : ℝ) ≤
        2 * ((tmGoldbachPrefixCore ora).timeOf x : ℝ) + (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast; linarith only [hcast]
    have hPolR : (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt ≤ (2 * (Cd : ℝ) + 60) * ((M : ℝ) ^ Dt * E) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hE1
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (2 * (At : ℝ) + 2 * (Cd : ℝ) + 100) * ((M : ℝ) ^ Dt * E) := by dsimp only [Kt]; push_cast; ring
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hE1)
    linarith only [hNatR, hCoreR, hPolR, hKtR, hPos]
  · set M := x.M
    have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hInL : (encodeGoldbachPrefixInput x).length = M := encodeGoldbachPrefixInput_length x
    have hMidL : (gmbKeyEnc x).length ≤ 3 * M + 4 := goldbachKey_length_le x
    have hOutL : (natEnc (goldbachPrefix x.N x.N₀)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N x) (le_of_lt (goldbachPrefixInput_N_lt_two_pow x)))
    have hds : tmDecodeGoldbachPrefix.spaceOf x ≤ Cd * M ^ Ds :=
      le_trans (hCd x).2 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hcs : (tmGoldbachPrefixCore ora).spaceOf x ≤ As * M ^ Ds :=
      le_trans (hCore x).2 (Nat.mul_le_mul_left As (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hS := tm2Spec_comp_spaceOf_le tmDecodeGoldbachPrefix (tmGoldbachPrefixCore ora) x
    dsimp only [id_eq] at hS
    have hKeq : Ks * M ^ Ds = Cd * M ^ Ds + As * M ^ Ds + 100 * M ^ Ds := by dsimp only [Ks]; ring
    change (TM2Spec.comp tmDecodeGoldbachPrefix (tmGoldbachPrefixCore ora)).spaceOf x ≤ _
    omega

/-- Polynomial-time decoder `encodeEvenGe4 x ↦ natEnc x.N`. -/
private noncomputable def tmDecodeEvenGe4 :
    TM2Spec encodeEvenGe4 natEnc (fun x => x.N) :=
  (TM2Spec.comp tmRawBitsToBoolListBit ptmBitsToNatList.spec).pullback encodeEvenGe4
    (fun _ => rfl) (fun x => by
      dsimp only [encodeEvenGe4, id_eq]
      rw [bitsToNatList_fixedWidthBits (evenGe4_N_lt_two_pow x)])

private lemma tmDecodeEvenGe4_poly :
    ∃ C d : ℕ, ∀ x : EvenGe4,
      tmDecodeEvenGe4.timeOf x ≤ C * x.M ^ d ∧ tmDecodeEvenGe4.spaceOf x ≤ C * x.M ^ d := by
  have hpoly : PolyTM2 (TM2Spec.comp tmRawBitsToBoolListBit ptmBitsToNatList.spec) :=
    polyTM2_rawBitsToBoolListBit.comp ptmBitsToNatList.poly
  rcases hpoly with ⟨C, d, hC⟩
  set D := max d 1
  refine ⟨C * 2 ^ D, D, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := evenGe4_M_ge_3 x
  have hL : (encodeEvenGe4 x).length = x.M := encodeEvenGe4_length x
  have hp : ((encodeEvenGe4 x).length + 1) ^ d ≤ 2 ^ D * x.M ^ D := by
    rw [hL]
    calc (x.M + 1) ^ d ≤ (2 * x.M) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (2 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 2 ^ D * x.M ^ D := Nat.mul_pow 2 x.M D
  have hx := hC (encodeEvenGe4 x)
  exact ⟨le_trans hx.1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp),
         le_trans hx.2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp)⟩
attribute [irreducible] tmDecodeEvenGe4

/-- Valid `GoldbachPrefixInput` `(x.N, x.N / 2)` attached to `x : EvenGe4`. -/
def evenGe4Half (x : EvenGe4) : GoldbachPrefixInput :=
  ⟨x.N, x.N / 2, x.hN, x.hEven, by have := x.hN; omega, le_rfl⟩

private noncomputable def ptmNatPairHalf : PTM2 natEnc nat2Enc (fun n => (n, n / 2)) :=
  (PTM2.id natEnc).pair (((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 2)).comp PTM2.natDiv)

private noncomputable def tmNatPairHalf := ptmNatPairHalf.spec
private lemma polyTM2_natPairHalf : PolyTM2 tmNatPairHalf := ptmNatPairHalf.poly
attribute [irreducible] tmNatPairHalf

private noncomputable def tmGoldbachCountCore (ora : GoldbachEvalOracleTM2) :
    TM2Spec (fun x : EvenGe4 => natEnc x.N) natEnc (fun x : EvenGe4 => goldbachCount x.N) :=
  let mHalf : TM2Spec (fun x : EvenGe4 => natEnc x.N) gmbKeyEnc evenGe4Half :=
    tmNatPairHalf.pullback (fun x : EvenGe4 => x.N) (fun _ => rfl) (fun _ => rfl)
  (TM2Spec.comp mHalf (tmGoldbachPrefixCore ora)).pullback _root_.id (fun _ => rfl) (fun _ => rfl)

private lemma tmGoldbachCountCore_bounds (ora : GoldbachEvalOracleTM2) :
    ∃ At dt As ds : ℕ, ∀ x : EvenGe4,
      ((tmGoldbachCountCore ora).timeOf x : ℝ) ≤ (At : ℝ) * (x.M : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmGoldbachCountCore ora).spaceOf x ≤ As * x.M ^ ds := by
  rcases polyTM2_natPairHalf with ⟨Ch, dh, hCh⟩
  obtain ⟨At, dt, As, ds, hCore⟩ := tmGoldbachPrefixCore_bounds ora
  set Dt := max (max dh dt) 1
  set Ds := max (max dh ds) 1
  set Kt := 2 * Ch * 2 ^ Dt + 2 * At + 100
  set Ks := Ch * 2 ^ Ds + As + 100
  refine ⟨Kt, Dt, Ks, Ds, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hNL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hMidL : (gmbKeyEnc (evenGe4Half x)).length ≤ 3 * M + 4 := goldbachKey_length_le (evenGe4Half x)
  have hOutL : (natEnc (goldbachCount x.N)).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N (evenGe4Half x)) (le_of_lt (evenGe4_N_lt_two_pow x)))
  have hHalf := hCh x.N
  have hC := hCore (evenGe4Half x)
  change ((tmGoldbachPrefixCore ora).timeOf (evenGe4Half x) : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ dt *
      (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ∧
    (tmGoldbachPrefixCore ora).spaceOf (evenGe4Half x) ≤ As * M ^ ds at hC
  let mHalf : TM2Spec (fun x : EvenGe4 => natEnc x.N) gmbKeyEnc evenGe4Half :=
    tmNatPairHalf.pullback (fun x : EvenGe4 => x.N) (fun _ => rfl) (fun _ => rfl)
  constructor
  · have hDt1 : 1 ≤ Dt := by dsimp only [Dt]; omega
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hp : (M + 1) ^ dh ≤ 2 ^ Dt * M ^ Dt := by
      calc (M + 1) ^ dh ≤ (2 * M) ^ dh := Nat.pow_le_pow_left (by omega) dh
        _ ≤ (2 * M) ^ Dt := Nat.pow_le_pow_right (by omega) (by dsimp only [Dt]; omega)
        _ = 2 ^ Dt * M ^ Dt := Nat.mul_pow 2 M Dt
    have hHt : tmNatPairHalf.timeOf x.N ≤ (Ch * 2 ^ Dt) * M ^ Dt := by
      rw [hNL] at hHalf; rw [mul_assoc]; exact le_trans hHalf.1 (Nat.mul_le_mul_left Ch hp)
    have hNat : (tmGoldbachCountCore ora).timeOf x ≤
        2 * (tmGoldbachPrefixCore ora).timeOf (evenGe4Half x) + 2 * (Ch * 2 ^ Dt) * M ^ Dt + 60 * M ^ Dt := by
      change (TM2Spec.comp mHalf (tmGoldbachPrefixCore ora)).timeOf x ≤ _
      rw [tm2Spec_comp_timeOf]
      change 2 * tmNatPairHalf.timeOf x.N +
        2 * (tmGoldbachPrefixCore ora).timeOf (evenGe4Half x) +
        4 * (natEnc x.N).length + 4 * (gmbKeyEnc (evenGe4Half x)).length +
        4 * (natEnc (goldbachCount x.N)).length + 18 ≤ _
      have hr : 2 * (Ch * 2 ^ Dt) * M ^ Dt = 2 * ((Ch * 2 ^ Dt) * M ^ Dt) := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hCR : ((tmGoldbachPrefixCore ora).timeOf (evenGe4Half x) : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by
      have hp1 : (M : ℝ) ^ dt ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ (by exact_mod_cast hM1) (by dsimp only [Dt]; omega)
      exact le_trans hC.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
    have hNatR : ((tmGoldbachCountCore ora).timeOf x : ℝ) ≤
        2 * ((tmGoldbachPrefixCore ora).timeOf (evenGe4Half x) : ℝ) +
        (2 * ((Ch * 2 ^ Dt : ℕ) : ℝ) + 60) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast ⊢; linarith only [hcast]
    have hPolR : (2 * ((Ch * 2 ^ Dt : ℕ) : ℝ) + 60) * (M : ℝ) ^ Dt ≤
        (2 * ((Ch * 2 ^ Dt : ℕ) : ℝ) + 60) * ((M : ℝ) ^ Dt * E) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hE1
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (2 * (At : ℝ) + 2 * ((Ch * 2 ^ Dt : ℕ) : ℝ) + 100) * ((M : ℝ) ^ Dt * E) := by
      dsimp only [Kt]; push_cast; ring
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hE1)
    linarith only [hNatR, hCR, hPolR, hKtR, hPos]
  · have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hp : (M + 1) ^ dh ≤ 2 ^ Ds * M ^ Ds := by
      calc (M + 1) ^ dh ≤ (2 * M) ^ dh := Nat.pow_le_pow_left (by omega) dh
        _ ≤ (2 * M) ^ Ds := Nat.pow_le_pow_right (by omega) (by dsimp only [Ds]; omega)
        _ = 2 ^ Ds * M ^ Ds := Nat.mul_pow 2 M Ds
    have hHs : tmNatPairHalf.spaceOf x.N ≤ (Ch * 2 ^ Ds) * M ^ Ds := by
      rw [hNL] at hHalf; rw [mul_assoc]; exact le_trans hHalf.2 (Nat.mul_le_mul_left Ch hp)
    have hCs : (tmGoldbachPrefixCore ora).spaceOf (evenGe4Half x) ≤ As * M ^ Ds :=
      le_trans hC.2 (Nat.mul_le_mul_left As (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hS := tm2Spec_comp_spaceOf_le mHalf (tmGoldbachPrefixCore ora) x
    change (TM2Spec.comp mHalf (tmGoldbachPrefixCore ora)).spaceOf x ≤ _
    have hKs : Ks * M ^ Ds = (Ch * 2 ^ Ds) * M ^ Ds + As * M ^ Ds + 100 * M ^ Ds := by dsimp only [Ks]; ring
    change _ ≤ tmNatPairHalf.spaceOf x.N + (tmGoldbachPrefixCore ora).spaceOf (evenGe4Half x) +
      2 * (natEnc x.N).length + (gmbKeyEnc (evenGe4Half x)).length +
      2 * (natEnc (goldbachCount x.N)).length + 1 at hS
    omega
attribute [irreducible] tmGoldbachCountCore

/-- **Corollary 6, Conjunct 2 (`M₂`)**: strict-IO `FinTM2` computing `goldbachCount x.N`
on `encodeEvenGe4` in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary6_count_of_goldbachEval (ora : GoldbachEvalOracleTM2) :
    ∃ M₂ : TM2ComputableInTimeSpace encodeEvenGe4 natBitEnc (fun x => goldbachCount x.N),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : EvenGe4,
          (M₂.time (encodeEvenGe4 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  let Mdec : TM2Spec encodeEvenGe4 (fun x : EvenGe4 => natEnc x.N) _root_.id :=
    tmDecodeEvenGe4.pullback _root_.id (fun _ => rfl) (fun _ => rfl)
  let Mspec := TM2Spec.comp Mdec (tmGoldbachCountCore ora)
  obtain ⟨Cd, dd, hCd⟩ := tmDecodeEvenGe4_poly
  obtain ⟨At, dt, As, ds, hCore⟩ := tmGoldbachCountCore_bounds ora
  set Dt := max (max dd dt) 1
  set Ds := max (max dd ds) 1
  set Kt := 2 * Cd + 2 * At + 100
  set Ks := Cd + As + 100
  refine strictIO_of_tm2Spec_subexp Mspec (fun x => x.M)
    (fun x => by have := evenGe4_M_ge_3 x; omega)
    _root_.id encodeEvenGe4_length 1
    (fun x => by rw [encodeEvenGe4_length]; omega)
    ora.hc_t Kt Dt Ks Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDt1 : 1 ≤ Dt := le_max_right _ _
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hInL : (encodeEvenGe4 x).length = M := encodeEvenGe4_length x
    have hMidL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
    have hOutL : (natEnc (goldbachCount x.N)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N (evenGe4Half x)) (le_of_lt (evenGe4_N_lt_two_pow x)))
    have hdt : Mdec.timeOf x ≤ Cd * M ^ Dt :=
      le_trans (hCd x).1 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)))
    have hNat : Mspec.timeOf x ≤ 2 * (tmGoldbachCountCore ora).timeOf x + 2 * Cd * M ^ Dt + 60 * M ^ Dt := by
      dsimp only [Mspec]; rw [tm2Spec_comp_timeOf]; dsimp only [id_eq]
      have : 2 * Cd * M ^ Dt = 2 * (Cd * M ^ Dt) := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hCR : ((tmGoldbachCountCore ora).timeOf x : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by
      have hp : (M : ℝ) ^ dt ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ (by exact_mod_cast hM1) (by dsimp only [Dt]; omega)
      exact le_trans (hCore x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
    have hNatR : (Mspec.timeOf x : ℝ) ≤
        2 * ((tmGoldbachCountCore ora).timeOf x : ℝ) + (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast; linarith only [hcast]
    have hPolR : (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt ≤ (2 * (Cd : ℝ) + 60) * ((M : ℝ) ^ Dt * E) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hE1
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (2 * (At : ℝ) + 2 * (Cd : ℝ) + 100) * ((M : ℝ) ^ Dt * E) := by dsimp only [Kt]; push_cast; ring
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hE1)
    linarith only [hNatR, hCR, hPolR, hKtR, hPos]
  · set M := x.M
    have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hInL : (encodeEvenGe4 x).length = M := encodeEvenGe4_length x
    have hMidL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
    have hOutL : (natEnc (goldbachCount x.N)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N (evenGe4Half x)) (le_of_lt (evenGe4_N_lt_two_pow x)))
    have hds : Mdec.spaceOf x ≤ Cd * M ^ Ds :=
      le_trans (hCd x).2 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hcs : (tmGoldbachCountCore ora).spaceOf x ≤ As * M ^ Ds :=
      le_trans (hCore x).2 (Nat.mul_le_mul_left As (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hS := tm2Spec_comp_spaceOf_le Mdec (tmGoldbachCountCore ora) x
    dsimp only [id_eq] at hS
    have hKeq : Ks * M ^ Ds = Cd * M ^ Ds + As * M ^ Ds + 100 * M ^ Ds := by dsimp only [Ks]; ring
    change (TM2Spec.comp Mdec (tmGoldbachCountCore ora)).spaceOf x ≤ _
    omega

/-! ## Section 2: Conjunct 3 (`leastGoldbachPair`) and Main Corollary 6 Theorem -/

private def gbInitState (x : EvenGe4) : GoldbachSearchState :=
  ⟨(x, (2, x.N / 2)), ⟨le_rfl, by dsimp only; have := x.hN; omega, le_rfl⟩⟩

lemma gbFinal_init_eq_leastGoldbachPair (x : EvenGe4) :
    (if decide (0 < goldbachCount x.N) then some (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x))
     else none) = leastGoldbachPair x.N := by
  unfold leastGoldbachPair
  split_ifs with h1 h2 h2
  · have hspec := gbFinal_spec (gbInitState x)
      (by unfold gbInitState goldbachPrefix; simp)
      (by simpa [gbInitState, goldbachCount] using of_decide_eq_true h1)
    dsimp only [gbInitState] at hspec
    have hP : ∀ m, goldbachPrefix x.N m =
        ((Finset.Icc 2 m).filter (fun p => p.Prime ∧ (x.N - p).Prime)).card := fun _ => rfl
    have hfg : gbFinal (gbInitState x) = Nat.find h2 :=
      binSearch_natFind_eq (lo0 := 2) (A := 2) (B := x.N / 2)
        (fun p => p.Prime ∧ (x.N - p).Prime) le_rfl (by have := x.hN; omega) hspec.1 hspec.2.1
        (by rw [← hP, ← hP, hspec.2.2.1]; unfold goldbachPrefix; simp)
        (by rw [← hP, ← hP, hspec.2.2.1]; exact hspec.2.2.2) h2
    simp only [hfg]
  · exfalso
    have hpos : 0 < goldbachCount x.N := of_decide_eq_true h1
    have his := (leastGoldbachPair_isSome_iff x.N).mpr hpos
    unfold leastGoldbachPair at his
    simp [h2] at his
  · exfalso
    have h0 : ¬ (0 < goldbachCount x.N) := by intro hc; exact h1 (decide_eq_true hc)
    have his : (leastGoldbachPair x.N).isSome := by unfold leastGoldbachPair; simp [h2]
    exact h0 ((leastGoldbachPair_isSome_iff x.N).mp his)
  · rfl

private lemma optionNatPairEnc_leastGoldbach_length_le (x : EvenGe4) :
    (optionNatPairEnc (leastGoldbachPair x.N)).length ≤ 3 * x.M + 8 := by
  have hNL : (natEnc x.N).length = x.M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hPL : (natEnc (gbFinal (gbInitState x))).length ≤ x.M :=
    hNL ▸ natEnc_length_mono (le_trans (gbFinal_bounds (gbInitState x)).2 (Nat.div_le_self _ _))
  have hQL : (natEnc (x.N - gbFinal (gbInitState x))).length ≤ x.M :=
    hNL ▸ natEnc_length_mono (Nat.sub_le _ _)
  rw [← gbFinal_init_eq_leastGoldbachPair x]
  cases decide (0 < goldbachCount x.N)
  · simp [optionNatPairEnc]
  · simp only [↓reduceIte, optionNatPairEnc, natPairEnc, List.length_cons, List.length_append,
      List.length_map, List.length_nil]
    change (natEnc (gbFinal (gbInitState x))).length + 1 + (natEnc (x.N - gbFinal (gbInitState x))).length + 1 ≤ _
    omega

private noncomputable def ptmGbInit : PTM2 natEnc nat3Enc (fun n => (n, (2, n / 2))) :=
  let mHalf := ((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 2)).comp PTM2.natDiv
  (PTM2.id natEnc).pair ((PTM2.const natEnc natEnc 2).pair mHalf)

private noncomputable def tmGbInitRaw := ptmGbInit.spec
private lemma polyTM2_gbInitRaw : PolyTM2 tmGbInitRaw := ptmGbInit.poly
attribute [irreducible] tmGbInitRaw

private noncomputable def ptmGbPack :
    PTM2 (pairBitEnc natEnc (pairBitEnc natEnc natEnc)) (pairBitEnc boolBitEnc nat2Enc)
      (fun p : ℕ × (ℕ × ℕ) => (decide (0 < p.2.1), (p.2.2, p.1 - p.2.2))) :=
  let mN := PTM2.fst natEnc nat2Enc
  let mCnt := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mP := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mFlag := ((PTM2.const _ natEnc 0).pair mCnt).comp PTM2.natLt
  let mQ := (mN.pair mP).comp PTM2.natSub
  mFlag.pair (mP.pair mQ)

private noncomputable def tmGbPackRaw := ptmGbPack.spec
private lemma polyTM2_gbPackRaw : PolyTM2 tmGbPackRaw := ptmGbPack.poly
attribute [irreducible] tmGbPackRaw

private noncomputable def tmGbSearchFromN (ora : GoldbachEvalOracleTM2) :
    TM2Spec (fun x : EvenGe4 => natEnc x.N) optionNatPairEnc (fun x => leastGoldbachPair x.N) :=
  let mInit : TM2Spec (fun x : EvenGe4 => natEnc x.N) gbStateEnc gbInitState :=
    tmGbInitRaw.pullback (fun x : EvenGe4 => x.N) (fun _ => rfl) (fun _ => rfl)
  let mFind := TM2Spec.comp mInit (tmGoldbachSearchLoop ora)
  let mCnt := tmGoldbachCountCore ora
  let mAll := TM2Spec.pair (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)) (TM2Spec.pair mCnt mFind)
  let mPack : TM2Spec (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc)
      (pairBitEnc boolBitEnc nat2Enc)
      (fun p : EvenGe4 × (ℕ × ℕ) => (decide (0 < p.2.1), (p.2.2, p.1.N - p.2.2))) :=
    tmGbPackRaw.pullback (fun p : EvenGe4 × (ℕ × ℕ) => (p.1.N, p.2)) (fun _ => rfl) (fun _ => rfl)
  (TM2Spec.comp (TM2Spec.comp mAll mPack) tmBoolNatPairToOpt).pullback _root_.id
    (fun _ => rfl) (fun x => by
      dsimp only [id_eq]
      rw [gbFinal_init_eq_leastGoldbachPair x])

private lemma tmGbSearchFromN_bounds (ora : GoldbachEvalOracleTM2) :
    ∃ At dt As ds : ℕ, ∀ x : EvenGe4,
      ((tmGbSearchFromN ora).timeOf x : ℝ) ≤ (At : ℝ) * (x.M : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmGbSearchFromN ora).spaceOf x ≤ As * x.M ^ ds := by
  rcases polyTM2_gbInitRaw with ⟨Ci, di, hCi⟩
  rcases polyTM2_gbPackRaw with ⟨Cp, dp, hCp⟩
  obtain ⟨Ac, dc, Asc, dsc, hCntB⟩ := tmGoldbachCountCore_bounds ora
  set Dt := max (max (max di dp) (max dc (gbStepDt ora + 1))) 2
  set Ds := max (max (max di dp) (max dsc (gbStepDs ora))) 1
  set Kt := 32 * Ci * 2 ^ Dt + 4 * Cp * 20 ^ Dt + 16 * Ac + 400 * (gbStepAt ora + 1) + 20000
  set Ks := Ci * 2 ^ Ds + Cp * 20 ^ Ds + Asc + gbStepAs ora + 5000
  refine ⟨Kt, Dt, Ks, Ds, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hNL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hSt0 : (gbStateEnc (gbInitState x)).length ≤ 6 * M + 6 := gbStateEnc_length_le (gbInitState x)
  have hPL : (natEnc (gbFinal (gbInitState x))).length ≤ M :=
    hNL ▸ natEnc_length_mono (le_trans (gbFinal_bounds (gbInitState x)).2 (Nat.div_le_self _ _))
  have hCntL : (natEnc (goldbachCount x.N)).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N (evenGe4Half x)) (le_of_lt (evenGe4_N_lt_two_pow x)))
  have hQL : (natEnc (x.N - gbFinal (gbInitState x))).length ≤ M :=
    hNL ▸ natEnc_length_mono (Nat.sub_le _ _)
  have hCF_L : (nat2Enc (goldbachCount x.N, gbFinal (gbInitState x))).length ≤ 3 * M + 4 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hAll_L : (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc
      (x, (goldbachCount x.N, gbFinal (gbInitState x)))).length ≤ 5 * M + 6 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPack_L : (pairBitEnc boolBitEnc nat2Enc
      (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)))).length ≤ 3 * M + 8 := by
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
  have hOpt_L : (optionNatPairEnc (leastGoldbachPair x.N)).length ≤ 3 * M + 8 :=
    optionNatPairEnc_leastGoldbach_length_le x
  have hOptC := tmBoolNatPairToOpt_cost (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)))
  let mInit : TM2Spec (fun x : EvenGe4 => natEnc x.N) gbStateEnc gbInitState :=
    tmGbInitRaw.pullback (fun x : EvenGe4 => x.N) (fun _ => rfl) (fun _ => rfl)
  let mFind := TM2Spec.comp mInit (tmGoldbachSearchLoop ora)
  let mCnt := tmGoldbachCountCore ora
  let mAll := TM2Spec.pair (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)) (TM2Spec.pair mCnt mFind)
  let mPack : TM2Spec (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc)
      (pairBitEnc boolBitEnc nat2Enc)
      (fun p : EvenGe4 × (ℕ × ℕ) => (decide (0 < p.2.1), (p.2.2, p.1.N - p.2.2))) :=
    tmGbPackRaw.pullback (fun p : EvenGe4 × (ℕ × ℕ) => (p.1.N, p.2)) (fun _ => rfl) (fun _ => rfl)
  constructor
  · have hDt1 : 1 ≤ Dt := by dsimp only [Dt]; omega
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hInitT : tmGbInitRaw.timeOf x.N ≤ (Ci * 2 ^ Dt) * M ^ Dt := by
      have h1 := (hCi x.N).1; rw [hNL] at h1
      have hp : (M + 1) ^ di ≤ 2 ^ Dt * M ^ Dt := by
        calc (M + 1) ^ di ≤ (2 * M) ^ di := Nat.pow_le_pow_left (by omega) di
          _ ≤ (2 * M) ^ Dt := Nat.pow_le_pow_right (by omega) (by dsimp only [Dt]; omega)
          _ = 2 ^ Dt * M ^ Dt := Nat.mul_pow 2 M Dt
      rw [mul_assoc]; exact le_trans h1 (Nat.mul_le_mul_left Ci hp)
    have hPackT : tmGbPackRaw.timeOf (x.N, (goldbachCount x.N, gbFinal (gbInitState x))) ≤ (Cp * 20 ^ Dt) * M ^ Dt := by
      have h1 := (hCp (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).1
      have hlen : (pairBitEnc natEnc nat2Enc (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1 ≤ 20 * M := by
        change (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc (x, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1 ≤ _
        omega
      have hp : ((pairBitEnc natEnc (pairBitEnc natEnc natEnc) (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1) ^ dp ≤ 20 ^ Dt * M ^ Dt := by
        calc _ ≤ (20 * M) ^ dp := Nat.pow_le_pow_left hlen dp
          _ ≤ (20 * M) ^ Dt := Nat.pow_le_pow_right (by omega) (by dsimp only [Dt]; omega)
          _ = 20 ^ Dt * M ^ Dt := Nat.mul_pow 20 M Dt
      rw [mul_assoc]; exact le_trans h1 (Nat.mul_le_mul_left Cp hp)
    have hNat : (tmGbSearchFromN ora).timeOf x ≤
        16 * (tmGoldbachCountCore ora).timeOf x +
        32 * (tmGoldbachSearchLoop ora).timeOf (gbInitState x) +
        (32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000) * M ^ Dt := by
      have ht1 : (tmGbSearchFromN ora).timeOf x =
          2 * (TM2Spec.comp mAll mPack).timeOf x +
          2 * tmBoolNatPairToOpt.timeOf (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x))) +
          4 * (natEnc x.N).length +
          4 * (pairBitEnc boolBitEnc nat2Enc (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)))).length +
          4 * (optionNatPairEnc (leastGoldbachPair x.N)).length + 18 := by
        change (TM2Spec.comp (TM2Spec.comp mAll mPack) tmBoolNatPairToOpt).timeOf x = _
        rw [tm2Spec_comp_timeOf]
        have heq : (optionNatPairEnc (if decide (0 < goldbachCount x.N) then some (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)) else none)).length =
            (optionNatPairEnc (leastGoldbachPair x.N)).length := by rw [gbFinal_init_eq_leastGoldbachPair x]
        exact congrArg (fun z => 2 * (TM2Spec.comp mAll mPack).timeOf x +
          2 * tmBoolNatPairToOpt.timeOf (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x))) +
          4 * (natEnc x.N).length +
          4 * (pairBitEnc boolBitEnc nat2Enc (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)))).length +
          4 * z + 18) heq
      have ht2 : (TM2Spec.comp mAll mPack).timeOf x =
          2 * mAll.timeOf x + 2 * tmGbPackRaw.timeOf (x.N, (goldbachCount x.N, gbFinal (gbInitState x))) +
          4 * (natEnc x.N).length +
          4 * (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc (x, (goldbachCount x.N, gbFinal (gbInitState x)))).length +
          4 * (pairBitEnc boolBitEnc nat2Enc (decide (0 < goldbachCount x.N), (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)))).length + 18 := by
        rw [tm2Spec_comp_timeOf]; rfl
      have ht3 : mAll.timeOf x =
          2 * (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)).timeOf x +
          2 * (TM2Spec.pair mCnt mFind).timeOf x +
          6 * (natEnc x.N).length + 4 * (natEnc x.N).length +
          4 * (nat2Enc (goldbachCount x.N, gbFinal (gbInitState x))).length + 22 := by
        dsimp only [mAll]; rw [tm2Spec_pair_timeOf]
      have ht4 : (TM2Spec.pair mCnt mFind).timeOf x =
          2 * (tmGoldbachCountCore ora).timeOf x + 2 * mFind.timeOf x +
          6 * (natEnc x.N).length + 4 * (natEnc (goldbachCount x.N)).length +
          4 * (natEnc (gbFinal (gbInitState x))).length + 22 := by
        rw [tm2Spec_pair_timeOf]
      have ht5 : mFind.timeOf x =
          2 * tmGbInitRaw.timeOf x.N + 2 * (tmGoldbachSearchLoop ora).timeOf (gbInitState x) +
          4 * (natEnc x.N).length + 4 * (gbStateEnc (gbInitState x)).length +
          4 * (natEnc (gbFinal (gbInitState x))).length + 18 := by
        dsimp only [mFind]; rw [tm2Spec_comp_timeOf]; rfl
      have hId_t : (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)).timeOf x ≤ 4 * M + 8 := by
        rw [tm2Spec_id_timeOf, hNL]; omega
      have hring : (32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000) * M ^ Dt =
          32 * ((Ci * 2 ^ Dt) * M ^ Dt) + 4 * ((Cp * 20 ^ Dt) * M ^ Dt) + 4000 * M ^ Dt := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hLoopR : ((tmGoldbachSearchLoop ora).timeOf (gbInitState x) : ℝ) ≤
        ((12 * (gbStepAt ora + 1) + 400 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by
      have hlt := tmGoldbachSearchLoop_timeOf ora (gbInitState x)
      have hLoopNat : (tmGoldbachSearchLoop ora).timeOf (gbInitState x) ≤
          (M + 1) * (6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M) +
          (M + 1) * (80 * M + 80) + 40 * M + 40 := by
        have hdef : gbLoopStepT ora (gbInitState x) =
            6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M + 80 * M + 80 := rfl
        have hlt' : (tmGoldbachSearchLoop ora).timeOf (gbInitState x) =
            (M + 1) * gbLoopStepT ora (gbInitState x) + 4 * (gbStateEnc (gbInitState x)).length +
            4 * (natEnc (gbFinal (gbInitState x))).length + 14 := hlt
        rw [hdef] at hlt'
        have hr : (M + 1) * (6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M + 80 * M + 80) =
            (M + 1) * (6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M) + (M + 1) * (80 * M + 80) := by ring
        omega
      have hEB : (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ) ≤
          ((gbStepAt ora + 2 : ℕ) : ℝ) * (M : ℝ) ^ gbStepDt ora * E := by
        unfold expBudget
        have hE0 : (0 : ℝ) ≤ E := le_trans zero_le_one hE1
        have hMpow1 : (1 : ℝ) ≤ (M : ℝ) ^ gbStepDt ora := one_le_pow₀ hM1r
        have hceil : (⌈(gbStepAt ora : ℝ) * (M : ℝ) ^ gbStepDt ora * E⌉₊ : ℝ) ≤
            (gbStepAt ora : ℝ) * (M : ℝ) ^ gbStepDt ora * E + 1 := by
          have hlt' := Nat.ceil_lt_add_one
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg (gbStepAt ora)) (pow_nonneg (Nat.cast_nonneg M) (gbStepDt ora))) hE0)
          linarith only [hlt']
        have h1E : (1 : ℝ) ≤ (M : ℝ) ^ gbStepDt ora * E :=
          le_trans hMpow1 (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg M) _) hE1)
        push_cast; linarith only [hceil, h1E]
      have hM1M : ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ gbStepDt ora ≤ 2 * (M : ℝ) ^ Dt := by
        have h1 : (M + 1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
        have h2 : (M : ℝ) * (M : ℝ) ^ gbStepDt ora = (M : ℝ) ^ (gbStepDt ora + 1) := by rw [pow_succ']
        have h3 : (M : ℝ) ^ (gbStepDt ora + 1) ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ hM1r (by dsimp only [Dt]; omega)
        push_cast
        calc ((M : ℝ) + 1) * (M : ℝ) ^ gbStepDt ora
            ≤ (2 * (M : ℝ)) * (M : ℝ) ^ gbStepDt ora := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg M) _)
          _ = 2 * ((M : ℝ) * (M : ℝ) ^ gbStepDt ora) := by ring
          _ ≤ 2 * (M : ℝ) ^ Dt := by rw [h2]; linarith only [h3]
      have hQuad : ((M + 1) * (80 * M + 80) + 40 * M + 40 : ℕ) ≤ 300 * M ^ Dt := by
        have hM2 : M * M ≤ M ^ Dt := by
          have : M ^ 2 ≤ M ^ Dt := Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)
          simpa only [sq] using this
        have h1 : (M + 1) * (80 * M + 80) + 40 * M + 40 = 80 * (M * M) + 200 * M + 120 := by ring
        nlinarith only [h1, hM2, hM3]
      have hQuadR : (((M + 1) * (80 * M + 80) + 40 * M + 40 : ℕ) : ℝ) ≤ 300 * ((M : ℝ) ^ Dt * E) := by
        have h1 : (((M + 1) * (80 * M + 80) + 40 * M + 40 : ℕ) : ℝ) ≤ 300 * (M : ℝ) ^ Dt := by exact_mod_cast hQuad
        exact le_trans h1 (by rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg M) _)) hE1)
      have hProd : ((M + 1 : ℕ) : ℝ) * (6 * (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ)) ≤
          12 * ((gbStepAt ora + 2 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by
        have h1 := mul_le_mul_of_nonneg_left hEB (by positivity : (0 : ℝ) ≤ 6 * ((M + 1 : ℕ) : ℝ))
        have h2 := mul_le_mul_of_nonneg_right hM1M (mul_nonneg (Nat.cast_nonneg (gbStepAt ora + 2)) (le_trans zero_le_one hE1))
        calc ((M + 1 : ℕ) : ℝ) * (6 * (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ))
            = (6 * ((M + 1 : ℕ) : ℝ)) * (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ) := by ring
          _ ≤ (6 * ((M + 1 : ℕ) : ℝ)) * (((gbStepAt ora + 2 : ℕ) : ℝ) * (M : ℝ) ^ gbStepDt ora * E) := h1
          _ = 6 * (((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ gbStepDt ora * (((gbStepAt ora + 2 : ℕ) : ℝ) * E)) := by ring
          _ ≤ 6 * ((2 * (M : ℝ) ^ Dt) * (((gbStepAt ora + 2 : ℕ) : ℝ) * E)) := by linarith only [h2]
          _ = 12 * ((gbStepAt ora + 2 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by ring
      have hLoopNatR : ((tmGoldbachSearchLoop ora).timeOf (gbInitState x) : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) * (6 * (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ)) +
          (((M + 1) * (80 * M + 80) + 40 * M + 40 : ℕ) : ℝ) := by
        have hcast := Nat.cast_le (α := ℝ).mpr hLoopNat
        push_cast at hcast ⊢; linarith only [hcast]
      have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg M) _) (le_trans zero_le_one hE1)
      have hSplit : ((12 * (gbStepAt ora + 1) + 400 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) =
          12 * ((gbStepAt ora + 2 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) + 388 * ((M : ℝ) ^ Dt * E) := by
        push_cast; ring
      linarith only [hLoopNatR, hProd, hQuadR, hSplit, hPos]
    have hCntR : ((tmGoldbachCountCore ora).timeOf x : ℝ) ≤ (Ac : ℝ) * ((M : ℝ) ^ Dt * E) := by
      have hp : (M : ℝ) ^ dc ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ hM1r (by dsimp only [Dt]; omega)
      have h1 := le_trans (hCntB x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
      linarith only [h1]
    have hNatR : ((tmGbSearchFromN ora).timeOf x : ℝ) ≤
        16 * ((tmGoldbachCountCore ora).timeOf x : ℝ) +
        32 * ((tmGoldbachSearchLoop ora).timeOf (gbInitState x) : ℝ) +
        ((32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000 : ℕ) : ℝ) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast ⊢; linarith only [hcast]
    have hPolR : ((32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000 : ℕ) : ℝ) * (M : ℝ) ^ Dt ≤
        ((32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by
      have h := le_mul_of_one_le_right
        (mul_nonneg (Nat.cast_nonneg (32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000))
          (pow_nonneg (Nat.cast_nonneg M) Dt)) hE1
      linarith only [h]
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg M) _) (le_trans zero_le_one hE1)
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (16 * (Ac : ℝ) + 32 * ((12 * (gbStepAt ora + 1) + 400 : ℕ) : ℝ) +
         ((32 * (Ci * 2 ^ Dt) + 4 * (Cp * 20 ^ Dt) + 4000 : ℕ) : ℝ)) * ((M : ℝ) ^ Dt * E) +
        (16 * (gbStepAt ora + 1 : ℝ) + 3200) * ((M : ℝ) ^ Dt * E) := by
      dsimp only [Kt]; push_cast; ring
    have hPosG : (0 : ℝ) ≤ (16 * (gbStepAt ora + 1 : ℝ) + 3200) * ((M : ℝ) ^ Dt * E) :=
      mul_nonneg (by positivity) hPos
    linarith only [hNatR, hCntR, hLoopR, hPolR, hKtR, hPosG]
  · have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hInitS : tmGbInitRaw.spaceOf x.N ≤ (Ci * 2 ^ Ds) * M ^ Ds := by
      have h1 := (hCi x.N).2; rw [hNL] at h1
      have hp : (M + 1) ^ di ≤ 2 ^ Ds * M ^ Ds := by
        calc (M + 1) ^ di ≤ (2 * M) ^ di := Nat.pow_le_pow_left (by omega) di
          _ ≤ (2 * M) ^ Ds := Nat.pow_le_pow_right (by omega) (by dsimp only [Ds]; omega)
          _ = 2 ^ Ds * M ^ Ds := Nat.mul_pow 2 M Ds
      rw [mul_assoc]; exact le_trans h1 (Nat.mul_le_mul_left Ci hp)
    have hPackS : tmGbPackRaw.spaceOf (x.N, (goldbachCount x.N, gbFinal (gbInitState x))) ≤ (Cp * 20 ^ Ds) * M ^ Ds := by
      have h1 := (hCp (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).2
      have hlen : (pairBitEnc natEnc nat2Enc (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1 ≤ 20 * M := by
        change (pairBitEnc (fun x : EvenGe4 => natEnc x.N) nat2Enc (x, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1 ≤ _
        omega
      have hp : ((pairBitEnc natEnc (pairBitEnc natEnc natEnc) (x.N, (goldbachCount x.N, gbFinal (gbInitState x)))).length + 1) ^ dp ≤ 20 ^ Ds * M ^ Ds := by
        calc _ ≤ (20 * M) ^ dp := Nat.pow_le_pow_left hlen dp
          _ ≤ (20 * M) ^ Ds := Nat.pow_le_pow_right (by omega) (by dsimp only [Ds]; omega)
          _ = 20 ^ Ds * M ^ Ds := Nat.mul_pow 20 M Ds
      rw [mul_assoc]; exact le_trans h1 (Nat.mul_le_mul_left Cp hp)
    have hCntS : (tmGoldbachCountCore ora).spaceOf x ≤ Asc * M ^ Ds :=
      le_trans (hCntB x).2 (Nat.mul_le_mul_left Asc (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hLoopS : (tmGoldbachSearchLoop ora).spaceOf (gbInitState x) ≤ gbStepAs ora * M ^ Ds + 100 * M := by
      rw [tmGoldbachSearchLoop_spaceOf]
      have h1 : gbStepAs ora * M ^ gbStepDs ora ≤ gbStepAs ora * M ^ Ds :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega))
      have hdef : gbLoopStepS ora (gbInitState x) = gbStepAs ora * M ^ gbStepDs ora + 40 * M + 40 := rfl
      rw [hdef]; omega
    have hFindS : mFind.spaceOf x ≤ (Ci * 2 ^ Ds) * M ^ Ds + gbStepAs ora * M ^ Ds + 120 * M + 20 := by
      have hs5 := tm2Spec_comp_spaceOf_le mInit (tmGoldbachSearchLoop ora) x
      have hInitS' : mInit.spaceOf x = tmGbInitRaw.spaceOf x.N := rfl
      change mFind.spaceOf x ≤ _ at hs5
      omega
    have hPairS : (TM2Spec.pair mCnt mFind).spaceOf x ≤
        (Ci * 2 ^ Ds) * M ^ Ds + Asc * M ^ Ds + gbStepAs ora * M ^ Ds + 130 * M + 30 := by
      have hs4 := tm2Spec_pair_spaceOf_le mCnt mFind x
      have hCntS' : mCnt.spaceOf x = (tmGoldbachCountCore ora).spaceOf x := rfl
      omega
    have hAllS : mAll.spaceOf x ≤
        (Ci * 2 ^ Ds) * M ^ Ds + Asc * M ^ Ds + gbStepAs ora * M ^ Ds + 150 * M + 50 := by
      have hs3 := tm2Spec_pair_spaceOf_le (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)) (TM2Spec.pair mCnt mFind) x
      have hId_s : (TM2Spec.id (fun x : EvenGe4 => natEnc x.N)).spaceOf x = 3 * M + 1 := by
        rw [tm2Spec_id_spaceOf, hNL]
      dsimp only [nat2Enc] at hCF_L
      change mAll.spaceOf x ≤ _ at hs3
      omega
    have hMidS : (TM2Spec.comp mAll mPack).spaceOf x ≤
        (Ci * 2 ^ Ds) * M ^ Ds + (Cp * 20 ^ Ds) * M ^ Ds + Asc * M ^ Ds + gbStepAs ora * M ^ Ds + 180 * M + 80 := by
      have hs2 := tm2Spec_comp_spaceOf_le mAll mPack x
      have hPackS' : mPack.spaceOf (x, (goldbachCount x.N, gbFinal (gbInitState x))) =
          tmGbPackRaw.spaceOf (x.N, (goldbachCount x.N, gbFinal (gbInitState x))) := rfl
      dsimp only at hs2
      dsimp only [nat2Enc] at hAll_L
      omega
    have hs1 := tm2Spec_comp_spaceOf_le (TM2Spec.comp mAll mPack) tmBoolNatPairToOpt x
    dsimp only at hs1
    have hOptEq : (optionNatPairEnc (if decide (0 < goldbachCount x.N) then some (gbFinal (gbInitState x), x.N - gbFinal (gbInitState x)) else none)).length =
        (optionNatPairEnc (leastGoldbachPair x.N)).length := by rw [gbFinal_init_eq_leastGoldbachPair x]
    have hKs : Ks * M ^ Ds = (Ci * 2 ^ Ds) * M ^ Ds + (Cp * 20 ^ Ds) * M ^ Ds +
        Asc * M ^ Ds + gbStepAs ora * M ^ Ds + 5000 * M ^ Ds := by dsimp only [Ks]; ring
    rw [hOptEq] at hs1
    change (TM2Spec.comp (TM2Spec.comp mAll mPack) tmBoolNatPairToOpt).spaceOf x ≤ _
    omega

attribute [irreducible] tmGbSearchFromN

/-- **Corollary 6, Conjunct 3 (`M₃`)**: strict-IO `FinTM2` computing `leastGoldbachPair x.N`
on `encodeEvenGe4` in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary6_search_of_goldbachEval (ora : GoldbachEvalOracleTM2) :
    ∃ M₃ : TM2ComputableInTimeSpace encodeEvenGe4 optionNatPairEnc
        (fun x => leastGoldbachPair x.N),
      TM2IODiscipline M₃.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : EvenGe4,
          (M₃.time (encodeEvenGe4 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₃.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  let Mdec : TM2Spec encodeEvenGe4 (fun x : EvenGe4 => natEnc x.N) _root_.id :=
    tmDecodeEvenGe4.pullback _root_.id (fun _ => rfl) (fun _ => rfl)
  let Mspec := TM2Spec.comp Mdec (tmGbSearchFromN ora)
  obtain ⟨Cd, dd, hCd⟩ := tmDecodeEvenGe4_poly
  obtain ⟨At, dt, As, ds, hCore⟩ := tmGbSearchFromN_bounds ora
  set Dt := max (max dd dt) 1
  set Ds := max (max dd ds) 1
  set Kt := 2 * Cd + 2 * At + 100
  set Ks := Cd + As + 100
  refine strictIO_of_tm2Spec_subexp Mspec (fun x => x.M)
    (fun x => by have := evenGe4_M_ge_3 x; omega)
    _root_.id encodeEvenGe4_length 1
    (fun x => by rw [encodeEvenGe4_length]; omega)
    ora.hc_t Kt Dt Ks Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDt1 : 1 ≤ Dt := le_max_right _ _
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hInL : (encodeEvenGe4 x).length = M := encodeEvenGe4_length x
    have hMidL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
    have hOutL : (optionNatPairEnc (leastGoldbachPair x.N)).length ≤ 3 * M + 8 :=
      optionNatPairEnc_leastGoldbach_length_le x
    have hdt : Mdec.timeOf x ≤ Cd * M ^ Dt :=
      le_trans (hCd x).1 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)))
    have hNat : Mspec.timeOf x ≤ 2 * (tmGbSearchFromN ora).timeOf x + 2 * Cd * M ^ Dt + 60 * M ^ Dt := by
      dsimp only [Mspec]; rw [tm2Spec_comp_timeOf]; dsimp only [id_eq]
      have : 2 * Cd * M ^ Dt = 2 * (Cd * M ^ Dt) := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hCR : ((tmGbSearchFromN ora).timeOf x : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by
      have hp : (M : ℝ) ^ dt ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ (by exact_mod_cast hM1) (by dsimp only [Dt]; omega)
      exact le_trans (hCore x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
    have hNatR : (Mspec.timeOf x : ℝ) ≤
        2 * ((tmGbSearchFromN ora).timeOf x : ℝ) + (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast; linarith only [hcast]
    have hPolR : (2 * (Cd : ℝ) + 60) * (M : ℝ) ^ Dt ≤ (2 * (Cd : ℝ) + 60) * ((M : ℝ) ^ Dt * E) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hE1
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (2 * (At : ℝ) + 2 * (Cd : ℝ) + 100) * ((M : ℝ) ^ Dt * E) := by dsimp only [Kt]; push_cast; ring
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hE1)
    linarith only [hNatR, hCR, hPolR, hKtR, hPos]
  · set M := x.M
    have hM3 : 3 ≤ M := evenGe4_M_ge_3 x
    have hM1 : 1 ≤ M := by omega
    have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hInL : (encodeEvenGe4 x).length = M := encodeEvenGe4_length x
    have hMidL : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
    have hOutL : (optionNatPairEnc (leastGoldbachPair x.N)).length ≤ 3 * M + 8 :=
      optionNatPairEnc_leastGoldbach_length_le x
    have hds : Mdec.spaceOf x ≤ Cd * M ^ Ds :=
      le_trans (hCd x).2 (Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hcs : (tmGbSearchFromN ora).spaceOf x ≤ As * M ^ Ds :=
      le_trans (hCore x).2 (Nat.mul_le_mul_left As (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hS := tm2Spec_comp_spaceOf_le Mdec (tmGbSearchFromN ora) x
    dsimp only [id_eq] at hS
    have hKeq : Ks * M ^ Ds = Cd * M ^ Ds + As * M ^ Ds + 100 * M ^ Ds := by dsimp only [Ks]; ring
    change (TM2Spec.comp Mdec (tmGbSearchFromN ora)).spaceOf x ≤ _
    omega

/-- Combined reduction from `GoldbachEvalOracleTM2` to all three conjuncts of Corollary 6. -/
theorem corollary6_body_of_goldbachEval (ora : GoldbachEvalOracleTM2) :
    (∃ M₁ : TM2ComputableInTimeSpace encodeGoldbachPrefixInput natBitEnc
        (fun x => goldbachPrefix x.N x.N₀),
      TM2IODiscipline M₁.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : GoldbachPrefixInput,
          (M₁.time (encodeGoldbachPrefixInput x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₁.space (encodeGoldbachPrefixInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
    (∃ M₂ : TM2ComputableInTimeSpace encodeEvenGe4 natBitEnc (fun x => goldbachCount x.N),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : EvenGe4,
          (M₂.time (encodeEvenGe4 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
    (∃ M₃ : TM2ComputableInTimeSpace encodeEvenGe4 optionNatPairEnc
        (fun x => leastGoldbachPair x.N),
      TM2IODiscipline M₃.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : EvenGe4,
          (M₃.time (encodeEvenGe4 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₃.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :=
  ⟨corollary6_prefix_of_goldbachEval ora,
   corollary6_count_of_goldbachEval ora,
   corollary6_search_of_goldbachEval ora⟩

/-- **Corollary 6 (`cor:goldbach`) reduction**: any `r = 2` Goldbach correlation-sum oracle
`GoldbachEvalOracleTM2` (from Oracle 2, Linnik, and Trefethen–Weideman) directly implies
`Model.Corollary6_Goldbach`. -/
theorem corollary6_of_goldbachEval
    (hOra : BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface → GoldbachEvalOracleTM2) :
    Model.Corollary6_Goldbach :=
  fun hBTN hLin hTW => corollary6_body_of_goldbachEval (hOra hBTN hLin hTW)

end PrimeDirichletTM2.TM2.AffineCounting
