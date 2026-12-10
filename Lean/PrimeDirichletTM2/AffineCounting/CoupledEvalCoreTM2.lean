import PrimeDirichletTM2.Model.MainStatements
import PrimeDirichletTM2.QuadratureMath.F30AndMobius
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.AffineCounting.SubexpBoundsTM2
import PrimeDirichletTM2.AffineCounting.EncodingAdaptersTM2

/-!
# Outer `FinTM2` Coordinatewise Möbius Inversion for Theorem 3 (`MobiusInversionTM2`)

Defines the clean Lemma 11 interface `CoupledEvalOracleTM2 (r : ℕ) (hr : 1 ≤ r)` packaging a
deterministic `FinTM2` machine computing `PiAffine_rat x j` (`Model.ratEnc`) for every
`(x : AffineSpec r, j : Fin r → ℕ)` with `∀ i, 1 ≤ j i ∧ j i ≤ x.M` in bit time
`≤ A_t * (x.M)^d_t * 2^(c_t * x.M / √(log x.M))` and working space `≤ A_s * (x.M)^d_s`, and
implements the full `M^r` coordinatewise Möbius inversion loop over common denominator
`L_M^(2 * r)` in a signed integer accumulator (`SignedIntArith`).

Main exported theorems:
- `theorem3_body_of_coupledEval`: given `ora : CoupledEvalOracleTM2 r hr`, constructs BOTH
  `FinTM2` machines with `TM2IODiscipline` for `piAffine` and `PiAffine_rat x (fun _ => 1)` in
  sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`.
- `theorem3_of_coupledEval`: direct implication to `Model.Theorem3_AffineCounting r hr`.
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Zero-Overhead `TM2Spec` Pullback, Rational Clearing, and Base-`M` Tuple Coding -/

/-- Zero-overhead reencoding / subtype pullback for `TM2Spec`. -/
def _root_.PrimeDirichletTM2.TM2.TM2Spec.pullback {α α' β β' αΓ βΓ : Type}
    {ea : α → List αΓ} {ea' : α' → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {g : α' → β'}
    (M : TM2Spec ea' eb' g) (φ : α → α')
    (hin : ∀ a, ea a = ea' (φ a)) (hout : ∀ a, eb (f a) = eb' (g (φ a))) :
    TM2Spec ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf a := M.timeOf (φ a)
  spaceOf a := M.spaceOf (φ a)
  runs a := by rw [hin a, hout a]; exact M.runs (φ a)

lemma comp_lin_time_le {a b t1 t2 inL midL outL U : ℕ}
    (ht1 : t1 ≤ a * U) (ht2 : t2 ≤ b * U)
    (h1 : inL ≤ 4 * U) (h2 : midL ≤ 4 * U) (h3 : outL ≤ 4 * U) (hU : 1 ≤ U) :
    2 * t1 + 2 * t2 + 4 * inL + 4 * midL + 4 * outL + 18 ≤ (2 * a + 2 * b + 66) * U := by
  have hr : (2 * a + 2 * b + 66) * U = 2 * (a * U) + 2 * (b * U) + 66 * U := by ring
  omega

lemma comp_lin_space_le {a b s1 s2 inL midL outL U : ℕ}
    (hs1 : s1 ≤ a * U) (hs2 : s2 ≤ b * U)
    (h1 : inL ≤ 4 * U) (h2 : midL ≤ 4 * U) (h3 : outL ≤ 4 * U) (hU : 1 ≤ U) :
    s1 + s2 + 2 * inL + midL + 2 * outL + 1 ≤ (a + b + 21) * U := by
  have hr : (a + b + 21) * U = a * U + b * U + 21 * U := by ring
  omega

lemma pair_lin_time_le {a b t1 t2 inL out1L out2L U : ℕ}
    (ht1 : t1 ≤ a * U) (ht2 : t2 ≤ b * U)
    (h1 : inL ≤ 4 * U) (h2 : out1L ≤ 4 * U) (h3 : out2L ≤ 4 * U) (hU : 1 ≤ U) :
    2 * t1 + 2 * t2 + 6 * inL + 4 * out1L + 4 * out2L + 22 ≤ (2 * a + 2 * b + 78) * U := by
  have hr : (2 * a + 2 * b + 78) * U = 2 * (a * U) + 2 * (b * U) + 78 * U := by ring
  omega

lemma pair_lin_space_le {a b s1 s2 inL out1L out2L U : ℕ}
    (hs1 : s1 ≤ a * U) (hs2 : s2 ≤ b * U)
    (h1 : inL ≤ 4 * U) (h2 : out1L ≤ 4 * U) (h3 : out2L ≤ 4 * U) (hU : 1 ≤ U) :
    s1 + s2 + 3 * inL + 3 * out1L + 2 * out2L + 3 ≤ (a + b + 35) * U := by
  have hr : (a + b + 35) * U = a * U + b * U + 35 * U := by ring
  omega

lemma natEnc_length_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) : (natEnc n).length ≤ k + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_zero]
  · have h1 := natEnc_length_le_log2_add_one n
    have h2 : Nat.log 2 n ≤ k := by
      calc Nat.log 2 n ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right h
        _ = k := Nat.log_pow (by decide) k
    omega

/-- Exact integer clearing for a reduced rational `q` with `(d : ℚ) * q = z` (`0 < d`). -/
lemma rat_clear_den_spec {q : ℚ} {d : ℕ} {z : ℤ} (hd : 0 < d) (hq : (d : ℚ) * q = z) :
    q.den ∣ d ∧
    Int.fdiv (q.num * (d : ℤ)) (q.den : ℤ) = z ∧
    q.den ≤ d := by
  have hqden_pos : 0 < q.den := q.den_pos
  have hmul_q : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqden_pos)
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at hq
    have := congrArg (· * (q.den : ℚ)) hq
    simpa [mul_div_assoc', div_mul_cancel₀ _ hqd_ne, mul_comm] using this
  have hmul_z : q.num * (d : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_z : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨z, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs * d := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using h1
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd : q.den ∣ d := hcop.dvd_of_dvd_mul_left hdvd_nat
  have hfdiv : Int.fdiv (q.num * (d : ℤ)) (q.den : ℤ) = z := by
    rw [hmul_z, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg q.den)]
    exact Int.mul_ediv_cancel z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hqden_pos))
  exact ⟨hdvd, hfdiv, Nat.le_of_dvd hd hdvd⟩

lemma rat_num_le_of_nonneg_le {q : ℚ} {N d : ℕ}
    (h0 : 0 ≤ q) (hN : q ≤ (N : ℚ)) (hden : q.den ≤ d) :
    0 ≤ q.num ∧ q.num.natAbs ≤ N * d := by
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hqd_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h1 : (q.num : ℚ) ≤ (N : ℚ) * (q.den : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq, div_le_iff₀ hqd_pos] at hN; exact hN
  have h2 : q.num ≤ (N : ℤ) * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : q.num.natAbs ≤ N * q.den := by omega
  exact ⟨hnum0, le_trans h3 (Nat.mul_le_mul_left N hden)⟩

lemma ratEnc_length (q : ℚ) :
    (ratEnc q).length = (intBitEnc q.num).length + 1 + (natEnc q.den).length := by
  simp only [ratEnc, List.length_append, List.length_map, List.length_singleton, natEnc]

lemma affineSpec_N_le_two_pow {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) : x.N ≤ 2 ^ x.M := by
  let i0 : Fin r := ⟨0, by omega⟩
  have hbi := x.hbound i0
  have ha1 : 1 ≤ x.a i0 := x.ha_pos i0
  have hle : (x.N : ℤ) ≤ (2 ^ x.M : ℤ) := by
    have : x.N ≤ x.a i0 * x.N := Nat.le_mul_of_pos_left _ ha1
    have h1 : (x.N : ℤ) ≤ (x.a i0 * x.N : ℤ) := by exact_mod_cast this
    linarith [abs_nonneg (x.b i0)]
  exact_mod_cast hle

/-- Base-`M` decoding of `idx : ℕ` into an `r`-tuple in `{1, ..., M}^r`. -/
def decodeTuple (r M idx : ℕ) (i : Fin r) : ℕ :=
  (idx / M ^ i.val) % M + 1

lemma decodeTuple_bounds {r M idx : ℕ} (hM : 1 ≤ M) (i : Fin r) :
    1 ≤ decodeTuple r M idx i ∧ decodeTuple r M idx i ≤ M := by
  unfold decodeTuple
  have hlt : (idx / M ^ i.val) % M < M := Nat.mod_lt _ (by omega)
  omega

/-- Base-`M` decoding of `idx` into `Fin r → Fin M` (0-indexed digits). -/
def decodeTupleFin (r M : ℕ) (hM : 1 ≤ M) (idx : ℕ) (i : Fin r) : Fin M :=
  ⟨(idx / M ^ i.val) % M, Nat.mod_lt _ (by omega)⟩

/-- Base-`M` encoding of `j : Fin r → Fin M` back into `Finset.range (M ^ r)`. -/
def encodeTupleFin {r M : ℕ} (j : Fin r → Fin M) : ℕ :=
  ∑ i : Fin r, (j i).val * M ^ i.val

lemma encodeTupleFin_lt {r M : ℕ} (_hM : 1 ≤ M) (j : Fin r → Fin M) :
    encodeTupleFin j < M ^ r := by
  induction r with
  | zero => simp [encodeTupleFin]
  | succ r ih =>
    unfold encodeTupleFin
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin r, (j i.succ).val * M ^ i.succ.val =
        M * ∑ i : Fin r, (j i.succ).val * M ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']; ring
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [htail, pow_succ']
    have h0 : (j 0).val < M := (j 0).isLt
    have hih : ∑ i : Fin r, (j i.succ).val * M ^ i.val < M ^ r := ih (fun i => j i.succ)
    have hmul : M * (∑ i : Fin r, (j i.succ).val * M ^ i.val + 1) ≤ M * M ^ r :=
      Nat.mul_le_mul_left M hih
    have hr : M * (∑ i : Fin r, (j i.succ).val * M ^ i.val + 1) =
        M * ∑ i : Fin r, (j i.succ).val * M ^ i.val + M := by ring
    omega

lemma decodeTupleFin_encodeTupleFin {r M : ℕ} (hM : 1 ≤ M) (j : Fin r → Fin M) :
    decodeTupleFin r M hM (encodeTupleFin j) = j := by
  induction r with
  | zero => ext i; exact Fin.elim0 i
  | succ r ih =>
    have hdecomp : encodeTupleFin j = (j 0).val + M * encodeTupleFin (fun i : Fin r => j i.succ) := by
      unfold encodeTupleFin
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']; ring
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [decodeTupleFin, Fin.val_zero, pow_zero, Nat.div_one, hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (j 0).isLt]
    · intro k
      simp only [decodeTupleFin, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdecomp]
      have hdiv : ((j 0).val + M * encodeTupleFin (fun i : Fin r => j i.succ)) / M =
          encodeTupleFin (fun i : Fin r => j i.succ) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (j 0).isLt, zero_add]
      rw [hdiv]
      exact congrArg Fin.val (congrFun (ih (fun i => j i.succ)) k)

lemma encodeTupleFin_decodeTupleFin {r M : ℕ} (hM : 1 ≤ M) {idx : ℕ} (hidx : idx < M ^ r) :
    encodeTupleFin (decodeTupleFin r M hM idx) = idx := by
  induction r generalizing idx with
  | zero => simp [encodeTupleFin] at hidx ⊢; omega
  | succ r ih =>
    have hdecomp : encodeTupleFin (decodeTupleFin (r + 1) M hM idx) =
        idx % M + M * encodeTupleFin (decodeTupleFin r M hM (idx / M)) := by
      unfold encodeTupleFin
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one]
      congr 1
      · simp [decodeTupleFin]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [decodeTupleFin, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hdecomp]
    have hq_lt : idx / M < M ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [pow_succ] at hidx
    rw [ih hq_lt, add_comm, Nat.div_add_mod]

/-- Recursive base-`M` digit list `[idx % M + 1, (idx / M) % M + 1, ...]`. -/
def decodeTupleList : (r : ℕ) → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | r + 1, M, idx => (idx % M + 1) :: decodeTupleList r M (idx / M)

lemma decodeTupleList_eq_ofFn (r M idx : ℕ) :
    decodeTupleList r M idx = List.ofFn (decodeTuple r M idx) := by
  induction r generalizing idx with
  | zero => simp [decodeTupleList]
  | succ r ih =>
    rw [decodeTupleList, List.ofFn_succ, ih]
    congr 1
    · simp [decodeTuple]
    · congr 1; funext i
      simp [decodeTuple, pow_succ', Nat.div_div_eq_div_mul]

/-- Exact integer Möbius product `∏ i : Fin r, μ(j_i) * (L / j_i)` for `j = decodeTuple r M idx`. -/
def mobiusProdWeight : (r : ℕ) → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 1
  | r + 1, L, M, idx =>
      let j0 := idx % M + 1
      (ArithmeticFunction.moebius j0 : ℤ) * ((L / j0 : ℕ) : ℤ) *
        mobiusProdWeight r L M (idx / M)

lemma mobiusProdWeight_eq_prod (r L M idx : ℕ) :
    mobiusProdWeight r L M idx =
      ∏ i : Fin r, (ArithmeticFunction.moebius (decodeTuple r M idx i) : ℤ) *
        ((L / decodeTuple r M idx i : ℕ) : ℤ) := by
  induction r generalizing idx with
  | zero => simp [mobiusProdWeight]
  | succ r ih =>
    rw [mobiusProdWeight, Fin.prod_univ_succ, ih]
    congr 1
    · simp [decodeTuple]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [decodeTuple, pow_succ', Nat.div_div_eq_div_mul]

lemma mobiusProdWeight_natAbs_le (r L M idx : ℕ) :
    (mobiusProdWeight r L M idx).natAbs ≤ L ^ r := by
  induction r generalizing idx with
  | zero => simp [mobiusProdWeight]
  | succ r ih =>
    rw [mobiusProdWeight, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, pow_succ']
    have hmu : (ArithmeticFunction.moebius (idx % M + 1) : ℤ).natAbs ≤ 1 := by
      by_cases hsf : Squarefree (idx % M + 1)
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    have hdiv : L / (idx % M + 1) ≤ L := Nat.div_le_self L _
    have h1 : (ArithmeticFunction.moebius (idx % M + 1) : ℤ).natAbs * (L / (idx % M + 1)) ≤ L := by
      calc _ ≤ 1 * L := Nat.mul_le_mul hmu hdiv
        _ = L := one_mul L
    exact Nat.mul_le_mul h1 (ih (idx / M))

lemma mobiusProdWeight_cast_rat {r M idx : ℕ} (hM : 1 ≤ M) :
    (mobiusProdWeight r (L_M M) M idx : ℚ) =
      ((L_M M : ℚ) ^ r) *
        ∏ i : Fin r, (ArithmeticFunction.moebius (decodeTuple r M idx i) : ℚ) /
          ((decodeTuple r M idx i : ℕ) : ℚ) := by
  rw [mobiusProdWeight_eq_prod, Int.cast_prod]
  rw [show ((L_M M : ℚ) ^ r) = ∏ _i : Fin r, (L_M M : ℚ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb := decodeTuple_bounds (r := r) (idx := idx) hM i
  have hdvd : decodeTuple r M idx i ∣ L_M M := dvd_L_M hb.1 hb.2
  have hne : ((decodeTuple r M idx i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((L_M M / decodeTuple r M idx i : ℕ) : ℚ) * ((decodeTuple r M idx i : ℕ) : ℚ) =
      (L_M M : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', eq_div_iff hne]
  calc (ArithmeticFunction.moebius (decodeTuple r M idx i) : ℚ) *
        ((L_M M / decodeTuple r M idx i : ℕ) : ℚ) * ((decodeTuple r M idx i : ℕ) : ℚ)
      = (ArithmeticFunction.moebius (decodeTuple r M idx i) : ℚ) *
          (((L_M M / decodeTuple r M idx i : ℕ) : ℚ) * ((decodeTuple r M idx i : ℕ) : ℚ)) := by ring
    _ = (L_M M : ℚ) * (ArithmeticFunction.moebius (decodeTuple r M idx i) : ℚ) := by rw [hmul]; ring

/-! ## Section 2: Lemma 11 Interface (`CoupledEvalOracleTM2`) and Theorem 3 Conjunct 2 -/

/-- Valid input `(x, j)` to the Lemma 11 coupled evaluation oracle: an affine specification `x`
together with an exponent tuple `j : Fin r → ℕ` with `1 ≤ j i ≤ x.M` for every `i`. -/
abbrev CoupledEvalInput (r : ℕ) :=
  { p : AffineSpec r × (Fin r → ℕ) // ∀ i : Fin r, 1 ≤ p.2 i ∧ p.2 i ≤ p.1.M }

/-- Binary encoding of `(x, j)` as `pairBitEnc` of `encodeAffineSpec x` and `BTNEngine.natListBitEnc (List.ofFn j)`. -/
def encodeCoupledEvalInput {r : ℕ} (p : CoupledEvalInput r) : List Bool :=
  pairBitEnc (encodeAffineSpec (r := r)) BTNEngine.natListBitEnc (p.val.1, List.ofFn p.val.2)

lemma natListBitEnc_length_le_of_forall {xs : List ℕ} {B : ℕ} (h : ∀ a ∈ xs, (natEnc a).length ≤ B) :
    (BTNEngine.natListBitEnc xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp [BTNEngine.natListBitEnc, listBitEnc]
  | cons a as ih =>
    change (listBitEnc natEnc (a :: as)).length ≤ _
    rw [listBitEnc_cons_len, List.length_cons]
    have ha := h a (by simp)
    have has : (listBitEnc natEnc as).length ≤ as.length * (2 * B + 2) := ih (fun b hb => h b (by simp [hb]))
    have hmul : (as.length + 1) * (2 * B + 2) = as.length * (2 * B + 2) + (2 * B + 2) := by ring
    omega

lemma encodeCoupledEvalInput_length_le {r : ℕ} (p : CoupledEvalInput r) :
    (encodeCoupledEvalInput p).length ≤ (6 * r + 4) * p.val.1.M + 8 * r + 4 := by
  have hM : 3 ≤ p.val.1.M := p.val.1.hM_ge
  have hList : (BTNEngine.natListBitEnc (List.ofFn p.val.2)).length ≤ r * (2 * p.val.1.M + 2) := by
    have h1 := natListBitEnc_length_le_of_forall (xs := List.ofFn p.val.2) (B := p.val.1.M) (fun a ha => by
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      exact le_trans (natEnc_length_le_self _) (p.property i).2)
    simpa [List.length_ofFn] using h1
  simp only [encodeCoupledEvalInput, pairBitEnc_length, encodeAffineSpec_length]
  have hr1 : 2 * ((2 * r + 1) * (p.val.1.M + 1) + r) + r * (2 * p.val.1.M + 2) + 2 =
      (6 * r + 2) * p.val.1.M + 8 * r + 4 := by ring
  have hr2 : (6 * r + 4) * p.val.1.M + 8 * r + 4 = (6 * r + 2) * p.val.1.M + 2 * p.val.1.M + 8 * r + 4 := by ring
  omega

/-- Clean Lemma 11 interface packaging a deterministic `FinTM2` machine computing
`PiAffine_rat x j` (`Model.ratEnc`) on every valid `(x, j)` with `TM2IODiscipline`,
bit time `≤ A_t * (x.M)^d_t * 2^(c_t * x.M / √(log x.M))`, and working space `≤ A_s * (x.M)^d_s`. -/
structure CoupledEvalOracleTM2 (r : ℕ) (hr : 1 ≤ r) where
  machine : TM2ComputableAux Bool (Option Bool)
  io : Model.TM2IODiscipline machine.tm
  c_t : ℝ
  hc_t : 0 < c_t
  A_t : ℕ
  d_t : ℕ
  A_s : ℕ
  d_s : ℕ
  timeFn : CoupledEvalInput r → ℕ
  spaceFn : CoupledEvalInput r → ℕ
  hTime : ∀ p : CoupledEvalInput r,
    (timeFn p : ℝ) ≤ (A_t : ℝ) * (p.val.1.M : ℝ) ^ d_t *
      (2 : ℝ) ^ (c_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ)))
  hSpace : ∀ p : CoupledEvalInput r, spaceFn p ≤ A_s * p.val.1.M ^ d_s
  runs : ∀ p : CoupledEvalInput r,
    Nonempty (TM2OutputsInTimeSpace machine.tm
      ((encodeCoupledEvalInput p).map machine.inputAlphabet.invFun)
      (some ((ratEnc (PiAffine_rat p.val.1 p.val.2)).map machine.outputAlphabet.invFun))
      (timeFn p) (spaceFn p))

/-- Space-preserving `TM2Spec` lift of `CoupledEvalOracleTM2`. -/
noncomputable def tmCoupledEval {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (encodeCoupledEvalInput (r := r)) ratEnc (fun p => PiAffine_rat p.val.1 p.val.2) :=
  TM2Spec.of_perInstanceOutputs ora.machine ora.io ora.timeFn ora.spaceFn ora.runs

lemma piAffine_rat_parts_bound {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) (j : Fin r → ℕ)
    (hj : ∀ i, 1 ≤ j i) :
    let q := PiAffine_rat x j
    q.den ≤ 2 ^ (2 * r * x.M) ∧
    q.num.natAbs ≤ 2 ^ ((2 * r + 1) * x.M) ∧
    (natEnc q.den).length ≤ 2 * r * x.M + 1 ∧
    (intBitEnc q.num).length ≤ (2 * r + 1) * x.M + 2 ∧
    (ratEnc q).length ≤ (4 * r + 1) * x.M + 4 := by
  intro q
  obtain ⟨z, hz⟩ := L_M_pow_mul_PiAffine_rat_isInt x j hj
  have hLpos : 0 < (L_M x.M) ^ r := pow_pos (L_M_pos x.M) r
  have hz' : (((L_M x.M) ^ r : ℕ) : ℚ) * q = z := by push_cast; exact hz
  have hcl := rat_clear_den_spec hLpos hz'
  have hLr_le : (L_M x.M) ^ r ≤ 2 ^ (2 * r * x.M) := by
    calc (L_M x.M) ^ r ≤ (2 ^ (2 * x.M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul x.M) r
      _ = 2 ^ (2 * r * x.M) := by rw [← pow_mul]; congr 1; ring
  have hden_le : q.den ≤ 2 ^ (2 * r * x.M) := le_trans hcl.2.2 hLr_le
  have hnum := rat_num_le_of_nonneg_le (PiAffine_rat_nonneg x j) (PiAffine_rat_le_N x j) hden_le
  have hnum_le : q.num.natAbs ≤ 2 ^ ((2 * r + 1) * x.M) := by
    calc q.num.natAbs ≤ x.N * 2 ^ (2 * r * x.M) := hnum.2
      _ ≤ 2 ^ x.M * 2 ^ (2 * r * x.M) := Nat.mul_le_mul_right _ (affineSpec_N_le_two_pow hr x)
      _ = 2 ^ ((2 * r + 1) * x.M) := by rw [← pow_add]; congr 1; ring
  have hdenL : (natEnc q.den).length ≤ 2 * r * x.M + 1 := natEnc_length_le_of_le_two_pow hden_le
  have hnumL : (intBitEnc q.num).length ≤ (2 * r + 1) * x.M + 2 := by
    rw [intBitEnc_length]; have := natEnc_length_le_of_le_two_pow hnum_le; omega
  have hratL : (ratEnc q).length ≤ (4 * r + 1) * x.M + 4 := by
    have hr1 : (4 * r + 1) * x.M = (2 * r + 1) * x.M + 2 * r * x.M := by ring
    rw [ratEnc_length]; omega
  exact ⟨hden_le, hnum_le, hdenL, hnumL, hratL⟩

lemma tmCoupledEval_time_space {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr)
    (p : CoupledEvalInput r) :
    ((tmCoupledEval ora).timeOf p : ℝ) ≤ (ora.A_t : ℝ) * (p.val.1.M : ℝ) ^ ora.d_t *
      (2 : ℝ) ^ (ora.c_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
    (tmCoupledEval ora).spaceOf p ≤
      (ora.A_s + 20 * r + 20) * p.val.1.M ^ max ora.d_s 1 := by
  refine ⟨ora.hTime p, ?_⟩
  change ora.spaceFn p + (encodeCoupledEvalInput p).length + (ratEnc (PiAffine_rat p.val.1 p.val.2)).length ≤ _
  set M := p.val.1.M
  have hM3 : 3 ≤ M := p.val.1.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hMd : M ^ ora.d_s ≤ M ^ max ora.d_s 1 := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hM_D : M ≤ M ^ max ora.d_s 1 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right ora.d_s 1)
  have h1D : 1 ≤ M ^ max ora.d_s 1 := one_le_pow₀ hM1
  have hSp : ora.spaceFn p ≤ ora.A_s * M ^ max ora.d_s 1 :=
    le_trans (ora.hSpace p) (Nat.mul_le_mul_left ora.A_s hMd)
  have hIn : (encodeCoupledEvalInput p).length ≤ (6 * r + 4) * M + 8 * r + 4 :=
    encodeCoupledEvalInput_length_le p
  have hOut : (ratEnc (PiAffine_rat p.val.1 p.val.2)).length ≤ (4 * r + 1) * M + 4 :=
    (piAffine_rat_parts_bound hr p.val.1 p.val.2 (fun i => (p.property i).1)).2.2.2.2
  have h1 : (6 * r + 4) * M + 8 * r + 4 + ((4 * r + 1) * M + 4) ≤ (20 * r + 20) * M := by
    have hr1 : (6 * r + 4) * M + 8 * r + 4 + ((4 * r + 1) * M + 4) = (10 * r + 5) * M + 8 * r + 8 := by ring
    have hr2 : (20 * r + 20) * M = (10 * r + 5) * M + 10 * r * M + 15 * M := by ring
    have hrm : 8 * r ≤ 10 * r * M := by
      calc 8 * r ≤ 10 * r := by omega
        _ ≤ 10 * r * M := Nat.le_mul_of_pos_right _ hM1
    omega
  have h2 : (20 * r + 20) * M ≤ (20 * r + 20) * M ^ max ora.d_s 1 := Nat.mul_le_mul_left _ hM_D
  have hring : (ora.A_s + 20 * r + 20) * M ^ max ora.d_s 1 =
      ora.A_s * M ^ max ora.d_s 1 + (20 * r + 20) * M ^ max ora.d_s 1 := by ring
  omega

attribute [irreducible] tmCoupledEval

lemma affineLenToM_eq (r : ℕ) (x : AffineSpec r) :
    ((encodeAffineSpec x).length - r) / (2 * r + 1) - 1 = x.M := by
  rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2 * r + 1)]
  omega

/-- Constant-`1` tuple builder `x : AffineSpec r ↦ (x, fun _ => 1) : CoupledEvalInput r`. -/
private noncomputable def tmPairConstOne (r : ℕ) :
    TM2Spec (encodeAffineSpec (r := r)) (encodeCoupledEvalInput (r := r))
      (fun x => ⟨(x, fun _ => 1), fun _ => ⟨le_rfl, by dsimp only; have := x.hM_ge; omega⟩⟩) :=
  let m : PTM2 (fun l : List Bool => l) (pairBitEnc _root_.id BTNEngine.natListBitEnc)
      (fun l => (l, List.replicate r 1)) :=
    (PTM2.id _root_.id).pair (PTM2.const _root_.id BTNEngine.natListBitEnc (List.replicate r 1))
  m.spec.pullback encodeAffineSpec (fun _ => rfl) (fun x => by
    simp only [encodeCoupledEvalInput, List.ofFn_const]; rfl)

private lemma tmPairConstOne_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ x : AffineSpec r,
      (tmPairConstOne r).timeOf x ≤ C * x.M ^ d ∧
      (tmPairConstOne r).spaceOf x ≤ C * x.M ^ d := by
  let m : PTM2 (fun l : List Bool => l) (pairBitEnc _root_.id BTNEngine.natListBitEnc)
      (fun l => (l, List.replicate r 1)) :=
    (PTM2.id _root_.id).pair (PTM2.const _root_.id BTNEngine.natListBitEnc (List.replicate r 1))
  rcases m.poly with ⟨C, d, hC⟩
  refine ⟨C * (4 * r + 6) ^ d, d, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := x.hM_ge
  have hL : (encodeAffineSpec x).length + 1 ≤ (4 * r + 6) * x.M := by
    rw [encodeAffineSpec_length]
    have h1 : (2 * r + 1) * (x.M + 1) + r + 1 = (2 * r + 1) * x.M + 3 * r + 2 := by ring
    have h2 : (4 * r + 6) * x.M = (2 * r + 1) * x.M + 2 * r * x.M + 5 * x.M := by ring
    have h3 : 3 * r ≤ 2 * r * x.M := by nlinarith
    omega
  have hp : ((encodeAffineSpec x).length + 1) ^ d ≤ (4 * r + 6) ^ d * x.M ^ d := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL d
  have hcx := hC (encodeAffineSpec x)
  exact ⟨le_trans hcx.1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp),
         le_trans hcx.2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp)⟩

attribute [irreducible] tmPairConstOne

/-- **Theorem 3, Conjunct 2**: from `CoupledEvalOracleTM2 r hr`, build the strict-IO `FinTM2`
machine computing `PiAffine_rat x (fun _ => 1)` in sharp bit time `2^(O_r(M / √(log M)))`
and working space `poly(M)`. -/
theorem theorem3_piRatOne_of_coupledEval {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ M₂ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) ratEnc
        (fun x : AffineSpec r => PiAffine_rat x (fun _ => 1)),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : AffineSpec r,
          (M₂.time (encodeAffineSpec x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  let Mcomp : TM2Spec (encodeAffineSpec (r := r)) ratEnc (fun x => PiAffine_rat x (fun _ => 1)) :=
    (TM2Spec.comp (tmPairConstOne r) (tmCoupledEval ora)).weaken (fun _ => rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨Cp, dp, hCp⟩ := tmPairConstOne_poly r
  set Ds := max (max dp (max ora.d_s 1)) 1
  set Dt := max ora.d_t Ds
  set As := Cp + ora.A_s + 60 * r + 80
  set At := 2 * ora.A_t + 2 * Cp + 100 * r + 200
  refine strictIO_of_tm2Spec_subexp Mcomp (fun x => x.M) (fun x => by have := x.hM_ge; omega)
    (fun n => (n - r) / (2 * r + 1) - 1) (affineLenToM_eq r) (4 * r + 4)
    (fun x => by rw [encodeAffineSpec_length]; have hM := x.hM_ge; nlinarith)
    ora.hc_t At Dt As Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := x.hM_ge
    have hM1 : 1 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hp := hCp x
    let p1 : CoupledEvalInput r := ⟨(x, fun _ => 1), fun _ => ⟨le_rfl, by omega⟩⟩
    have ho := tmCoupledEval_time_space ora p1
    have hInL : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
      have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
    have hMidL : (encodeCoupledEvalInput p1).length ≤ (10 * r + 8) * M := by
      have h := encodeCoupledEvalInput_length_le p1; dsimp only [p1] at h; nlinarith only [h, hM3]
    have hOutL : (ratEnc (PiAffine_rat x (fun _ => 1))).length ≤ (5 * r + 5) * M := by
      have h := (piAffine_rat_parts_bound hr x (fun _ => 1) (fun _ => le_rfl)).2.2.2.2; nlinarith only [h, hM3]
    have hTcomp : Mcomp.timeOf x = 2 * (tmPairConstOne r).timeOf x + 2 * (tmCoupledEval ora).timeOf p1 +
        4 * (encodeAffineSpec x).length + 4 * (encodeCoupledEvalInput p1).length +
        4 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 18 := tm2Spec_comp_timeOf _ _ x
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      one_le_two_rpow_subexp ora.hc_t hM2
    have hdp_le : M ^ dp ≤ M ^ Dt := Nat.pow_le_pow_right hM1 (by omega)
    have h1_le : 1 ≤ M ^ Dt := one_le_pow₀ hM1
    have hM_le : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ Dt)
    have hdt_le : (M : ℝ) ^ ora.d_t ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ hM1r (le_max_left _ _)
    have hp_real : ((tmPairConstOne r).timeOf x : ℝ) ≤ (Cp : ℝ) * (M : ℝ) ^ Dt := by
      exact_mod_cast le_trans hp.1 (Nat.mul_le_mul_left Cp hdp_le)
    have ho_real : ((tmCoupledEval ora).timeOf p1 : ℝ) ≤
        (ora.A_t : ℝ) * (M : ℝ) ^ Dt * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      le_trans ho.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le (by positivity)) (by positivity))
    have hlin : (4 * (encodeAffineSpec x).length + 4 * (encodeCoupledEvalInput p1).length +
        4 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 18 : ℝ) ≤
        ((100 * r + 200 : ℕ) : ℝ) * (M : ℝ) ^ Dt := by
      have hnat : 4 * (encodeAffineSpec x).length + 4 * (encodeCoupledEvalInput p1).length +
          4 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 18 ≤ (100 * r + 200) * M ^ Dt := by
        have hsum : 4 * (encodeAffineSpec x).length + 4 * (encodeCoupledEvalInput p1).length +
            4 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 18 ≤ (100 * r + 200) * M := by
          nlinarith only [hInL, hMidL, hOutL, hM3]
        exact le_trans hsum (Nat.mul_le_mul_left _ hM_le)
      exact_mod_cast hnat
    rw [hTcomp]; push_cast
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hAt : (At : ℝ) * (M : ℝ) ^ Dt * E =
        2 * ((ora.A_t : ℝ) * (M : ℝ) ^ Dt * E) + 2 * ((Cp : ℝ) * (M : ℝ) ^ Dt * E) +
        (((100 * r + 200 : ℕ) : ℝ) * (M : ℝ) ^ Dt * E) := by
      dsimp only [At]; push_cast; ring
    rw [hAt]
    have hCpE : (Cp : ℝ) * (M : ℝ) ^ Dt ≤ (Cp : ℝ) * (M : ℝ) ^ Dt * E :=
      le_mul_of_one_le_right (by positivity) hE1
    have hLinE : ((100 * r + 200 : ℕ) : ℝ) * (M : ℝ) ^ Dt ≤ ((100 * r + 200 : ℕ) : ℝ) * (M : ℝ) ^ Dt * E :=
      le_mul_of_one_le_right (by positivity) hE1
    linarith only [ho_real, hp_real, hCpE, hlin, hLinE]
  · set M := x.M
    have hM3 : 3 ≤ M := x.hM_ge
    have hM1 : 1 ≤ M := by omega
    have hp := hCp x
    let p1 : CoupledEvalInput r := ⟨(x, fun _ => 1), fun _ => ⟨le_rfl, by omega⟩⟩
    have ho := tmCoupledEval_time_space ora p1
    have hScomp := tm2Spec_comp_spaceOf_le (tmPairConstOne r) (tmCoupledEval ora) x
    have hdp_le : M ^ dp ≤ M ^ Ds := Nat.pow_le_pow_right hM1 (by omega)
    have hdo_le : M ^ max ora.d_s 1 ≤ M ^ Ds := Nat.pow_le_pow_right hM1 (by omega)
    have hM_le : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ Ds)
    have h1_le : 1 ≤ M ^ Ds := one_le_pow₀ hM1
    have hpS : (tmPairConstOne r).spaceOf x ≤ Cp * M ^ Ds := le_trans hp.2 (Nat.mul_le_mul_left Cp hdp_le)
    have hoS : (tmCoupledEval ora).spaceOf p1 ≤ (ora.A_s + 20 * r + 20) * M ^ Ds :=
      le_trans ho.2 (Nat.mul_le_mul_left _ hdo_le)
    have hInL : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
      have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
    have hMidL : (encodeCoupledEvalInput p1).length ≤ (10 * r + 8) * M := by
      have h := encodeCoupledEvalInput_length_le p1; dsimp only [p1] at h; nlinarith only [h, hM3]
    have hOutL : (ratEnc (PiAffine_rat x (fun _ => 1))).length ≤ (5 * r + 5) * M := by
      have h := (piAffine_rat_parts_bound hr x (fun _ => 1) (fun _ => le_rfl)).2.2.2.2; nlinarith only [h, hM3]
    have hlin : 2 * (encodeAffineSpec x).length + (encodeCoupledEvalInput p1).length +
        2 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 1 ≤ (40 * r + 60) * M ^ Ds := by
      have hsum : 2 * (encodeAffineSpec x).length + (encodeCoupledEvalInput p1).length +
          2 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 1 ≤ (40 * r + 60) * M := by
        nlinarith only [hInL, hMidL, hOutL, hM3]
      exact le_trans hsum (Nat.mul_le_mul_left _ hM_le)
    have hAs : As * M ^ Ds = Cp * M ^ Ds + (ora.A_s + 20 * r + 20) * M ^ Ds + (40 * r + 60) * M ^ Ds := by
      dsimp only [As]; ring
    have hEqS : Mcomp.spaceOf x ≤ (tmPairConstOne r).spaceOf x + (tmCoupledEval ora).spaceOf p1 +
        2 * (encodeAffineSpec x).length + (encodeCoupledEvalInput p1).length +
        2 * (ratEnc (PiAffine_rat x (fun _ => 1))).length + 1 := hScomp
    omega

/-! ## Section 3: Fixed-`r` Tuple Decoding, Möbius Weight Product, and `x.M` Extraction -/

/-- Fixed-`r` `PTM2` base-`M` tuple decoder `(M, idx) ↦ decodeTupleList r M idx`. -/
noncomputable def ptmDecodeTupleList : (r : ℕ) → PTM2 nat2Enc BTNEngine.natListBitEnc (fun p => decodeTupleList r p.1 p.2)
  | 0 => PTM2.const nat2Enc BTNEngine.natListBitEnc []
  | r + 1 =>
      let mM := PTM2.fst natEnc natEnc
      let mIdx := PTM2.snd natEnc natEnc
      let mDigit := ((mIdx.pair mM).comp PTM2.natMod).comp (PTM2.addConst 1)
      let mRest := (mM.pair ((mIdx.pair mM).comp PTM2.natDiv)).comp (ptmDecodeTupleList r)
      (mDigit.pair mRest).comp (PTM2.listCons natEnc)

private noncomputable def ptmMobJ0 : PTM2 nat3Enc natEnc (fun p => p.2.2 % p.2.1 + 1) :=
  let mM := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mIdx := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  ((mIdx.pair mM).comp PTM2.natMod).comp (PTM2.addConst 1)

private noncomputable def ptmMobDivZ : PTM2 nat3Enc intBitEnc (fun p => ((p.1 / (p.2.2 % p.2.1 + 1) : ℕ) : ℤ)) :=
  let mL := PTM2.fst natEnc nat2Enc
  ((mL.pair ptmMobJ0).comp PTM2.natDiv).comp ptmNatToInt

private noncomputable def ptmMobRecArg : PTM2 nat3Enc nat3Enc (fun p => (p.1, p.2.1, p.2.2 / p.2.1)) :=
  let mL := PTM2.fst natEnc nat2Enc
  let mM := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mIdx := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  mL.pair (mM.pair ((mIdx.pair mM).comp PTM2.natDiv))

private noncomputable def tmMobJ0Spec : TM2Spec nat3Enc natEnc (fun p => p.2.2 % p.2.1 + 1) := ptmMobJ0.spec
private lemma polyTM2_mobJ0Spec : PolyTM2 tmMobJ0Spec := ptmMobJ0.poly
attribute [irreducible] tmMobJ0Spec

private noncomputable def tmMobDivZSpec : TM2Spec nat3Enc intBitEnc (fun p => ((p.1 / (p.2.2 % p.2.1 + 1) : ℕ) : ℤ)) := ptmMobDivZ.spec
private lemma polyTM2_mobDivZSpec : PolyTM2 tmMobDivZSpec := ptmMobDivZ.poly
attribute [irreducible] tmMobDivZSpec

private noncomputable def tmMobRecArgSpec : TM2Spec nat3Enc nat3Enc (fun p => (p.1, p.2.1, p.2.2 / p.2.1)) := ptmMobRecArg.spec
private lemma polyTM2_mobRecArgSpec : PolyTM2 tmMobRecArgSpec := ptmMobRecArg.poly
attribute [irreducible] tmMobRecArgSpec

/-- Fixed-`r` `FinTM2` evaluator for `mobiusProdWeight r L M idx = ∏ i, μ(j_i) * (L / j_i)`. -/
noncomputable def tmMobiusProdWeight : (r : ℕ) → TM2Spec nat3Enc intBitEnc (fun p => mobiusProdWeight r p.1 p.2.1 p.2.2)
  | 0 => TM2Spec.const nat3Enc intBitEnc 1
  | r + 1 =>
      let mMu := TM2Spec.comp tmMobJ0Spec tmMobius
      let mHead := TM2Spec.comp (TM2Spec.pair mMu tmMobDivZSpec) tmIntMul
      let mTail := TM2Spec.comp tmMobRecArgSpec (tmMobiusProdWeight r)
      TM2Spec.comp (TM2Spec.pair mHead mTail) tmIntMul

lemma tmMobiusProdWeight_bound (r : ℕ) :
    ∃ C d : ℕ, ∀ L M idx B : ℕ, 1 ≤ B → 1 ≤ M → M ≤ B →
      (natEnc L).length ≤ B → (natEnc idx).length ≤ B →
      (tmMobiusProdWeight r).timeOf (L, M, idx) ≤ C * B ^ d ∧
      (tmMobiusProdWeight r).spaceOf (L, M, idx) ≤ C * B ^ d := by
  induction r with
  | zero =>
    refine ⟨100, 1, fun L M idx B hB1 hM1 hMB hLL hIL => ?_⟩
    have hML : (natEnc M).length ≤ B := le_trans (natEnc_length_le_self M) hMB
    have h3 : (nat3Enc (L, M, idx)).length ≤ 6 * B + 4 := by
      rw [BTNEngine.nat3Enc_len]; dsimp only; omega
    have h1 : (intBitEnc 1).length = 2 := rfl
    change (TM2Spec.const nat3Enc intBitEnc 1).timeOf (L, M, idx) ≤ _ ∧
      (TM2Spec.const nat3Enc intBitEnc 1).spaceOf (L, M, idx) ≤ _
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, h1, pow_one]
    omega
  | succ r ih =>
    obtain ⟨Cr, dr, hCr⟩ := ih
    obtain ⟨Cmu, dmu, hCmu⟩ := tmMobius_poly_val
    rcases polyTM2_mobJ0Spec with ⟨Cj, dj, hCj⟩
    rcases polyTM2_mobDivZSpec with ⟨Cd, dd, hCd⟩
    rcases polyTM2_mobRecArgSpec with ⟨Ca, da, hCa⟩
    rcases polyTM2_intMul with ⟨Cm, dm, hCm⟩
    set D := max (max (max dj dd) (max da dr)) (max dmu (max dm 2))
    set Wc := 10 * (r + 10)
    set K := 500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) * (Wc ^ D) * (2 ^ D) + 50000
    refine ⟨K, D, fun L M idx B hB1 hM1 hMB hLL hIL => ?_⟩
    have hML : (natEnc M).length ≤ B := le_trans (natEnc_length_le_self M) hMB
    have hInL : (nat3Enc (L, M, idx)).length + 1 ≤ 10 * B := by
      rw [BTNEngine.nat3Enc_len]; dsimp only; omega
    have hJ0_le : idx % M + 1 ≤ B := by have := Nat.mod_lt idx (by omega : 0 < M); omega
    have hJ0_L : (natEnc (idx % M + 1)).length ≤ B := le_trans (natEnc_length_le_self _) hJ0_le
    have hDiv_L : (natEnc (L / (idx % M + 1))).length ≤ B := le_trans (natEnc_length_div_le _ _) hLL
    have hQ_L : (natEnc (idx / M)).length ≤ B := le_trans (natEnc_length_div_le _ _) hIL
    have hMu_L : (intBitEnc (ArithmeticFunction.moebius (idx % M + 1) : ℤ)).length ≤ 2 := by
      by_cases hsf : Squarefree (idx % M + 1)
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, intBitEnc_length]
        have h1 : ((-1 : ℤ) ^ (ArithmeticFunction.cardFactors (idx % M + 1))).natAbs = 1 := by simp
        rw [h1]; decide
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; decide
    have hHeadV : ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ)).natAbs ≤ L := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : (ArithmeticFunction.moebius (idx % M + 1) : ℤ).natAbs ≤ 1 := by
        by_cases hsf : Squarefree (idx % M + 1)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      calc _ ≤ 1 * (L / (idx % M + 1)) := Nat.mul_le_mul_right _ h1
        _ ≤ L := by rw [one_mul]; exact Nat.div_le_self _ _
    have hHead_L : (intBitEnc ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ))).length ≤ B + 1 := by
      rw [intBitEnc_length]; have := le_trans (natEnc_length_mono hHeadV) hLL; omega
    have hTailV : (mobiusProdWeight r L M (idx / M)).natAbs ≤ L ^ r := mobiusProdWeight_natAbs_le r L M (idx / M)
    have hLpow_L : ∀ k : ℕ, (natEnc (L ^ k)).length ≤ k * (B + 1) + 1 := by
      intro k; induction k with
      | zero => simp [natEnc_length_one]
      | succ k ihk =>
        rw [pow_succ']
        have hmul := natEnc_length_mul_le L (L ^ k)
        have hr : (k + 1) * (B + 1) = k * (B + 1) + B + 1 := by ring
        omega
    have hTail_L : (intBitEnc (mobiusProdWeight r L M (idx / M))).length ≤ (2 * r + 2) * B + 2 := by
      rw [intBitEnc_length]
      have h1 := le_trans (natEnc_length_mono hTailV) (hLpow_L r)
      have h2 : r * (B + 1) ≤ (2 * r + 2) * B := by
        have hrB : r ≤ r * B := Nat.le_mul_of_pos_right r hB1
        have hring : (2 * r + 2) * B = r * B + r * B + 2 * B := by ring
        have hring2 : r * (B + 1) = r * B + r := by ring
        omega
      omega
    have hOut_L : (intBitEnc (mobiusProdWeight (r + 1) L M idx)).length ≤ (2 * r + 4) * B + 2 := by
      rw [intBitEnc_length]
      have h1 := le_trans (natEnc_length_mono (mobiusProdWeight_natAbs_le (r + 1) L M idx)) (hLpow_L (r + 1))
      have h2 : (r + 1) * (B + 1) ≤ (2 * r + 4) * B := by
        have hrB : r + 1 ≤ (r + 1) * B := Nat.le_mul_of_pos_right (r + 1) hB1
        have hring : (2 * r + 4) * B = (r + 1) * B + (r + 1) * B + 2 * B := by ring
        have hring2 : (r + 1) * (B + 1) = (r + 1) * B + (r + 1) := by ring
        omega
      omega
    have h1_D : 1 ≤ B ^ D := one_le_pow₀ hB1
    have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
    have hWcD : 1 ≤ Wc ^ D := one_le_pow₀ hWc1
    have h2D : 1 ≤ 2 ^ D := one_le_pow₀ (by decide)
    have hpow_le : ∀ {X e : ℕ}, X ≤ Wc * B → e ≤ D → X ^ e ≤ Wc ^ D * B ^ D := fun {X e} hX he => by
      calc X ^ e ≤ (Wc * B) ^ e := Nat.pow_le_pow_left hX e
        _ ≤ (Wc * B) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hB1) he
        _ = Wc ^ D * B ^ D := Nat.mul_pow Wc B D
    have h10B : 10 * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
    have h2B : 2 * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
    have hdj : dj ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hdd : dd ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hda : da ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hdr : dr ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hdmu : dmu ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have hdm : dm ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1D_le : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hJ0_ts := hCj (L, M, idx)
    have hJ0_b : tmMobJ0Spec.timeOf (L, M, idx) ≤ Cj * (Wc ^ D * B ^ D) ∧
        tmMobJ0Spec.spaceOf (L, M, idx) ≤ Cj * (Wc ^ D * B ^ D) := by
      have hp := hpow_le (X := (nat3Enc (L, M, idx)).length + 1) (e := dj) (le_trans hInL h10B) hdj
      exact ⟨le_trans hJ0_ts.1 (Nat.mul_le_mul_left _ hp), le_trans hJ0_ts.2 (Nat.mul_le_mul_left _ hp)⟩
    have hMu_ts := hCmu (idx % M + 1)
    have hMu_b : tmMobius.timeOf (idx % M + 1) ≤ Cmu * (Wc ^ D * B ^ D) ∧
        tmMobius.spaceOf (idx % M + 1) ≤ Cmu * (Wc ^ D * B ^ D) := by
      have hp1 := hpow_le (X := idx % M + 1 + 1) (e := dmu) (le_trans (by omega : idx % M + 1 + 1 ≤ 2 * B) h2B) hdmu
      have hp2 := hpow_le (X := (natEnc (idx % M + 1)).length + 1) (e := dmu) (le_trans (by omega : (natEnc (idx % M + 1)).length + 1 ≤ 2 * B) h2B) hdmu
      exact ⟨le_trans hMu_ts.1 (Nat.mul_le_mul_left _ hp1), le_trans hMu_ts.2 (Nat.mul_le_mul_left _ hp2)⟩
    have hDiv_ts := hCd (L, M, idx)
    have hDiv_b : tmMobDivZSpec.timeOf (L, M, idx) ≤ Cd * (Wc ^ D * B ^ D) ∧
        tmMobDivZSpec.spaceOf (L, M, idx) ≤ Cd * (Wc ^ D * B ^ D) := by
      have hp := hpow_le (X := (nat3Enc (L, M, idx)).length + 1) (e := dd) (le_trans hInL h10B) hdd
      exact ⟨le_trans hDiv_ts.1 (Nat.mul_le_mul_left _ hp), le_trans hDiv_ts.2 (Nat.mul_le_mul_left _ hp)⟩
    have hRecA_ts := hCa (L, M, idx)
    have hRecA_b : tmMobRecArgSpec.timeOf (L, M, idx) ≤ Ca * (Wc ^ D * B ^ D) ∧
        tmMobRecArgSpec.spaceOf (L, M, idx) ≤ Ca * (Wc ^ D * B ^ D) := by
      have hp := hpow_le (X := (nat3Enc (L, M, idx)).length + 1) (e := da) (le_trans hInL h10B) hda
      exact ⟨le_trans hRecA_ts.1 (Nat.mul_le_mul_left _ hp), le_trans hRecA_ts.2 (Nat.mul_le_mul_left _ hp)⟩
    have hTail_ts := hCr L M (idx / M) B hB1 hM1 hMB hLL hQ_L
    have hTail_b : (tmMobiusProdWeight r).timeOf (L, M, idx / M) ≤ Cr * (Wc ^ D * B ^ D) ∧
        (tmMobiusProdWeight r).spaceOf (L, M, idx / M) ≤ Cr * (Wc ^ D * B ^ D) := by
      have h1 : B ^ dr ≤ Wc ^ D * B ^ D := le_trans (Nat.pow_le_pow_right hB1 hdr) (Nat.le_mul_of_pos_left _ hWcD)
      exact ⟨le_trans hTail_ts.1 (Nat.mul_le_mul_left _ h1), le_trans hTail_ts.2 (Nat.mul_le_mul_left _ h1)⟩
    have hMul1_ts := hCm (ArithmeticFunction.moebius (idx % M + 1), ((L / (idx % M + 1) : ℕ) : ℤ))
    have hMul1_b : tmIntMul.timeOf (ArithmeticFunction.moebius (idx % M + 1), ((L / (idx % M + 1) : ℕ) : ℤ)) ≤ Cm * (Wc ^ D * B ^ D) ∧
        tmIntMul.spaceOf (ArithmeticFunction.moebius (idx % M + 1), ((L / (idx % M + 1) : ℕ) : ℤ)) ≤ Cm * (Wc ^ D * B ^ D) := by
      have hL1 : (int2Enc (ArithmeticFunction.moebius (idx % M + 1), ((L / (idx % M + 1) : ℕ) : ℤ))).length + 1 ≤ Wc * B := by
        rw [int2Enc_length]; dsimp only; simp only [Int.natAbs_natCast]; rw [intBitEnc_length] at hMu_L; omega
      have hp := hpow_le hL1 hdm
      exact ⟨le_trans hMul1_ts.1 (Nat.mul_le_mul_left _ hp), le_trans hMul1_ts.2 (Nat.mul_le_mul_left _ hp)⟩
    have hMul2_ts := hCm ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ), mobiusProdWeight r L M (idx / M))
    have hMul2_b : tmIntMul.timeOf ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ), mobiusProdWeight r L M (idx / M)) ≤ Cm * (Wc ^ D * B ^ D) ∧
        tmIntMul.spaceOf ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ), mobiusProdWeight r L M (idx / M)) ≤ Cm * (Wc ^ D * B ^ D) := by
      have hL2 : (int2Enc ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ), mobiusProdWeight r L M (idx / M))).length + 1 ≤ Wc * B := by
        rw [int2Enc_length]; dsimp only
        rw [intBitEnc_length] at hHead_L hTail_L
        have h1 : (2 * r + 15) * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
        have h2 : (2 * r + 15) * B = (2 * r + 2) * B + 13 * B := by ring
        omega
      have hp := hpow_le hL2 hdm
      exact ⟨le_trans hMul2_ts.1 (Nat.mul_le_mul_left _ hp), le_trans hMul2_ts.2 (Nat.mul_le_mul_left _ hp)⟩
    set U := Wc ^ D * B ^ D
    have hBU : Wc * B ≤ U := by
      simpa only [pow_one] using hpow_le (X := Wc * B) (e := 1) le_rfl h1D_le
    have h1U : 1 ≤ U := Nat.mul_pos hWcD h1_D
    have hBU10 : 10 * B ≤ U := le_trans h10B hBU
    have hInU : (nat3Enc (L, M, idx)).length ≤ 4 * U := by omega
    have hJ0U : (natEnc (idx % M + 1)).length ≤ 4 * U := by omega
    have hMuU : (intBitEnc (ArithmeticFunction.moebius (idx % M + 1) : ℤ)).length ≤ 4 * U := by omega
    have hDivU : (intBitEnc ((L / (idx % M + 1) : ℕ) : ℤ)).length ≤ 4 * U := by
      rw [intBitEnc_length, Int.natAbs_natCast]; omega
    have hHeadU : (intBitEnc ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ))).length ≤ 4 * U := by omega
    have hTailU : (intBitEnc (mobiusProdWeight r L M (idx / M))).length ≤ 4 * U := by
      have h1 : (2 * r + 4) * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
      have h2 : (2 * r + 4) * B = (2 * r + 2) * B + 2 * B := by ring
      omega
    have hOutU : (intBitEnc (mobiusProdWeight (r + 1) L M idx)).length ≤ 4 * U := by
      have h1 : (2 * r + 6) * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
      have h2 : (2 * r + 6) * B = (2 * r + 4) * B + 2 * B := by ring
      omega
    have hmid1U : (int2Enc (ArithmeticFunction.moebius (idx % M + 1), ((L / (idx % M + 1) : ℕ) : ℤ))).length ≤ 4 * U := by
      rw [int2Enc_length]; dsimp only; simp only [Int.natAbs_natCast]; rw [intBitEnc_length] at hMu_L; omega
    have hmidQU : (nat3Enc (L, M, idx / M)).length ≤ 4 * U := by rw [BTNEngine.nat3Enc_len]; dsimp only; omega
    have hmid2U : (int2Enc ((ArithmeticFunction.moebius (idx % M + 1) : ℤ) * ((L / (idx % M + 1) : ℕ) : ℤ),
        mobiusProdWeight r L M (idx / M))).length ≤ 4 * U := by
      rw [int2Enc_length]; dsimp only; rw [intBitEnc_length] at hHead_L hTail_L
      have h1 : (2 * r + 10) * B ≤ Wc * B := Nat.mul_le_mul_right B (by dsimp only [Wc]; omega)
      have h2 : (2 * r + 10) * B = (2 * r + 2) * B + 8 * B := by ring
      omega
    have hMuC_T : (TM2Spec.comp tmMobJ0Spec tmMobius).timeOf (L, M, idx) ≤ (2 * Cj + 2 * Cmu + 66) * U := by
      rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le hJ0_b.1 hMu_b.1 hInU hJ0U hMuU h1U
    have hMuC_S := le_trans (tm2Spec_comp_spaceOf_le tmMobJ0Spec tmMobius (L, M, idx)) (comp_lin_space_le hJ0_b.2 hMu_b.2 hInU hJ0U hMuU h1U)
    have hP1_T : (TM2Spec.pair (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec).timeOf (L, M, idx) ≤
        (2 * (2 * Cj + 2 * Cmu + 66) + 2 * Cd + 78) * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le hMuC_T hDiv_b.1 hInU hMuU hDivU h1U
    have hP1_S := le_trans (tm2Spec_pair_spaceOf_le (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec (L, M, idx)) (pair_lin_space_le hMuC_S hDiv_b.2 hInU hMuU hDivU h1U)
    have hHead_T : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec) tmIntMul).timeOf (L, M, idx) ≤
        (2 * (2 * (2 * Cj + 2 * Cmu + 66) + 2 * Cd + 78) + 2 * Cm + 66) * U := by
      rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le hP1_T hMul1_b.1 hInU hmid1U hHeadU h1U
    have hHead_S := le_trans (tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec) tmIntMul (L, M, idx)) (comp_lin_space_le hP1_S hMul1_b.2 hInU hmid1U hHeadU h1U)
    have hTailC_T : (TM2Spec.comp tmMobRecArgSpec (tmMobiusProdWeight r)).timeOf (L, M, idx) ≤ (2 * Ca + 2 * Cr + 66) * U := by
      rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le hRecA_b.1 hTail_b.1 hInU hmidQU hTailU h1U
    have hTailC_S := le_trans (tm2Spec_comp_spaceOf_le tmMobRecArgSpec (tmMobiusProdWeight r) (L, M, idx)) (comp_lin_space_le hRecA_b.2 hTail_b.2 hInU hmidQU hTailU h1U)
    have hP2_T : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec) tmIntMul)
        (TM2Spec.comp tmMobRecArgSpec (tmMobiusProdWeight r))).timeOf (L, M, idx) ≤
        (2 * (2 * (2 * (2 * Cj + 2 * Cmu + 66) + 2 * Cd + 78) + 2 * Cm + 66) + 2 * (2 * Ca + 2 * Cr + 66) + 78) * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le hHead_T hTailC_T hInU hHeadU hTailU h1U
    have hP2_S := le_trans (tm2Spec_pair_spaceOf_le (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmMobJ0Spec tmMobius) tmMobDivZSpec) tmIntMul)
        (TM2Spec.comp tmMobRecArgSpec (tmMobiusProdWeight r)) (L, M, idx)) (pair_lin_space_le hHead_S hTailC_S hInU hHeadU hTailU h1U)
    have hFinal_T : (tmMobiusProdWeight (r + 1)).timeOf (L, M, idx) ≤
        (2 * (2 * (2 * (2 * (2 * Cj + 2 * Cmu + 66) + 2 * Cd + 78) + 2 * Cm + 66) + 2 * (2 * Ca + 2 * Cr + 66) + 78) + 2 * Cm + 66) * U := by
      dsimp only [tmMobiusProdWeight]; rw [tm2Spec_comp_timeOf]
      exact comp_lin_time_le hP2_T hMul2_b.1 hInU hmid2U hOutU h1U
    have hFinal_S : (tmMobiusProdWeight (r + 1)).spaceOf (L, M, idx) ≤
        (Cj + Cmu + 21 + Cd + 35 + Cm + 21 + (Ca + Cr + 21) + 35 + Cm + 21) * U := by
      dsimp only [tmMobiusProdWeight]
      exact le_trans (tm2Spec_comp_spaceOf_le _ tmIntMul (L, M, idx)) (comp_lin_space_le hP2_S hMul2_b.2 hInU hmid2U hOutU h1U)
    have hKge : ∀ C0 : ℕ, C0 ≤ 40 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) + 3000 → C0 * U ≤ K * B ^ D := fun C0 hC0 => by
      have h1 : C0 ≤ 500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) * 2 ^ D := by
        have ha : 500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) ≤ 500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) * 2 ^ D :=
          Nat.le_mul_of_pos_right _ h2D
        omega
      calc C0 * U ≤ (500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) * 2 ^ D) * (Wc ^ D * B ^ D) := Nat.mul_le_mul_right U h1
        _ = (500 * (Cj + Cd + Ca + Cr + Cmu + Cm + 10) * (Wc ^ D) * (2 ^ D)) * B ^ D := by ring
        _ ≤ K * B ^ D := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
    exact ⟨le_trans hFinal_T (hKge _ (by omega)), le_trans hFinal_S (hKge _ (by omega))⟩

/-- Extracts `x.M` from `encodeAffineSpec x` in polynomial time and space. -/
noncomputable def tmExtractM (r : ℕ) :
    TM2Spec (encodeAffineSpec (r := r)) natEnc (fun x => x.M) :=
  let mRaw : PTM2 (fun l : List Bool => l) natEnc (fun l => (l.length - r) / (2 * r + 1) - 1) :=
    PTM2.comp ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
      ((((PTM2.listLength boolBitEnc false).comp (PTM2.subConst r)).pair
        (PTM2.const boolListBitEnc natEnc (2 * r + 1))).comp PTM2.natDiv |>.comp (PTM2.subConst 1))
  mRaw.spec.pullback encodeAffineSpec (fun _ => rfl) (fun x => by rw [affineLenToM_eq r x])

lemma tmExtractM_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ x : AffineSpec r,
      (tmExtractM r).timeOf x ≤ C * x.M ^ d ∧ (tmExtractM r).spaceOf x ≤ C * x.M ^ d := by
  let mRaw : PTM2 (fun l : List Bool => l) natEnc (fun l => (l.length - r) / (2 * r + 1) - 1) :=
    PTM2.comp ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
      ((((PTM2.listLength boolBitEnc false).comp (PTM2.subConst r)).pair
        (PTM2.const boolListBitEnc natEnc (2 * r + 1))).comp PTM2.natDiv |>.comp (PTM2.subConst 1))
  rcases mRaw.poly with ⟨C, d, hC⟩
  refine ⟨C * (4 * r + 6) ^ d, d, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := x.hM_ge
  have hL : (encodeAffineSpec x).length + 1 ≤ (4 * r + 6) * x.M := by
    rw [encodeAffineSpec_length]
    have h1 : (2 * r + 1) * (x.M + 1) + r + 1 = (2 * r + 1) * x.M + 3 * r + 2 := by ring
    have h2 : (4 * r + 6) * x.M = (2 * r + 1) * x.M + 2 * r * x.M + 5 * x.M := by ring
    have h3 : 3 * r ≤ 2 * r * x.M := by nlinarith
    omega
  have hp : ((encodeAffineSpec x).length + 1) ^ d ≤ (4 * r + 6) ^ d * x.M ^ d := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL d
  have hcx := hC (encodeAffineSpec x)
  exact ⟨le_trans hcx.1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp),
         le_trans hcx.2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp)⟩

attribute [irreducible] tmExtractM


end PrimeDirichletTM2.TM2.AffineCounting
