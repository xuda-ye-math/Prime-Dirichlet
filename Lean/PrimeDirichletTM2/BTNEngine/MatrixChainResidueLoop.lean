import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers

/-!
# Residue-Collection `FinTM2` Loop for Paper Lemma 6 (`MatrixChainResidueLoop`)

Implements `build_residue_loop_tm2`, iterating a subexponential-time, polynomial-space
per-prime BTN contraction oracle `M_ora` over the first `P_rec + 1` primes and reducing each
contraction modulo `q` while preserving `poly(s) * expBudget` time and `poly(s)` working space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

noncomputable def expBudget (c_t : ℝ) (A_t d_t s : ℕ) : ℕ :=
  ⌈(A_t : ℝ) * (s : ℝ) ^ d_t * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))⌉₊ + 1

lemma one_le_two_rpow_subexp {c_t : ℝ} (hc : 0 < c_t) {s : ℕ} (hs : 2 ≤ s) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hlog : 0 < Real.log (s : ℝ) := Real.log_pos hs1
  have hsq : 0 < Real.sqrt (Real.log (s : ℝ)) := Real.sqrt_pos.mpr hlog
  have hexp : 0 ≤ c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by positivity
  exact Real.one_le_rpow (by norm_num) hexp

lemma expBudget_le_real {c_t : ℝ} (hc : 0 < c_t) {A_t d_t s : ℕ} (hs : 2 ≤ s) :
    (expBudget c_t A_t d_t s : ℝ) ≤
      ((A_t + 2 : ℕ) : ℝ) * (s : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
  unfold expBudget
  set E := (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))
  have hE1 : 1 ≤ E := one_le_two_rpow_subexp hc hs
  have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ d_t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
  have hceil : (⌈(A_t : ℝ) * (s : ℝ) ^ d_t * E⌉₊ : ℝ) ≤ (A_t : ℝ) * (s : ℝ) ^ d_t * E + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  push_cast
  nlinarith

/-- Subtype of valid per-prime BTN oracle queries `(a, (q, β))` with `2 ≤ q ≤ 2 * (P_rec a + 8)^2`. -/
abbrev MCQuery (α : Type) (P_rec : α → ℕ) :=
  { x : α × (ℕ × Bool) // 2 ≤ x.2.1 ∧ x.2.1 ≤ 2 * (P_rec x.1 + 8) ^ 2 }

def mcQueryEnc {α : Type} (eInst : α → List Bool) (P_rec : α → ℕ) : MCQuery α P_rec → List Bool :=
  fun x => pairBitEnc eInst (pairBitEnc natEnc boolBitEnc) x.val

/-- Subtype of residue-collection loop states `(a, (remQs, accRev))`. -/
abbrev ResLoopSt (α : Type) (P_rec : α → ℕ) :=
  { s : α × (List ℕ × List ℕ) // ∀ q ∈ s.2.1, 2 ≤ q ∧ q ≤ 2 * (P_rec s.1 + 8) ^ 2 }

def resLoopEnc {α : Type} (eInst : α → List Bool) (P_rec : α → ℕ) :
    ResLoopSt α P_rec → List Bool :=
  fun s => pairBitEnc eInst (pairBitEnc natListBitEnc natListBitEnc) s.val

private lemma headD_two_valid {P_rec : ℕ} {qs : List ℕ}
    (h : ∀ q ∈ qs, 2 ≤ q ∧ q ≤ 2 * (P_rec + 8) ^ 2) :
    2 ≤ qs.headD 2 ∧ qs.headD 2 ≤ 2 * (P_rec + 8) ^ 2 := by
  cases qs with
  | nil =>
    refine ⟨le_rfl, ?_⟩
    simp only [List.headD_nil, sq]; nlinarith
  | cons q _ => exact h q (List.mem_cons_self ..)

private noncomputable def ptmResQry {α : Type} (eInst : α → List Bool) (β : Bool) :
    PTM2 (pairBitEnc eInst (pairBitEnc natListBitEnc natListBitEnc))
      (pairBitEnc eInst (pairBitEnc natEnc boolBitEnc))
      (fun s => (s.1, (s.2.1.headD 2, β))) :=
  let pe2 := pairBitEnc natListBitEnc natListBitEnc
  let mA := PTM2.fst eInst pe2
  let mQ := ((PTM2.snd eInst pe2).comp (PTM2.fst natListBitEnc natListBitEnc)).comp
    (PTM2.listHeadD natEnc 2)
  mA.pair (mQ.pair (PTM2.const (pairBitEnc eInst pe2) boolBitEnc β))

private noncomputable def ptmResPost {α : Type} (eInst : α → List Bool) :
    PTM2 (pairBitEnc (pairBitEnc eInst (pairBitEnc natListBitEnc natListBitEnc)) natEnc)
      (sumBitEnc (pairBitEnc eInst (pairBitEnc natListBitEnc natListBitEnc)) natListBitEnc)
      (fun p =>
        if p.1.2.1.isEmpty then .inr p.1.2.2.reverse
        else .inl (p.1.1, (p.1.2.1.tail, (p.2 % p.1.2.1.headD 2) :: p.1.2.2))) :=
  let pe2 := pairBitEnc natListBitEnc natListBitEnc
  let peSt := pairBitEnc eInst pe2
  let mSt := PTM2.fst peSt natEnc
  let mVal := PTM2.snd peSt natEnc
  let mA := mSt.comp (PTM2.fst eInst pe2)
  let mP := mSt.comp (PTM2.snd eInst pe2)
  let mQs := mP.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mAcc := mP.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mDone := (mAcc.comp (PTM2.listRev natEnc 0)).comp (PTM2.inr peSt natListBitEnc)
  let mQ := mQs.comp (PTM2.listHeadD natEnc 2)
  let mRes := (mVal.pair mQ).comp PTM2.natMod
  let mTail := mQs.comp (PTM2.listTail natEnc 2)
  let mAcc' := (mRes.pair mAcc).comp (PTM2.listCons natEnc)
  let mNext := (mA.pair (mTail.pair mAcc')).comp (PTM2.inl peSt natListBitEnc)
  ((mQs.comp (PTM2.listIsNil natEnc)).cond mDone mNext).weaken (fun _ => rfl)

private noncomputable def tmResQry {α : Type} (eInst : α → List Bool) (β : Bool) :=
  (ptmResQry eInst β).spec
private lemma polyTM2_resQry {α : Type} (eInst : α → List Bool) (β : Bool) :
    PolyTM2 (tmResQry eInst β) := (ptmResQry eInst β).poly
attribute [irreducible] tmResQry

private noncomputable def tmResPost {α : Type} (eInst : α → List Bool) :=
  (ptmResPost eInst).spec
private lemma polyTM2_resPost {α : Type} (eInst : α → List Bool) :
    PolyTM2 (tmResPost eInst) := (ptmResPost eInst).poly
attribute [irreducible] tmResPost

/-- Residue-collection loop over a prime list `qs`, calling `M_ora` on each `q ∈ qs` and
reducing modulo `q`, preserving subexponential time `poly(s) * expBudget` and `poly(s)` space. -/
theorem build_residue_loop_tm2
    {α : Type} {eInst : α → List Bool} (size : α → ℕ) (P_rec : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (prC prD : ℕ) (hPR : ∀ a, P_rec a + 8 ≤ prC * (size a) ^ prD)
    {evalOra : MCQuery α P_rec → ℕ}
    (M_ora : TM2Spec (mcQueryEnc eInst P_rec) natEnc evalOra)
    (c_t : ℝ) (A_t d_t A_s d_s : ℕ) (_hc : 0 < c_t)
    (hOra : ∀ x : MCQuery α P_rec,
      (M_ora.timeOf x : ℝ) ≤ (A_t : ℝ) * (size x.val.1 : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (size x.val.1 : ℝ) / Real.sqrt (Real.log (size x.val.1 : ℝ))) ∧
      M_ora.spaceOf x ≤ A_s * (size x.val.1) ^ d_s)
    (β : Bool) :
    let evalRes : (a : α) → (q : ℕ) → (2 ≤ q ∧ q ≤ 2 * (P_rec a + 8) ^ 2) → ℕ :=
      fun a q hq => evalOra ⟨(a, (q, β)), hq⟩ % q
    let initSt : α → ResLoopSt α P_rec := fun a =>
      ⟨(a, (ArithSubroutines.firstKPrimes (P_rec a + 1), [])), fun q hq =>
        ⟨(ArithSubroutines.firstKPrimes_prime (P_rec a + 1) hq).two_le,
         by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (P_rec a + 1) hq⟩⟩
    ∃ (M_loop : TM2Spec (resLoopEnc eInst P_rec) natListBitEnc
        (fun s => s.val.2.2.reverse ++ s.val.2.1.attach.map (fun ⟨q, hq⟩ => evalRes s.val.1 q (s.property q hq))))
      (B_t d_bt B_s d_bs : ℕ),
      ∀ a : α,
        M_loop.timeOf (initSt a) ≤ B_t * (size a) ^ d_bt * expBudget c_t A_t d_t (size a) ∧
        M_loop.spaceOf (initSt a) ≤ B_s * (size a) ^ d_bs := by
  intro evalRes initSt
  let finalFn : ResLoopSt α P_rec → List ℕ :=
    fun s => s.val.2.2.reverse ++ s.val.2.1.attach.map (fun ⟨q, hq⟩ => evalRes s.val.1 q (s.property q hq))
  let stepFn : ResLoopSt α P_rec → ResLoopSt α P_rec ⊕ List ℕ := fun s =>
    if s.val.2.1.isEmpty then .inr s.val.2.2.reverse
    else
      let q := s.val.2.1.headD 2
      let hq := headD_two_valid s.property
      let r := evalOra ⟨(s.val.1, (q, β)), hq⟩ % q
      .inl ⟨(s.val.1, (s.val.2.1.tail, r :: s.val.2.2)),
        fun q' hq' => s.property q' (List.mem_of_mem_tail hq')⟩
  -- Build `mStep` by composing 3 clean stages: `tmResQry` -> `M_ora` -> `tmResPost`.
  let mQryRaw := tmResQry eInst β
  let mQry : TM2Spec (resLoopEnc eInst P_rec) (mcQueryEnc eInst P_rec)
      (fun s => ⟨(s.val.1, (s.val.2.1.headD 2, β)), headD_two_valid s.property⟩) :=
    { tm := mQryRaw.tm, inputAlphabet := mQryRaw.inputAlphabet, outputAlphabet := mQryRaw.outputAlphabet,
      timeOf := fun s => mQryRaw.timeOf s.val, spaceOf := fun s => mQryRaw.spaceOf s.val,
      runs := fun s => mQryRaw.runs s.val }
  let mWithVal := TM2Spec.pair (TM2Spec.id (resLoopEnc eInst P_rec)) (TM2Spec.comp mQry M_ora)
  let mPostRaw := tmResPost eInst
  let mPost : TM2Spec (pairBitEnc (resLoopEnc eInst P_rec) natEnc)
      (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc)
      (fun p =>
        if p.1.val.2.1.isEmpty then .inr p.1.val.2.2.reverse
        else .inl ⟨(p.1.val.1, (p.1.val.2.1.tail, (p.2 % p.1.val.2.1.headD 2) :: p.1.val.2.2)),
          fun q' hq' => p.1.property q' (List.mem_of_mem_tail hq')⟩) :=
    { tm := mPostRaw.tm, inputAlphabet := mPostRaw.inputAlphabet, outputAlphabet := mPostRaw.outputAlphabet,
      timeOf := fun p => mPostRaw.timeOf (p.1.val, p.2), spaceOf := fun p => mPostRaw.spaceOf (p.1.val, p.2),
      runs := fun p => by
        have h := mPostRaw.runs (p.1.val, p.2)
        have henc :
            sumBitEnc (pairBitEnc eInst (pairBitEnc natListBitEnc natListBitEnc)) natListBitEnc
              (if p.1.val.2.1.isEmpty then .inr p.1.val.2.2.reverse
               else .inl (p.1.val.1, (p.1.val.2.1.tail, (p.2 % p.1.val.2.1.headD 2) :: p.1.val.2.2))) =
            sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc
              (if p.1.val.2.1.isEmpty then .inr p.1.val.2.2.reverse
               else .inl ⟨(p.1.val.1, (p.1.val.2.1.tail, (p.2 % p.1.val.2.1.headD 2) :: p.1.val.2.2)),
                 fun q' hq' => p.1.property q' (List.mem_of_mem_tail hq')⟩) := by
          cases p.1.val.2.1.isEmpty <;> rfl
        rw [← henc]; exact h }
  let mStep : TM2Spec (resLoopEnc eInst P_rec) (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc) stepFn :=
    TM2Spec.comp mWithVal mPost
  -- Step cost bound from `PolyTM2` of `tmResQry` and `tmResPost`.
  rcases polyTM2_resQry eInst β with ⟨Cqry, dqry, hqry⟩
  rcases polyTM2_resPost eInst with ⟨Cpst, dpst, hpst⟩
  let dst := max 1 (max dqry dpst)
  let Cst := 30 * (Cqry + Cpst * 4 ^ dpst + 40)
  have hSt : ∀ (s : ResLoopSt α P_rec) (B : ℕ),
      1 ≤ B →
      (resLoopEnc eInst P_rec s).length + 1 ≤ B →
      A_s * (size s.val.1) ^ d_s ≤ B →
      mStep.timeOf s ≤ Cst * B ^ dst * expBudget c_t A_t d_t (size s.val.1) ∧
      mStep.spaceOf s ≤ Cst * B ^ dst := by
    intro s B hB1 hLen hAs
    let qx : MCQuery α P_rec := ⟨(s.val.1, (s.val.2.1.headD 2, β)), headD_two_valid s.property⟩
    have hEB1 : 1 ≤ expBudget c_t A_t d_t (size s.val.1) := by unfold expBudget; omega
    have hOra_t : M_ora.timeOf qx ≤ expBudget c_t A_t d_t (size s.val.1) := by
      have h1 := (hOra qx).1
      have h2 : (M_ora.timeOf qx : ℝ) ≤ (expBudget c_t A_t d_t (size s.val.1) : ℝ) := by
        unfold expBudget
        have := Nat.le_ceil ((A_t : ℝ) * (size s.val.1 : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size s.val.1 : ℝ) / Real.sqrt (Real.log (size s.val.1 : ℝ))))
        push_cast; linarith
      exact Nat.cast_le.mp h2
    have hOra_s : M_ora.spaceOf qx ≤ B := le_trans (hOra qx).2 hAs
    have hValLen : (natEnc (evalOra qx)).length ≤ B :=
      le_trans (tm2Spec_output_length_le_spaceOf M_ora qx) hOra_s
    have hBD1 : B ≤ B ^ dst := by
      simpa only [pow_one] using Nat.pow_le_pow_right hB1 (le_max_left 1 (max dqry dpst))
    have hBD_pos : 1 ≤ B ^ dst := one_le_pow₀ hB1
    have hQry_pow : ((resLoopEnc eInst P_rec s).length + 1) ^ dqry ≤ B ^ dst :=
      le_trans (Nat.pow_le_pow_left hLen dqry)
        (Nat.pow_le_pow_right hB1 (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hQry_t : mQry.timeOf s ≤ Cqry * B ^ dst :=
      le_trans (hqry s.val).1 (Nat.mul_le_mul_left Cqry hQry_pow)
    have hQry_s : mQry.spaceOf s ≤ Cqry * B ^ dst :=
      le_trans (hqry s.val).2 (Nat.mul_le_mul_left Cqry hQry_pow)
    have hQry_o : (mcQueryEnc eInst P_rec qx).length ≤ Cqry * B ^ dst :=
      le_trans (tm2Spec_output_length_le_spaceOf mQry s) hQry_s
    have hVal_t : (TM2Spec.comp mQry M_ora).timeOf s ≤
        2 * expBudget c_t A_t d_t (size s.val.1) + 6 * (Cqry * B ^ dst) + 30 * B ^ dst := by
      rw [tm2Spec_comp_timeOf]; change 2 * mQry.timeOf s + 2 * M_ora.timeOf qx +
        4 * (resLoopEnc eInst P_rec s).length + 4 * (mcQueryEnc eInst P_rec qx).length +
        4 * (natEnc (evalOra qx)).length + 18 ≤ _; omega
    have hVal_s : (TM2Spec.comp mQry M_ora).spaceOf s ≤ 2 * (Cqry * B ^ dst) + 8 * B ^ dst := by
      have h1 := tm2Spec_comp_spaceOf_le mQry M_ora s
      change (TM2Spec.comp mQry M_ora).spaceOf s ≤ mQry.spaceOf s + M_ora.spaceOf qx +
        2 * (resLoopEnc eInst P_rec s).length + (mcQueryEnc eInst P_rec qx).length +
        2 * (natEnc (evalOra qx)).length + 1 at h1
      omega
    have hWithLen : (pairBitEnc (resLoopEnc eInst P_rec) natEnc (s, evalOra qx)).length + 1 ≤ 4 * B := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hPst_pow : ((pairBitEnc (resLoopEnc eInst P_rec) natEnc (s, evalOra qx)).length + 1) ^ dpst ≤
        4 ^ dpst * B ^ dst := by
      calc _ ≤ (4 * B) ^ dpst := Nat.pow_le_pow_left hWithLen dpst
        _ = 4 ^ dpst * B ^ dpst := mul_pow 4 B dpst
        _ ≤ 4 ^ dpst * B ^ dst :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hPst_t : mPost.timeOf (s, evalOra qx) ≤ Cpst * 4 ^ dpst * B ^ dst := by
      simpa only [mul_assoc] using le_trans (hpst (s.val, evalOra qx)).1 (Nat.mul_le_mul_left Cpst hPst_pow)
    have hPst_s : mPost.spaceOf (s, evalOra qx) ≤ Cpst * 4 ^ dpst * B ^ dst := by
      simpa only [mul_assoc] using le_trans (hpst (s.val, evalOra qx)).2 (Nat.mul_le_mul_left Cpst hPst_pow)
    have hPst_o : (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc (stepFn s)).length ≤
        Cpst * 4 ^ dpst * B ^ dst :=
      le_trans (tm2Spec_output_length_le_spaceOf mPost (s, evalOra qx)) hPst_s
    have hWV_t : mWithVal.timeOf s ≤
        4 * expBudget c_t A_t d_t (size s.val.1) + 12 * (Cqry * B ^ dst) + 120 * B ^ dst := by
      dsimp only [mWithVal]; rw [tm2Spec_pair_timeOf, tm2Spec_id_timeOf]
      change 2 * (4 * (resLoopEnc eInst P_rec s).length + 6) + 2 * (TM2Spec.comp mQry M_ora).timeOf s +
        6 * (resLoopEnc eInst P_rec s).length + 4 * (resLoopEnc eInst P_rec s).length +
        4 * (natEnc (evalOra qx)).length + 22 ≤ _; omega
    have hWV_s : mWithVal.spaceOf s ≤ 2 * (Cqry * B ^ dst) + 30 * B ^ dst := by
      have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.id (resLoopEnc eInst P_rec)) (TM2Spec.comp mQry M_ora) s
      rw [tm2Spec_id_spaceOf] at h1
      change mWithVal.spaceOf s ≤ (3 * (resLoopEnc eInst P_rec s).length + 1) +
        (TM2Spec.comp mQry M_ora).spaceOf s + 3 * (resLoopEnc eInst P_rec s).length +
        3 * (resLoopEnc eInst P_rec s).length + 2 * (natEnc (evalOra qx)).length + 3 at h1
      omega
    have hCst_eq : Cst * B ^ dst =
        30 * (Cqry * B ^ dst) + 30 * (Cpst * 4 ^ dpst * B ^ dst) + 1200 * B ^ dst := by
      dsimp only [Cst]; ring
    constructor
    · dsimp only [mStep]; rw [tm2Spec_comp_timeOf]
      have hsplit : Cst * B ^ dst * expBudget c_t A_t d_t (size s.val.1) =
          (Cst - 10) * B ^ dst * expBudget c_t A_t d_t (size s.val.1) +
            10 * B ^ dst * expBudget c_t A_t d_t (size s.val.1) := by
        have : 10 ≤ Cst := by dsimp only [Cst]; omega
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel this]
      have h10 : 8 * expBudget c_t A_t d_t (size s.val.1) ≤
          10 * B ^ dst * expBudget c_t A_t d_t (size s.val.1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hRest : (Cst - 10) * B ^ dst ≤ (Cst - 10) * B ^ dst * expBudget c_t A_t d_t (size s.val.1) :=
        Nat.le_mul_of_pos_right _ hEB1
      have hCst10 : (Cst - 10) * B ^ dst + 10 * B ^ dst = Cst * B ^ dst := by
        have : 10 ≤ Cst := by dsimp only [Cst]; omega
        rw [← Nat.add_mul, Nat.sub_add_cancel this]
      have hsum : 2 * mWithVal.timeOf s + 2 * mPost.timeOf (s, evalOra qx) +
          4 * (resLoopEnc eInst P_rec s).length +
          4 * (pairBitEnc (resLoopEnc eInst P_rec) natEnc (s, evalOra qx)).length +
          4 * (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc (stepFn s)).length + 18 ≤
          8 * expBudget c_t A_t d_t (size s.val.1) + (Cst - 10) * B ^ dst := by
        have : 10 * B ^ dst ≤ 1200 * B ^ dst := by omega
        omega
      change 2 * mWithVal.timeOf s + 2 * mPost.timeOf (s, evalOra qx) +
          4 * (resLoopEnc eInst P_rec s).length +
          4 * (pairBitEnc (resLoopEnc eInst P_rec) natEnc (s, evalOra qx)).length +
          4 * (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc (stepFn s)).length + 18 ≤ _
      omega
    · have h1 := tm2Spec_comp_spaceOf_le mWithVal mPost s
      change mStep.spaceOf s ≤ mWithVal.spaceOf s + mPost.spaceOf (s, evalOra qx) +
        2 * (resLoopEnc eInst P_rec s).length +
        (pairBitEnc (resLoopEnc eInst P_rec) natEnc (s, evalOra qx)).length +
        2 * (sumBitEnc (resLoopEnc eInst P_rec) natListBitEnc (stepFn s)).length + 1 at h1
      omega
  -- Loop invariant & `tmLoopBounded`.
  let qBitMax : α → ℕ := fun a => (natEnc (2 * (P_rec a + 8) ^ 2)).length
  let B0 : ResLoopSt α P_rec → ℕ := fun s0 =>
    4 * (resLoopEnc eInst P_rec s0).length +
      2 * s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) +
      A_s * (size s0.val.1) ^ d_s + 40
  let stepT : ResLoopSt α P_rec → ℕ := fun s0 =>
    6 * Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1) + 20 * B0 s0 + 40
  let stepS : ResLoopSt α P_rec → ℕ := fun s0 =>
    Cst * (B0 s0) ^ dst + 4 * B0 s0 + 20
  have htrace : ∀ s0, ∃ t s, t ≤ (s0.val.2.1.length + 1) * stepT s0 ∧ s ≤ stepS s0 ∧
      LoopTrace stepFn
        (fun x => 2 * mStep.timeOf x + 4 * (resLoopEnc eInst P_rec x).length +
          4 * (match stepFn x with
            | .inl x' => (resLoopEnc eInst P_rec x').length
            | .inr b => (natListBitEnc b).length) + 12)
        (fun x => max (mStep.spaceOf x) (max (resLoopEnc eInst P_rec x).length
          (match stepFn x with
            | .inl x' => (resLoopEnc eInst P_rec x').length
            | .inr b => (natListBitEnc b).length)))
        s0 (finalFn s0) t s :=
    fun s0 => by
      refine loopTrace_of_measure_le
        (fun s : ResLoopSt α P_rec =>
          s.val.1 = s0.val.1 ∧
          s.val.2.1.length ≤ s0.val.2.1.length ∧
          (natListBitEnc s.val.2.1).length ≤ (natListBitEnc s0.val.2.1).length ∧
          (natListBitEnc s.val.2.2).length + s.val.2.1.length * (2 * qBitMax s0.val.1 + 2) ≤
            (natListBitEnc s0.val.2.2).length + s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) ∧
          finalFn s = finalFn s0)
        (fun s => s.val.2.1.length) finalFn (s0.val.2.1.length + 1) (stepT s0) (stepS s0)
        (fun s ⟨ha, hlen, hql, hacc, hfin⟩ => by
          have hB1 : 1 ≤ B0 s0 := by dsimp only [B0]; omega
          have hSL : (resLoopEnc eInst P_rec s).length + 1 ≤ B0 s0 := by
            have h0 : (eInst s0.val.1).length + (natListBitEnc s0.val.2.1).length +
                (natListBitEnc s0.val.2.2).length ≤ (resLoopEnc eInst P_rec s0).length := by
              simp only [resLoopEnc, pairBitEnc_length]; omega
            have h2s : 2 * s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) =
                2 * (s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2)) := by ring
            simp only [resLoopEnc, pairBitEnc_length, ha]
            dsimp only [B0]; omega
          have hAs : A_s * (size s.val.1) ^ d_s ≤ B0 s0 := by rw [ha]; dsimp only [B0]; omega
          have hcost := hSt s (B0 s0) hB1 hSL hAs
          rw [ha] at hcost
          rcases s with ⟨⟨a, qs, acc⟩, hqs⟩
          dsimp only at ha hlen hql hacc hfin hSL hcost
          have hOut : (match stepFn ⟨(a, (qs, acc)), hqs⟩ with
              | .inl x' => (resLoopEnc eInst P_rec x').length
              | .inr b => (natListBitEnc b).length) ≤ 2 * B0 s0 := by
            cases qs with
            | nil =>
              simp only [stepFn, List.isEmpty_nil, ↓reduceIte, listBitEnc_reverse_len]
              simp only [resLoopEnc, pairBitEnc_length, natListBitEnc] at hSL; omega
            | cons q qs =>
              have hq_b : q ≤ 2 * (P_rec s0.val.1 + 8) ^ 2 := by
                rw [← ha]; exact (hqs q (List.mem_cons_self ..)).2
              have hr_b : (natEnc (evalOra ⟨(a, (q, β)), headD_two_valid hqs⟩ % q)).length ≤
                  qBitMax s0.val.1 :=
                le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by
                  have := (hqs q (List.mem_cons_self ..)).1; omega))))
                  (natEnc_length_mono hq_b)
              have htl_b : (natListBitEnc qs).length ≤ (natListBitEnc s0.val.2.1).length := by
                rw [listBitEnc_cons_len] at hql; simp only [natListBitEnc] at hql ⊢; omega
              have h0 : (eInst s0.val.1).length + (natListBitEnc s0.val.2.1).length +
                  (natListBitEnc s0.val.2.2).length ≤ (resLoopEnc eInst P_rec s0).length := by
                simp only [resLoopEnc, pairBitEnc_length]; omega
              have hacc1 : (natListBitEnc acc).length + (2 * qBitMax s0.val.1 + 2) ≤
                  (natListBitEnc s0.val.2.2).length + s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) := by
                rw [List.length_cons, Nat.succ_mul] at hacc; omega
              have h2s : 2 * s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) =
                  2 * (s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2)) := by ring
              have hInA : (eInst a).length = (eInst s0.val.1).length :=
                congrArg (fun x => (eInst x).length) ha
              have hstep_cons : stepFn ⟨(a, (q :: qs, acc)), hqs⟩ =
                  .inl ⟨(a, (qs, (evalOra ⟨(a, (q, β)), headD_two_valid hqs⟩ % q) :: acc)),
                    fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')⟩ := rfl
              rw [hstep_cons]
              change (resLoopEnc eInst P_rec ⟨(a, (qs, (evalOra ⟨(a, (q, β)),
                headD_two_valid hqs⟩ % q) :: acc)),
                fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')⟩).length ≤ 2 * B0 s0
              simp only [resLoopEnc, pairBitEnc_length, listBitEnc_cons_len]
              rw [hInA]
              simp only [natListBitEnc] at hacc1 htl_b h0 ⊢; dsimp only [B0]; omega
          have h6q : 6 * Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1) =
              6 * (Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1)) := by ring
          refine ⟨by
              dsimp only [stepT]
              cases hst : stepFn ⟨(a, (qs, acc)), hqs⟩ <;> simp only [hst] at hOut ⊢ <;> omega,
            by
              dsimp only [stepS]
              cases hst : stepFn ⟨(a, (qs, acc)), hqs⟩ <;> simp only [hst] at hOut ⊢ <;> omega,
            ?_⟩
          cases qs with
          | nil =>
            simp only [stepFn, List.isEmpty_nil, ↓reduceIte]
            simp [finalFn]
          | cons q qs =>
            simp only [stepFn, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              List.tail_cons]
            have hq_b : q ≤ 2 * (P_rec s0.val.1 + 8) ^ 2 := by
              rw [← ha]; exact (hqs q (List.mem_cons_self ..)).2
            have hr_b : (natEnc (evalOra ⟨(a, (q, β)), headD_two_valid hqs⟩ % q)).length ≤
                qBitMax s0.val.1 :=
              le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by
                have := (hqs q (List.mem_cons_self ..)).1; omega))))
                (natEnc_length_mono hq_b)
            have hfin_step : finalFn ⟨(a, (qs, (evalOra ⟨(a, (q, β)),
                headD_two_valid hqs⟩ % q) :: acc)),
                fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')⟩ =
                finalFn ⟨(a, (q :: qs, acc)), hqs⟩ := by
              dsimp only [finalFn]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
                List.attach_cons, List.map_cons, List.map_map]
              rfl
            have hfin' : finalFn ⟨(a, (qs, (evalOra ⟨(a, (q, β)),
                headD_two_valid hqs⟩ % q) :: acc)),
                fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')⟩ = finalFn s0 :=
              hfin_step.trans hfin
            have hacc' : (natListBitEnc ((evalOra ⟨(a, (q, β)),
                headD_two_valid hqs⟩ % q) :: acc)).length +
                qs.length * (2 * qBitMax s0.val.1 + 2) ≤
                (natListBitEnc s0.val.2.2).length + s0.val.2.1.length * (2 * qBitMax s0.val.1 + 2) := by
              rw [List.length_cons, Nat.succ_mul] at hacc
              simp only [natListBitEnc, listBitEnc_cons_len] at hacc ⊢; omega
            have hql' : (natListBitEnc qs).length ≤ (natListBitEnc s0.val.2.1).length := by
              rw [listBitEnc_cons_len] at hql; simp only [natListBitEnc] at hql ⊢; omega
            exact ⟨⟨ha, by rw [List.length_cons] at hlen; omega, hql', hacc', hfin'⟩,
              hfin_step, by simp⟩)
        s0 ⟨rfl, le_rfl, le_rfl, le_rfl, rfl⟩ le_rfl
  let M_loop : TM2Spec (resLoopEnc eInst P_rec) natListBitEnc finalFn :=
    tmLoopBounded finalFn mStep (fun s0 => (s0.val.2.1.length + 1) * stepT s0) stepS
      (fun s0 => by
        rcases htrace s0 with ⟨t, s, ht, hs, htr⟩
        refine ⟨t, s, ht, hs, ?_⟩
        convert htr using 1 <;> (funext x; cases stepFn x <;> rfl))
  -- Bound `B0 (initSt a)` polynomially in `size a`.
  let dB := max (max inLenD d_s) (3 * prD)
  let CB := 200 * (inLenC + A_s + prC ^ 3 + 10)
  let D_bt := max (dB * dst) dB + prD
  let B_t := 200 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) + 2000
  let D_bs := max (dB * dst) dB
  let B_s := 20 * (Cst + 1) * (CB + 1) ^ (dst + 1) + 200
  refine ⟨M_loop, B_t, D_bt, B_s, D_bs, fun a => ?_⟩
  have hs2 := hSize a; have hs1 : 1 ≤ size a := by omega
  have hqM : qBitMax a ≤ 2 * (prC ^ 2 * (size a) ^ (2 * prD)) := by
    have h1 := natEnc_length_le_self (2 * (P_rec a + 8) ^ 2)
    have h2 : (P_rec a + 8) ^ 2 ≤ prC ^ 2 * (size a) ^ (2 * prD) := by
      calc (P_rec a + 8) ^ 2 ≤ (prC * (size a) ^ prD) ^ 2 := Nat.pow_le_pow_left (hPR a) 2
        _ = prC ^ 2 * (size a) ^ (2 * prD) := by rw [mul_pow, ← pow_mul]; ring_nf
    dsimp only [qBitMax]; omega
  have hqsLen : (ArithSubroutines.firstKPrimes (P_rec a + 1)).length = P_rec a + 1 :=
    ArithSubroutines.firstKPrimes_length _
  have hqsBits : (natListBitEnc (ArithSubroutines.firstKPrimes (P_rec a + 1))).length ≤
      (P_rec a + 1) * (2 * qBitMax a + 2) := by
    have h := ArithSubroutines.natListBitEnc_length_le_of_forall (W := qBitMax a)
      (xs := ArithSubroutines.firstKPrimes (P_rec a + 1)) (fun q hq =>
        natEnc_length_mono (by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (P_rec a + 1) hq))
    simpa [hqsLen] using h
  have hPR_le : P_rec a + 1 ≤ prC * (size a) ^ prD := le_trans (by omega) (hPR a)
  have hProdQ : (P_rec a + 1) * (2 * qBitMax a + 2) ≤ 12 * (prC ^ 3 + 1) * (size a) ^ (3 * prD) := by
    have h1 : 2 * qBitMax a + 2 ≤ 6 * (prC ^ 2 + 1) * (size a) ^ (2 * prD) := by
      have hp : 1 ≤ (size a) ^ (2 * prD) := one_le_pow₀ hs1
      have heq : 6 * (prC ^ 2 + 1) * (size a) ^ (2 * prD) =
          6 * (prC ^ 2 * (size a) ^ (2 * prD)) + 6 * (size a) ^ (2 * prD) := by ring
      omega
    have h2 : (P_rec a + 1) * (2 * qBitMax a + 2) ≤
        (prC * (size a) ^ prD) * (6 * (prC ^ 2 + 1) * (size a) ^ (2 * prD)) :=
      Nat.mul_le_mul hPR_le h1
    have h3 : (prC * (size a) ^ prD) * (6 * (prC ^ 2 + 1) * (size a) ^ (2 * prD)) =
        6 * (prC ^ 3 + prC) * (size a) ^ (3 * prD) := by
      calc (prC * (size a) ^ prD) * (6 * (prC ^ 2 + 1) * (size a) ^ (2 * prD))
          = 6 * (prC ^ 3 + prC) * ((size a) ^ prD * (size a) ^ (2 * prD)) := by ring
        _ = 6 * (prC ^ 3 + prC) * (size a) ^ (3 * prD) := by
            rw [← pow_add, show prD + 2 * prD = 3 * prD by omega]
    have hpr3 : prC ≤ prC ^ 3 := by
      cases prC with
      | zero => simp
      | succ k =>
        simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos k) (by omega : 1 ≤ 3)
    have h4 : 6 * (prC ^ 3 + prC) ≤ 12 * (prC ^ 3 + 1) := by omega
    exact le_trans h2 (by rw [h3]; exact Nat.mul_le_mul_right _ h4)
  have hB0_le : B0 (initSt a) ≤ CB * (size a) ^ dB := by
    have hp1 : (size a) ^ inLenD ≤ (size a) ^ dB :=
      Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hp2 : (size a) ^ d_s ≤ (size a) ^ dB :=
      Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hp3 : (size a) ^ (3 * prD) ≤ (size a) ^ dB :=
      Nat.pow_le_pow_right hs1 (le_max_right _ _)
    have hp0 : 1 ≤ (size a) ^ dB := one_le_pow₀ hs1
    have hIn := le_trans (hInLen a) (Nat.mul_le_mul_left inLenC hp1)
    have hAs := Nat.mul_le_mul_left A_s hp2
    have hPQ := le_trans hProdQ (Nat.mul_le_mul_left _ hp3)
    have hnil : (natListBitEnc []).length = 0 := rfl
    have hCB_eq : CB * (size a) ^ dB =
        200 * (inLenC * (size a) ^ dB) + 200 * (A_s * (size a) ^ dB) +
        200 * (prC ^ 3 * (size a) ^ dB) + 2000 * (size a) ^ dB := by
      dsimp only [CB]; ring
    have hPQ_eq : 12 * (prC ^ 3 + 1) * (size a) ^ dB =
        12 * (prC ^ 3 * (size a) ^ dB) + 12 * (size a) ^ dB := by ring
    dsimp only [B0, initSt, resLoopEnc]
    rw [pairBitEnc_length, pairBitEnc_length]
    dsimp only
    rw [hnil, hqsLen]
    have h2m : 2 * (P_rec a + 1) * (2 * qBitMax a + 2) =
        2 * ((P_rec a + 1) * (2 * qBitMax a + 2)) := by ring
    omega
  have hOutLen : (natListBitEnc (finalFn (initSt a))).length ≤ B0 (initSt a) := by
    have h1 : (finalFn (initSt a)).length = P_rec a + 1 := by
      simp [finalFn, initSt, hqsLen]
    have h2 : ∀ r ∈ finalFn (initSt a), (natEnc r).length ≤ qBitMax a := by
      intro r hr
      simp only [finalFn, initSt, List.reverse_nil, List.nil_append, List.mem_map, List.mem_attach,
        true_and, Subtype.exists] at hr
      rcases hr with ⟨q, hq, rfl⟩
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by
        have := (ArithSubroutines.firstKPrimes_prime (P_rec a + 1) hq).two_le; omega))))
        (natEnc_length_mono (by simpa [Nat.add_assoc] using ArithSubroutines.firstKPrimes_le (P_rec a + 1) hq))
    have h3 : (natListBitEnc (finalFn (initSt a))).length ≤ (P_rec a + 1) * (2 * qBitMax a + 2) := by
      simpa [h1] using ArithSubroutines.natListBitEnc_length_le_of_forall h2
    have h2m : 2 * (P_rec a + 1) * (2 * qBitMax a + 2) =
        2 * ((P_rec a + 1) * (2 * qBitMax a + 2)) := by ring
    have hB0_ge : 2 * (P_rec a + 1) * (2 * qBitMax a + 2) ≤ B0 (initSt a) := by
      dsimp only [B0, initSt]; rw [hqsLen]; omega
    omega
  have hB0_pow : (B0 (initSt a)) ^ dst ≤ CB ^ dst * (size a) ^ (dB * dst) := by
    calc (B0 (initSt a)) ^ dst ≤ (CB * (size a) ^ dB) ^ dst := Nat.pow_le_pow_left hB0_le dst
      _ = CB ^ dst * (size a) ^ (dB * dst) := by rw [mul_pow, ← pow_mul]
  have hEB1 : 1 ≤ expBudget c_t A_t d_t (size a) := by unfold expBudget; omega
  have hCB1 : CB ^ dst ≤ (CB + 1) ^ (dst + 1) :=
    le_trans (Nat.pow_le_pow_left (Nat.le_succ CB) dst)
      (Nat.pow_le_pow_right (Nat.succ_pos CB) (Nat.le_succ dst))
  have hCB2 : CB ≤ (CB + 1) ^ (dst + 1) := by
    calc CB ≤ CB + 1 := Nat.le_succ CB
      _ = (CB + 1) ^ 1 := (pow_one _).symm
      _ ≤ (CB + 1) ^ (dst + 1) := Nat.pow_le_pow_right (Nat.succ_pos CB) (Nat.succ_pos dst)
  have hInSL : (resLoopEnc eInst P_rec (initSt a)).length ≤ B0 (initSt a) := by
    dsimp only [B0]; omega
  dsimp only [M_loop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hIter : (initSt a).val.2.1.length + 1 ≤ (prC + 1) * (size a) ^ prD := by
      dsimp only [initSt]; rw [hqsLen]
      have : 1 ≤ (size a) ^ prD := one_le_pow₀ hs1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hStT : stepT (initSt a) ≤
        66 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ (max (dB * dst) dB) *
          expBudget c_t A_t d_t (size a) := by
      have hp1 : (size a) ^ (dB * dst) ≤ (size a) ^ max (dB * dst) dB :=
        Nat.pow_le_pow_right hs1 (le_max_left _ _)
      have hp2 : (size a) ^ dB ≤ (size a) ^ max (dB * dst) dB :=
        Nat.pow_le_pow_right hs1 (le_max_right _ _)
      have hp0 : 1 ≤ (size a) ^ max (dB * dst) dB := one_le_pow₀ hs1
      dsimp only [stepT]
      have h1 : 6 * Cst * (B0 (initSt a)) ^ dst ≤
          6 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB := by
        calc 6 * Cst * (B0 (initSt a)) ^ dst
            ≤ 6 * (Cst + 1) * (CB ^ dst * (size a) ^ (dB * dst)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.le_succ Cst)) hB0_pow
          _ ≤ 6 * (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hCB1 hp1)
          _ = _ := by ring
      have h2 : 20 * B0 (initSt a) + 40 ≤
          60 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB := by
        have hB : B0 (initSt a) ≤ (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB :=
          le_trans hB0_le (Nat.mul_le_mul hCB2 hp2)
        have hX : (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB ≤
            (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos Cst)
        have h1' : 1 ≤ (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos CB)) hp0)
        have h60 : 60 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB =
            60 * ((Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB)) := by ring
        omega
      have h2' := Nat.le_mul_of_pos_right (60 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB) hEB1
      have h1' := Nat.mul_le_mul_right (expBudget c_t A_t d_t (size a)) h1
      have h66 : 66 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
          expBudget c_t A_t d_t (size a) =
          6 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
            expBudget c_t A_t d_t (size a) +
          60 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
            expBudget c_t A_t d_t (size a) := by ring
      calc 6 * Cst * (B0 (initSt a)) ^ dst * expBudget c_t A_t d_t (size a) + 20 * B0 (initSt a) + 40
          = 6 * Cst * (B0 (initSt a)) ^ dst * expBudget c_t A_t d_t (size a) +
              (20 * B0 (initSt a) + 40) := by omega
        _ ≤ 6 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
              expBudget c_t A_t d_t (size a) +
            60 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
              expBudget c_t A_t d_t (size a) := Nat.add_le_add h1' (le_trans h2 h2')
        _ = _ := h66.symm
    have hMul : ((initSt a).val.2.1.length + 1) * stepT (initSt a) ≤
        66 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt *
          expBudget c_t A_t d_t (size a) := by
      calc _ ≤ ((prC + 1) * (size a) ^ prD) *
            (66 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (size a) ^ max (dB * dst) dB *
              expBudget c_t A_t d_t (size a)) := Nat.mul_le_mul hIter hStT
        _ = 66 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) *
            ((size a) ^ max (dB * dst) dB * (size a) ^ prD) *
            expBudget c_t A_t d_t (size a) := by ring
        _ = _ := by rw [← pow_add]
    have hpB : (size a) ^ dB ≤ (size a) ^ D_bt :=
      Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
    have hp0 : 1 ≤ (size a) ^ D_bt := one_le_pow₀ hs1
    have hB_t : B0 (initSt a) ≤ (CB + 1) ^ (dst + 1) * (size a) ^ D_bt :=
      le_trans hB0_le (Nat.mul_le_mul hCB2 hpB)
    have h1 : 1 ≤ (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos CB))) (Nat.succ_pos _)) hp0
    have hSmall : 4 * (resLoopEnc eInst P_rec (initSt a)).length +
        4 * (natListBitEnc (finalFn (initSt a))).length + 14 ≤
        30 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt *
          expBudget c_t A_t d_t (size a) := by
      have h0 : 4 * (resLoopEnc eInst P_rec (initSt a)).length +
          4 * (natListBitEnc (finalFn (initSt a))).length + 14 ≤
          30 * ((Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt) := by
        have hB' : B0 (initSt a) ≤ (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt := by
          calc B0 (initSt a) ≤ (CB + 1) ^ (dst + 1) * (size a) ^ D_bt := hB_t
            _ ≤ ((Cst + 1) * (prC + 1)) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bt) :=
                Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
            _ = _ := by ring
        omega
      have h0' : 30 * ((Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt) =
          30 * (Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt := by ring
      rw [h0'] at h0
      exact le_trans h0 (Nat.le_mul_of_pos_right _ hEB1)
    have hBt_eq : B_t * (size a) ^ D_bt * expBudget c_t A_t d_t (size a) =
        200 * ((Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt *
          expBudget c_t A_t d_t (size a)) +
        2000 * ((size a) ^ D_bt * expBudget c_t A_t d_t (size a)) := by
      dsimp only [B_t]; ring
    have hMul' : ((initSt a).val.2.1.length + 1) * stepT (initSt a) ≤
        66 * ((Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt *
          expBudget c_t A_t d_t (size a)) := by
      simpa only [mul_assoc] using hMul
    have hSmall' : 4 * (resLoopEnc eInst P_rec (initSt a)).length +
        4 * (natListBitEnc (finalFn (initSt a))).length + 14 ≤
        30 * ((Cst + 1) * (CB + 1) ^ (dst + 1) * (prC + 1) * (size a) ^ D_bt *
          expBudget c_t A_t d_t (size a)) := by
      simpa only [mul_assoc] using hSmall
    change 4 * (resLoopEnc eInst P_rec (initSt a)).length +
        ((initSt a).val.2.1.length + 1) * stepT (initSt a) +
        4 * (natListBitEnc (finalFn (initSt a))).length + 14 ≤ _
    omega
  · have hp1 : (size a) ^ (dB * dst) ≤ (size a) ^ D_bs :=
      Nat.pow_le_pow_right hs1 (le_max_left _ _)
    have hp2 : (size a) ^ dB ≤ (size a) ^ D_bs :=
      Nat.pow_le_pow_right hs1 (le_max_right _ _)
    have hp0 : 1 ≤ (size a) ^ D_bs := one_le_pow₀ hs1
    have hB : B0 (initSt a) ≤ (CB + 1) ^ (dst + 1) * (size a) ^ D_bs :=
      le_trans hB0_le (Nat.mul_le_mul hCB2 hp2)
    have hP : (B0 (initSt a)) ^ dst ≤ (CB + 1) ^ (dst + 1) * (size a) ^ D_bs :=
      le_trans hB0_pow (Nat.mul_le_mul hCB1 hp1)
    have hB' : B0 (initSt a) ≤ (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs) :=
      le_trans hB (Nat.le_mul_of_pos_left _ (Nat.succ_pos Cst))
    have hP' : Cst * (B0 (initSt a)) ^ dst ≤ (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs) :=
      Nat.mul_le_mul (Nat.le_succ Cst) hP
    have h1 : 1 ≤ (Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos CB)) hp0)
    have hS : stepS (initSt a) ≤ 6 * ((Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs)) + 20 := by
      dsimp only [stepS]; omega
    have hmax : max (stepS (initSt a)) (max (resLoopEnc eInst P_rec (initSt a)).length
        (natListBitEnc (finalFn (initSt a))).length) ≤
        6 * ((Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs)) + 20 :=
      max_le hS (max_le (by omega) (by omega))
    have hBs_eq : B_s * (size a) ^ D_bs =
        20 * ((Cst + 1) * ((CB + 1) ^ (dst + 1) * (size a) ^ D_bs)) + 200 * (size a) ^ D_bs := by
      dsimp only [B_s]; ring
    change max (stepS (initSt a)) (max (resLoopEnc eInst P_rec (initSt a)).length
        (natListBitEnc (finalFn (initSt a))).length) + 1 +
        (resLoopEnc eInst P_rec (initSt a)).length +
        (natListBitEnc (finalFn (initSt a))).length ≤ _
    omega

end PrimeDirichletTM2.TM2.BTNEngine
