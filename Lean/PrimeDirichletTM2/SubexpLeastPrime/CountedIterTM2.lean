import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersCoreTM2

/-!
# Generic Polynomial Counted-Iteration Combinator (`CountedIterTM2`)

Provides `countedIter`, `countedIterFrom`, `ptmCountedIter` (compiling any `PTM2` step function
iterated `N ≤ cap ctx` times into a single `PTM2` machine), and encoding-length growth helpers for
`RawState` loops.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-- Generic counted iteration: `countedIter step ctx s 0 = s`,
`countedIter step ctx s (k + 1) = step k ctx (countedIter step ctx s k)`. -/
def countedIter {Ctx S : Type} (step : ℕ → Ctx → S → S) (ctx : Ctx) (s : S) : ℕ → S
  | 0 => s
  | k + 1 => step k ctx (countedIter step ctx s k)

/-- Counted iteration starting at arbitrary index `i` for `k` steps. -/
def countedIterFrom {Ctx S : Type} (step : ℕ → Ctx → S → S) (ctx : Ctx) : ℕ → ℕ → S → S
  | _, 0, s => s
  | i, k + 1, s => countedIterFrom step ctx (i + 1) k (step i ctx s)

lemma countedIterFrom_succ_right {Ctx S : Type} (step : ℕ → Ctx → S → S) (ctx : Ctx) :
    ∀ k i s, countedIterFrom step ctx i (k + 1) s = step (i + k) ctx (countedIterFrom step ctx i k s)
  | 0, i, s => by simp [countedIterFrom]
  | k + 1, i, s => by
    change countedIterFrom step ctx (i + 1) (k + 1) (step i ctx s) =
      step (i + (k + 1)) ctx (countedIterFrom step ctx (i + 1) k (step i ctx s))
    rw [countedIterFrom_succ_right step ctx k (i + 1) (step i ctx s)]
    congr 1; omega

lemma countedIterFrom_zero {Ctx S : Type} (step : ℕ → Ctx → S → S) (ctx : Ctx) (s : S) :
    ∀ N, countedIterFrom step ctx 0 N s = countedIter step ctx s N
  | 0 => rfl
  | N + 1 => by
    rw [countedIterFrom_succ_right, Nat.zero_add, countedIterFrom_zero, countedIter]

private lemma countedIterFrom_len_le {Ctx S : Type} (eS : S → List Bool)
    (step : ℕ → Ctx → S → S) (ctx : Ctx) (s0 : S) (i0 cap B : ℕ)
    (hGrow : ∀ k, i0 + k < cap →
      (eS (step (i0 + k) ctx (countedIterFrom step ctx i0 k s0))).length ≤
        (eS (countedIterFrom step ctx i0 k s0)).length + B) :
    ∀ k, i0 + k ≤ cap → (eS (countedIterFrom step ctx i0 k s0)).length ≤ (eS s0).length + k * B
  | 0, _ => by simp [countedIterFrom]
  | k + 1, hk => by
    have ih := countedIterFrom_len_le eS step ctx s0 i0 cap B hGrow k (by omega)
    have hs := hGrow k (by omega)
    rw [countedIterFrom_succ_right, Nat.add_mul, one_mul]; omega

/-- Universal polynomial counted-iteration builder: compiles any `PTM2` step function `step i ctx s`
iterated `N` times (for `N ≤ cap ctx`) into a single `PTM2` machine. -/
noncomputable def ptmCountedIter {Ctx S : Type} (eCtx : Ctx → List Bool) (eS : S → List Bool)
    (step : ℕ → Ctx → S → S) (cap : Ctx → ℕ)
    (mStep : PTM2 (pairBitEnc natEnc (pairBitEnc eCtx eS)) eS (fun p => step p.1 p.2.1 p.2.2))
    (mCap : PTM2 eCtx natEnc cap)
    (hCapPoly : ∃ Cc dc, ∀ ctx, cap ctx + 1 ≤ Cc * ((eCtx ctx).length + 1) ^ dc)
    (hGrow : ∃ Cg dg, ∀ ctx s0 i0 k, i0 + k < cap ctx →
      (eS (step (i0 + k) ctx (countedIterFrom step ctx i0 k s0))).length ≤
        (eS (countedIterFrom step ctx i0 k s0)).length + Cg * ((eCtx ctx).length + (eS s0).length + 1) ^ dg) :
    PTM2 (pairBitEnc natEnc (pairBitEnc eCtx eS)) eS
      (fun p => if p.1 ≤ cap p.2.1 then countedIter step p.2.1 p.2.2 p.1 else p.2.2) := by
  let inE := pairBitEnc natEnc (pairBitEnc eCtx eS)
  let stE := pairBitEnc natEnc inE
  let mI := PTM2.fst natEnc inE
  let mRest := PTM2.snd natEnc inE
  let mN := mRest.comp (PTM2.fst natEnc (pairBitEnc eCtx eS))
  let mCS := mRest.comp (PTM2.snd natEnc (pairBitEnc eCtx eS))
  let mCtx := mCS.comp (PTM2.fst eCtx eS)
  let mS := mCS.comp (PTM2.snd eCtx eS)
  let mDone := (((mN.pair mI).comp PTM2.natLe).pair (((mCtx.comp mCap).pair mN).comp PTM2.natLt)).comp PTM2.boolOr
  let mS' := (mI.pair mCS).comp mStep
  let mNext := ((mI.comp (PTM2.addConst 1)).pair (mN.pair (mCtx.pair mS'))).comp (PTM2.inl stE eS)
  let mLoopStep := mDone.cond (mS.comp (PTM2.inr stE eS)) mNext
  let mLoop : PTM2 stE eS
      (fun q : ℕ × (ℕ × (Ctx × S)) =>
        if q.1 ≤ q.2.1 ∧ q.2.1 ≤ cap q.2.2.1 then
          countedIterFrom step q.2.2.1 q.1 (q.2.1 - q.1) q.2.2.2
        else q.2.2.2) :=
    PTM2.loop
      (fun q : ℕ × (ℕ × (Ctx × S)) =>
        if q.1 ≤ q.2.1 ∧ q.2.1 ≤ cap q.2.2.1 then
          countedIterFrom step q.2.2.1 q.1 (q.2.1 - q.1) q.2.2.2
        else q.2.2.2)
      mLoopStep
      (fun q0 q => q.2.1 = q0.2.1 ∧ q.2.2.1 = q0.2.2.1 ∧
        ((q0.1 ≤ q.1 ∧ q.1 ≤ q0.2.1 ∧ q0.2.1 ≤ cap q0.2.2.1 ∧
          q.2.2.2 = countedIterFrom step q0.2.2.1 q0.1 (q.1 - q0.1) q0.2.2.2) ∨
         q = q0))
      (fun _ q => if q.1 ≤ q.2.1 ∧ q.2.1 ≤ cap q.2.2.1 then q.2.1 - q.1 else 0)
      (fun _ => ⟨rfl, rfl, Or.inr rfl⟩)
      (fun q0 q ⟨hN, hCtx, hst⟩ => by
        by_cases hstop : q.2.1 ≤ q.1 ∨ cap q.2.2.1 < q.2.1
        · have hd : (decide (q.2.1 ≤ q.1) || decide (cap q.2.2.1 < q.2.1)) = true := by
            rcases hstop with h | h <;> simp [h]
          simp only [hd, ↓reduceIte]
          rcases hst with ⟨h0le, hqle, hcap, hs⟩ | rfl
          · rcases hstop with hge | hgt
            · have heq : q.1 = q0.2.1 := by omega
              rw [ite_eq_left ⟨by omega, hcap⟩, hs, heq]
            · rw [hN, hCtx] at hgt; omega
          · by_cases hok : q.1 ≤ q.2.1 ∧ q.2.1 ≤ cap q.2.2.1
            · rcases hstop with hge | hgt
              · have hsub : q.2.1 - q.1 = 0 := by omega
                rw [ite_eq_left hok, hsub]; rfl
              · omega
            · rw [ite_eq_right hok]
        · have hlt : q.1 < q.2.1 := by omega
          have hcap : q.2.1 ≤ cap q.2.2.1 := by omega
          have hd : (decide (q.2.1 ≤ q.1) || decide (cap q.2.2.1 < q.2.1)) = false := by
            simp [show ¬ (q.2.1 ≤ q.1) by omega, show ¬ (cap q.2.2.1 < q.2.1) by omega]
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hN, hCtx, Or.inl ?_⟩, ?_⟩
          · rcases hst with ⟨h0le, hqle, hcap0, hs⟩ | rfl
            · refine ⟨by omega, by omega, hcap0, ?_⟩
              have hsub : q.1 + 1 - q0.1 = (q.1 - q0.1) + 1 := by omega
              rw [hsub, countedIterFrom_succ_right, ← hs, ← hCtx]
              have hk : q0.1 + (q.1 - q0.1) = q.1 := by omega
              rw [hk]
            · refine ⟨Nat.le_succ _, by omega, hcap, ?_⟩
              have hsub : q.1 + 1 - q.1 = 1 := by omega
              rw [hsub]; rfl
          · rw [ite_eq_left ⟨by omega, hcap⟩, ite_eq_left ⟨by omega, hcap⟩]; omega)
      (by
        rcases hCapPoly with ⟨Cc, dc, hCc⟩
        refine ⟨Cc + 1, dc, fun q0 => ?_⟩
        set L := (stE q0).length + 1
        have hL1 : 1 ≤ L := Nat.succ_pos _
        have hCtxL : (eCtx q0.2.2.1).length + 1 ≤ L := by
          simp only [L, stE, inE, pairBitEnc_length]; omega
        have hpow : ((eCtx q0.2.2.1).length + 1) ^ dc ≤ L ^ dc := Nat.pow_le_pow_left hCtxL dc
        have hcap := hCc q0.2.2.1
        have hpow1 : 1 ≤ L ^ dc := Nat.one_le_pow dc L hL1
        have hmul : Cc * ((eCtx q0.2.2.1).length + 1) ^ dc ≤ Cc * L ^ dc := Nat.mul_le_mul_left Cc hpow
        split_ifs with h
        · have h1 : q0.2.1 - q0.1 ≤ cap q0.2.2.1 := by omega
          have h2 : Cc * L ^ dc ≤ (Cc + 1) * L ^ dc := Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega
        · exact le_trans hpow1 (Nat.le_mul_of_pos_left _ (by omega)))
      (by
        rcases hCapPoly with ⟨Cc, dc, hCc⟩
        rcases hGrow with ⟨Cg, dg, hCg⟩
        refine ⟨8 + 2 * Cc * Cg, dc + dg + 1, fun q0 q ⟨hN, hCtx, hst⟩ => ?_⟩
        set L := (stE q0).length + 1
        have hL1 : 1 ≤ L := Nat.succ_pos _
        have hLpow : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
        have hL_le : L ≤ L ^ (dc + dg + 1) := by
          simpa using hLpow 1 (dc + dg + 1) (by omega)
        have hparts : (natEnc q0.1).length + (natEnc q0.2.1).length +
            (eCtx q0.2.2.1).length + (eS q0.2.2.2).length + 1 ≤ L := by
          simp only [L, stE, inE, pairBitEnc_length]; omega
        rcases hst with ⟨h0le, hqle, hcap0, hs⟩ | rfl
        · have hCtxS : (eCtx q0.2.2.1).length + (eS q0.2.2.2).length + 1 ≤ L := by omega
          have hB := fun k hk => hCg q0.2.2.1 q0.2.2.2 q0.1 k hk
          have hlenS := countedIterFrom_len_le eS step q0.2.2.1 q0.2.2.2 q0.1 (cap q0.2.2.1)
            (Cg * ((eCtx q0.2.2.1).length + (eS q0.2.2.2).length + 1) ^ dg) hB (q.1 - q0.1) (by omega)
          rw [← hs] at hlenS
          have hq1_len : (natEnc q.1).length ≤ (natEnc q0.2.1).length := natEnc_length_mono hqle
          have hcap_le : cap q0.2.2.1 ≤ Cc * L ^ dc := by
            have h1 := hCc q0.2.2.1
            have h2 := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (show (eCtx q0.2.2.1).length + 1 ≤ L by omega) dc)
            omega
          have hstep_le : Cg * ((eCtx q0.2.2.1).length + (eS q0.2.2.2).length + 1) ^ dg ≤ Cg * L ^ dg :=
            Nat.mul_le_mul_left Cg (Nat.pow_le_pow_left hCtxS dg)
          have hprod : (q.1 - q0.1) * (Cg * ((eCtx q0.2.2.1).length + (eS q0.2.2.2).length + 1) ^ dg) ≤
              (Cc * L ^ dc) * (Cg * L ^ dg) :=
            Nat.mul_le_mul (by omega) hstep_le
          have hpow_mul : L ^ dc * L ^ dg = L ^ (dc + dg) := (Nat.pow_add L dc dg).symm
          have hpow_le : L ^ (dc + dg) ≤ L ^ (dc + dg + 1) := hLpow (dc + dg) (dc + dg + 1) (by omega)
          have hprod2 : (Cc * L ^ dc) * (Cg * L ^ dg) ≤ Cc * Cg * L ^ (dc + dg + 1) := by
            calc (Cc * L ^ dc) * (Cg * L ^ dg)
                = Cc * Cg * (L ^ dc * L ^ dg) := by ring
              _ = Cc * Cg * L ^ (dc + dg) := by rw [hpow_mul]
              _ ≤ Cc * Cg * L ^ (dc + dg + 1) := Nat.mul_le_mul_left (Cc * Cg) hpow_le
          have hst_len : (stE q).length + 1 ≤
              2 * (natEnc q.1).length + 4 * (natEnc q0.2.1).length +
                4 * (eCtx q0.2.2.1).length + (eS q.2.2.2).length + 8 := by
            simp only [stE, inE, pairBitEnc_length, hN, hCtx]; omega
          have hrhs : (8 + 2 * Cc * Cg) * L ^ (dc + dg + 1) =
              8 * L ^ (dc + dg + 1) + 2 * (Cc * Cg * L ^ (dc + dg + 1)) := by ring
          omega
        · have : L ≤ (8 + 2 * Cc * Cg) * L ^ (dc + dg + 1) :=
            le_trans hL_le (Nat.le_mul_of_pos_left _ (by omega))
          exact this)
  exact (((PTM2.const inE natEnc 0).pair (PTM2.id inE)).comp mLoop).weaken (fun p => by
    dsimp only; by_cases h : p.1 ≤ cap p.2.1 <;> simp [h, countedIterFrom_zero])
attribute [irreducible] ptmCountedIter

/-! ## Encoding-Length Growth Helpers for `RawState` Loops -/

lemma rawGateListEnc_append_len (gs1 gs2 : List RawGate) :
    (rawGateListEnc (gs1 ++ gs2)).length ≤ (rawGateListEnc gs1).length + (rawGateListEnc gs2).length := by
  induction gs1 with
  | nil => simp [rawGateListEnc, listBitEnc]
  | cons g gs ih =>
    simp only [List.cons_append, rawGateListEnc, listBitEnc_cons_len] at ih ⊢
    omega

lemma rawStateEnc_extend_len (n1 n2 : ℕ) (gs1 gs2 : List RawGate) :
    (rawStateEnc (n2, gs1 ++ gs2)).length ≤
      (rawStateEnc (n1, gs1)).length + 2 * (natEnc n2).length + (rawGateListEnc gs2).length := by
  have happ := rawGateListEnc_append_len gs1 gs2
  simp only [rawStateEnc, pairBitEnc_length]
  omega

lemma natListBitEnc_len_bound (ws : List ℕ) (B : ℕ) (hw : ∀ w ∈ ws, w ≤ B) :
    (natListBitEnc ws).length ≤ ws.length * (2 * (natEnc B).length + 2) + 1 := by
  induction ws with
  | nil => simp [natListBitEnc, listBitEnc]
  | cons w ws ih =>
    have hw0 : (natEnc w).length ≤ (natEnc B).length := natEnc_length_mono (hw w (by simp))
    have hws := ih (fun u hu => hw u (by simp [hu]))
    simp only [natListBitEnc, listBitEnc_cons_len, List.length_cons, Nat.add_mul, one_mul] at hws ⊢
    omega

lemma rawGateEnc_len_bound (g : RawGate) (B : ℕ)
    (htag : g.1.1 ≤ B) (hpar : ∀ x ∈ g.1.2, x ≤ B) (hw : ∀ w ∈ g.2, w ≤ B) :
    (rawGateEnc g).length ≤ (2 * g.1.2.length + g.2.length + 4) * (2 * (natEnc B).length + 2) + 8 := by
  have hlt : (natEnc g.1.1).length ≤ (natEnc B).length := natEnc_length_mono htag
  have hlp := natListBitEnc_len_bound g.1.2 B hpar
  have hlw := natListBitEnc_len_bound g.2 B hw
  simp only [rawGateEnc, pairBitEnc_length]
  have hmul : (2 * g.1.2.length + g.2.length + 4) * (2 * (natEnc B).length + 2) =
      2 * (g.1.2.length * (2 * (natEnc B).length + 2)) + g.2.length * (2 * (natEnc B).length + 2) +
        8 * (natEnc B).length + 8 := by ring
  omega

lemma rawGateListEnc_uniform_bound (gs : List RawGate) (Pmax Wmax B : ℕ)
    (hP : ∀ g ∈ gs, g.1.2.length ≤ Pmax) (hW : ∀ g ∈ gs, g.2.length ≤ Wmax)
    (hB : ∀ g ∈ gs, g.1.1 ≤ B ∧ (∀ x ∈ g.1.2, x ≤ B) ∧ (∀ w ∈ g.2, w ≤ B)) :
    (rawGateListEnc gs).length ≤
      gs.length * (2 * ((2 * Pmax + Wmax + 4) * (2 * (natEnc B).length + 2) + 8) + 2) + 1 := by
  induction gs with
  | nil => simp [rawGateListEnc, listBitEnc]
  | cons g gs ih =>
    have hgP := hP g (by simp)
    have hgW := hW g (by simp)
    have hgB := hB g (by simp)
    have hge := rawGateEnc_len_bound g B hgB.1 hgB.2.1 hgB.2.2
    have hmul : (2 * g.1.2.length + g.2.length + 4) * (2 * (natEnc B).length + 2) ≤
        (2 * Pmax + Wmax + 4) * (2 * (natEnc B).length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have htail := ih (fun g' hg' => hP g' (by simp [hg'])) (fun g' hg' => hW g' (by simp [hg']))
      (fun g' hg' => hB g' (by simp [hg']))
    simp only [rawGateListEnc, listBitEnc_cons_len, List.length_cons] at htail ⊢
    rw [Nat.add_mul, one_mul]; omega

end PrimeDirichletTM2.TM2.SubexpLeastPrime
