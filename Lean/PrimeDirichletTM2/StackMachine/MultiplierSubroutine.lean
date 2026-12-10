import PrimeDirichletTM2.StackMachine.MachineEmbedding
import PrimeDirichletTM2.Model.MultiplicationInterface

/-!
# Clean Fast-Multiplication Subroutine (`fastMulProg`)

Wraps any black-box `M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p => p.1 * p.2)`
(from `PrimeDirichletTM2.Model.MulInTime κ`, e.g., `platypii`'s sub-`n log n` multiplier) as a clean,
frame-preserving `StackProg` subroutine `fastMulProg` operating on host stacks `kA, kB, kTmp, kOut`
equipped with `Bool` alphabet equivalences `eA, eB, eTmp, eOut`:
- Reads `kA = (encode a).map eA.symm`, `kB = (encode b).map eB.symm`,
- Consumes `kA`, `kB` to `[]`, restores `kTmp = []` and ALL embedded `M.tm` stacks to `[]`,
- Writes `kOut = (encode (a * b)).map eOut.symm`,
- Runs in `≤ 2 * M.time n + 4 * n + 4 * m + 16` steps, call depth `0`,
- Peak working space `≤ hostWS + M.time n * maxPushCount M.tm`!

Also exports `tm2ComputableInTime_to_timeSpace`, upgrading any `TM2ComputableInTime` to a
`TM2ComputableInTimeSpace` with `space n = n + time n * maxPushCount M.tm`.
-/

open Turing Computability PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

section FastMulProg

variable {K : Type} {Γ : K → Type} {σ P : Type} [DecidableEq K] [Fintype K]

/-- Lift a host `Slot σ α` to the extended register `σ × Option sub.Λ × sub.σ` and transport along
an equivalence `e : β ≃ α`. -/
def Slot.liftEquiv {sub : FinTM2} {α β : Type} (sl : Slot σ α) (e : β ≃ α) :
    Slot (σ × Option sub.Λ × sub.σ) β where
  get v := (sl.get v.1).map e.symm
  set v o := (sl.set v.1 (o.map e), v.2)
  get_set v o := by
    simp [sl.get_set, Option.map_map, Function.comp_def]
  set_set v x y := by
    simp [sl.set_set]

/-- Empty submachine stack map (`fun _ => []`). -/
def emptySubStk (sub : FinTM2) : ∀ k : sub.K, List (sub.Γ k) := fun _ => []

lemma totalSubSpace_empty (sub : FinTM2) : totalSubSpace sub (emptySubStk sub) = 0 := by
  let _ := sub.kFin
  simp [totalSubSpace, emptySubStk]

/-- 7-stage clean fast-multiplication `StackProg` subroutine using any black-box multiplier `M`. -/
noncomputable def fastMulProg
    (M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2))
    (kA kB kTmp kOut : K)
    (eA : Γ kA ≃ Bool) (eB : Γ kB ≃ Bool) (eTmp : Γ kTmp ≃ Bool) (eOut : Γ kOut ≃ Bool)
    (slBool : Slot σ Bool) :
    Prog P (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
  letI : Inhabited (Sum.elim Γ M.tm.Γ (.inl kTmp)) := ⟨eTmp.symm false⟩
  letI : Inhabited (Sum.elim Γ M.tm.Γ (.inl kOut)) := ⟨eOut.symm false⟩
  letI : Inhabited (Sum.elim Γ M.tm.Γ (.inr M.tm.k₀)) := ⟨M.inputAlphabet.symm (.inl false)⟩
  let slA : Slot (σ × Option M.tm.Λ × M.tm.σ) (Sum.elim Γ M.tm.Γ (.inl kA)) :=
    slBool.liftEquiv eA
  let slB : Slot (σ × Option M.tm.Λ × M.tm.σ) (Sum.elim Γ M.tm.Γ (.inl kB)) :=
    slBool.liftEquiv eB
  let slTmp : Slot (σ × Option M.tm.Λ × M.tm.σ) (Sum.elim Γ M.tm.Γ (.inl kTmp)) :=
    slBool.liftEquiv eTmp
  let slOutSub : Slot (σ × Option M.tm.Λ × M.tm.σ) (Sum.elim Γ M.tm.Γ (.inr M.tm.k₁)) :=
    slBool.liftEquiv M.outputAlphabet
  .seq (transferMapStackProg (.inl kB) (.inl kTmp) (fun x => eTmp.symm (eB x)) slB)
  (.seq (transferMapStackProg (.inl kTmp) (.inr M.tm.k₀)
          (fun x => M.inputAlphabet.symm (.inr (eTmp x))) slTmp)
  (.seq (transferMapStackProg (.inl kA) (.inl kTmp) (fun x => eTmp.symm (eA x)) slA)
  (.seq (transferMapStackProg (.inl kTmp) (.inr M.tm.k₀)
          (fun x => M.inputAlphabet.symm (.inl (eTmp x))) slTmp)
  (.seq (runSubProg M.tm)
  (.seq (transferMapStackProg (.inr M.tm.k₁) (.inl kTmp)
          (fun x => eTmp.symm (M.outputAlphabet x)) slOutSub)
  (transferMapStackProg (.inl kTmp) (.inl kOut) (fun x => eOut.symm (eTmp x)) slTmp))))))

private lemma runsWithin_congr_end {K' : Type} {Γ' : K' → Type} {σ' P' : Type}
    [DecidableEq K'] [Fintype K']
    {k₀ k₁ : K'} {body : P' → Prog P' Γ' σ'} {p : Prog P' Γ' σ'}
    {s u u' : Store Γ' σ'} {T D S : ℕ}
    (h : RunsWithin k₀ k₁ body p s T D S u) (hu : u = u') :
    RunsWithin k₀ k₁ body p s T D S u' := hu ▸ h

/-- **Clean Fast-Multiplication Subroutine Specification (`fastMulProg_spec`):**
If `kA, kB, kTmp, kOut` are pairwise distinct working stacks (`≠ k₀, k₁`) with
`kA = (encode a).map eA.symm`, `kB = (encode b).map eB.symm`, `kTmp = []`, `kOut = []`,
and all embedded `M.tm` stacks empty, then `fastMulProg` computes
`kOut = (encode (a * b)).map eOut.symm` while restoring `kA = kB = kTmp = []` and ALL
embedded `M.tm` stacks to `[]`, leaving every other host stack completely untouched, in
`≤ 2 * M.time n + 4 * n + 4 * m + 16` steps, call depth `0`, and peak working space
`≤ hostWS + M.time n * maxPushCount M.tm`! -/
theorem fastMulProg_spec
    (M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2))
    (k₀ k₁ kA kB kTmp kOut : K)
    (hA0 : kA ≠ k₀) (hA1 : kA ≠ k₁)
    (hB0 : kB ≠ k₀) (hB1 : kB ≠ k₁)
    (hTmp0 : kTmp ≠ k₀) (hTmp1 : kTmp ≠ k₁)
    (hAB : kA ≠ kB) (hATmp : kA ≠ kTmp) (hBTmp : kB ≠ kTmp)
    (hTmpOut : kTmp ≠ kOut) (hAOut : kA ≠ kOut) (hBOut : kB ≠ kOut)
    (eA : Γ kA ≃ Bool) (eB : Γ kB ≃ Bool) (eTmp : Γ kTmp ≃ Bool) (eOut : Γ kOut ≃ Bool)
    (slBool : Slot σ Bool)
    (body : P → Prog P (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ))
    (hv : σ) (hl₀ : Option M.tm.Λ) (sv₀ : M.tm.σ)
    (hstk : ∀ k : K, List (Γ k))
    (a b : ℕ)
    (hkA : hstk kA = (encodingNatBool.encode a).map eA.symm)
    (hkB : hstk kB = (encodingNatBool.encode b).map eB.symm)
    (hkTmp : hstk kTmp = [])
    (hkOut : hstk kOut = []) :
    letI := M.tm.kDecidableEq
    letI := M.tm.kFin
    let n := (pairEnc (a, b)).length
    let m := (encodingNatBool.encode (a * b)).length
    RunsWithin (.inl k₀) (.inl k₁) body
      (fastMulProg M kA kB kTmp kOut eA eB eTmp eOut slBool)
      ⟨(hv, hl₀, sv₀), combineStk M.tm hstk (emptySubStk M.tm)⟩
      (2 * M.time n + 4 * n + 4 * m + 16) 0
      (storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ) + M.time n * maxPushCount M.tm)
      ⟨(slBool.set hv none, none, M.tm.initialState),
        combineStk M.tm
          (Function.update
            (Function.update
              (Function.update hstk kB []) kA [])
            kOut ((encodingNatBool.encode (a * b)).map eOut.symm))
          (emptySubStk M.tm)⟩ := by
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ : Inhabited (Sum.elim Γ M.tm.Γ (.inl kTmp)) := ⟨eTmp.symm false⟩
  let _ : Inhabited (Sum.elim Γ M.tm.Γ (.inl kOut)) := ⟨eOut.symm false⟩
  let _ : Inhabited (Sum.elim Γ M.tm.Γ (.inr M.tm.k₀)) := ⟨M.inputAlphabet.symm (.inl false)⟩
  set ea := encodingNatBool.encode a
  set eb := encodingNatBool.encode b
  set eab := encodingNatBool.encode (a * b)
  set n := (pairEnc (a, b)).length
  set m := eab.length
  set hostWS := storeWorkSpace k₀ k₁ (⟨hv, hstk⟩ : Store Γ σ)
  set S := hostWS + M.time n * maxPushCount M.tm
  have hn_eq : n = ea.length + eb.length := by
    simp [n, pairEnc, encodingProd, ea, eb]
  let s0 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(hv, hl₀, sv₀), combineStk M.tm hstk (emptySubStk M.tm)⟩
  have hws0 : storeWorkSpace (.inl k₀) (.inl k₁) s0 = hostWS := by
    rw [storeWorkSpace_combine, totalSubSpace_empty, add_zero]
  -- Stage 1: kB -> kTmp
  let hstk1 : ∀ k : K, List (Γ k) :=
    Function.update (Function.update hstk kB []) kTmp (eb.reverse.map eTmp.symm)
  let s1 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, hl₀, sv₀), combineStk M.tm hstk1 (emptySubStk M.tm)⟩
  have r1 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inl kB) (.inl kTmp) (fun x => eTmp.symm (eB x)) (slBool.liftEquiv eB))
      s0 (2 * eb.length + 2) 0 hostWS s1 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inl kB) (.inl kTmp) (fun h => hBTmp (Sum.inl.inj h))
      (fun x => eTmp.symm (eB x)) (slBool.liftEquiv eB) s0
    have hcond : ((Sum.inl kB : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inl kB : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨fun h => hB0 (Sum.inl.inj h), fun h => hB1 (Sum.inl.inj h)⟩
    have hlen : (s0.stk (.inl kB)).length = eb.length := by
      change (hstk kB).length = _; rw [hkB, List.length_map]
    simp only [hcond, ↓reduceIte, add_zero, hws0, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j
    rcases j with j | j
    · by_cases hjTmp : j = kTmp
      · subst j
        simp [s0, hstk1, combineStk, Function.update, hkB, hkTmp, List.map_map, Function.comp_def,
          List.map_reverse]
        exact List.append_nil _
      · by_cases hjB : j = kB
        · subst j
          simp [hstk1, combineStk, Function.update, hjTmp]
        · simp [s0, hstk1, combineStk, Function.update, hjTmp, hjB]
    · simp [s0, combineStk, Function.update]
  have hws1 : storeWorkSpace (.inl k₀) (.inl k₁) s1 ≤ hostWS := r1.end_le_space
  -- Stage 2: kTmp -> M.tm.k₀ (Sum.inr)
  let hstk2 : ∀ k : K, List (Γ k) := Function.update hstk kB []
  let ustk2 : ∀ k : M.tm.K, List (M.tm.Γ k) :=
    Function.update (emptySubStk M.tm) M.tm.k₀ ((eb.map Sum.inr).map M.inputAlphabet.symm)
  let s2 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, hl₀, sv₀), combineStk M.tm hstk2 ustk2⟩
  have r2 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inl kTmp) (.inr M.tm.k₀)
        (fun x => M.inputAlphabet.symm (.inr (eTmp x))) (slBool.liftEquiv eTmp))
      s1 (2 * eb.length + 2) 0 hostWS s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inl kTmp) (.inr M.tm.k₀) Sum.inl_ne_inr
      (fun x => M.inputAlphabet.symm (.inr (eTmp x))) (slBool.liftEquiv eTmp) s1
    have hcond : ((Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inr M.tm.k₀ : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inr M.tm.k₀ : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨fun h => hTmp0 (Sum.inl.inj h), fun h => hTmp1 (Sum.inl.inj h)⟩
    have hlen : (s1.stk (.inl kTmp)).length = eb.length := by
      change (hstk1 kTmp).length = _; simp [hstk1]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1) ((Store.mk.injEq ..).mpr ⟨?_, ?_⟩)
    · change (slBool.set (slBool.set hv none) none, hl₀, sv₀) = _
      rw [slBool.set_set]
    · funext j
      rcases j with j | j
      · by_cases hjTmp : j = kTmp
        · subst j
          simp [hstk2, combineStk, Function.update, Ne.symm hBTmp, hkTmp]
        · simp [s1, hstk1, hstk2, combineStk, Function.update, hjTmp]
      · by_cases hjk : j = M.tm.k₀
        · subst j
          simp [s1, hstk1, ustk2, combineStk, Function.update, emptySubStk, List.map_map,
            Function.comp_def, ← List.map_reverse]
          exact List.append_nil _
        · simp [s1, ustk2, combineStk, Function.update, hjk]
  have hws2 : storeWorkSpace (.inl k₀) (.inl k₁) s2 ≤ hostWS := r2.end_le_space
  -- Stage 3: kA -> kTmp
  let hstk3 : ∀ k : K, List (Γ k) :=
    Function.update (Function.update hstk2 kA []) kTmp (ea.reverse.map eTmp.symm)
  let s3 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, hl₀, sv₀), combineStk M.tm hstk3 ustk2⟩
  have r3 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inl kA) (.inl kTmp) (fun x => eTmp.symm (eA x)) (slBool.liftEquiv eA))
      s2 (2 * ea.length + 2) 0 hostWS s3 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inl kA) (.inl kTmp) (fun h => hATmp (Sum.inl.inj h))
      (fun x => eTmp.symm (eA x)) (slBool.liftEquiv eA) s2
    have hcond : ((Sum.inl kA : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inl kA : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨fun h => hA0 (Sum.inl.inj h), fun h => hA1 (Sum.inl.inj h)⟩
    have hlen : (s2.stk (.inl kA)).length = ea.length := by
      change (hstk2 kA).length = _
      simp [hstk2, Function.update_of_ne hAB, hkA]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws2) ((Store.mk.injEq ..).mpr ⟨?_, ?_⟩)
    · change (slBool.set (slBool.set hv none) none, hl₀, sv₀) = _
      rw [slBool.set_set]
    · funext j
      rcases j with j | j
      · by_cases hjTmp : j = kTmp
        · subst j
          simp [s2, hstk2, hstk3, combineStk, Function.update, hAB, Ne.symm hBTmp, hkA, hkTmp,
            List.map_map, Function.comp_def, List.map_reverse]
          exact List.append_nil _
        · by_cases hjA : j = kA
          · subst j
            simp [hstk3, combineStk, Function.update, hjTmp]
          · simp [s2, hstk3, combineStk, Function.update, hjTmp, hjA]
      · simp [s2, combineStk, Function.update]
  have hws3 : storeWorkSpace (.inl k₀) (.inl k₁) s3 ≤ hostWS := r3.end_le_space
  -- Stage 4: kTmp -> M.tm.k₀ (Sum.inl)
  let hstk4 : ∀ k : K, List (Γ k) := Function.update hstk2 kA []
  set encIn : List (M.tm.Γ M.tm.k₀) := (pairEnc (a, b)).map M.inputAlphabet.invFun
  let s4 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, hl₀, sv₀), combineStk M.tm hstk4 (initList M.tm encIn).stk⟩
  have r4 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inl kTmp) (.inr M.tm.k₀)
        (fun x => M.inputAlphabet.symm (.inl (eTmp x))) (slBool.liftEquiv eTmp))
      s3 (2 * ea.length + 2) 0 hostWS s4 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inl kTmp) (.inr M.tm.k₀) Sum.inl_ne_inr
      (fun x => M.inputAlphabet.symm (.inl (eTmp x))) (slBool.liftEquiv eTmp) s3
    have hcond : ((Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inr M.tm.k₀ : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inr M.tm.k₀ : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨fun h => hTmp0 (Sum.inl.inj h), fun h => hTmp1 (Sum.inl.inj h)⟩
    have hlen : (s3.stk (.inl kTmp)).length = ea.length := by
      change (hstk3 kTmp).length = _; simp [hstk3]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws3) ((Store.mk.injEq ..).mpr ⟨?_, ?_⟩)
    · change (slBool.set (slBool.set hv none) none, hl₀, sv₀) = _
      rw [slBool.set_set]
    · funext j
      rcases j with j | j
      · by_cases hjTmp : j = kTmp
        · subst j
          simp [hstk4, hstk2, combineStk, Function.update, Ne.symm hATmp, Ne.symm hBTmp, hkTmp]
        · simp [s3, hstk3, hstk4, combineStk, Function.update, hjTmp]
      · by_cases hjk : j = M.tm.k₀
        · subst j
          simp [s3, hstk3, ustk2, combineStk, Function.update, initList, encIn, pairEnc,
            encodingProd, ea, eb, List.map_append, List.map_map, Function.comp_def,
            ← List.map_reverse, Equiv.invFun_as_coe]
          rfl
        · simp [s3, ustk2, combineStk, Function.update, emptySubStk, initList, hjk]
  have hws4 : storeWorkSpace (.inl k₀) (.inl k₁) s4 ≤ hostWS := r4.end_le_space
  have hws4_split :
      storeWorkSpace k₀ k₁ (⟨slBool.set hv none, hstk4⟩ : Store Γ σ) + encIn.length ≤ hostWS := by
    have h := storeWorkSpace_combine (Γ := Γ) (σ := σ) M.tm k₀ k₁
      (slBool.set hv none, hl₀, sv₀) hstk4 (initList M.tm encIn).stk
    rw [totalSubSpace_initList] at h
    dsimp only at h
    have hs4eq : storeWorkSpace (.inl k₀) (.inl k₁) s4 =
        storeWorkSpace k₀ k₁ (⟨slBool.set hv none, hstk4⟩ : Store Γ σ) + encIn.length := h
    omega
  -- Stage 5: runSubProg M.tm
  set encOut : List (M.tm.Γ M.tm.k₁) := eab.map M.outputAlphabet.invFun
  have r5 : RunsWithin (.inl k₀) (.inl k₁) body (runSubProg M.tm) s4 (2 * M.time n + 2) 0 S
      ⟨(slBool.set hv none, none, M.tm.initialState),
        combineStk M.tm hstk4 (haltList M.tm encOut).stk⟩ :=
    (runSubProg_spec (Γ := Γ) (σ := σ) M.tm k₀ k₁ body
      (slBool.set hv none) hl₀ sv₀ hstk4 (M.outputsFun (a, b))).mono
      le_rfl le_rfl (by dsimp only [n, S, encIn] at hws4_split ⊢; omega)
  let s5 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, none, M.tm.initialState), combineStk M.tm hstk4 (haltList M.tm encOut).stk⟩
  have hws5 : storeWorkSpace (.inl k₀) (.inl k₁) s5 ≤ S := r5.end_le_space
  -- Stage 6: M.tm.k₁ -> kTmp (clears all M.tm stacks!)
  let hstk6 : ∀ k : K, List (Γ k) :=
    Function.update hstk4 kTmp (eab.reverse.map eTmp.symm)
  let s6 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, none, M.tm.initialState), combineStk M.tm hstk6 (emptySubStk M.tm)⟩
  have r6 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inr M.tm.k₁) (.inl kTmp)
        (fun x => eTmp.symm (M.outputAlphabet x)) (slBool.liftEquiv M.outputAlphabet))
      s5 (2 * m + 2) 0 S s6 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inr M.tm.k₁) (.inl kTmp) Sum.inr_ne_inl
      (fun x => eTmp.symm (M.outputAlphabet x)) (slBool.liftEquiv M.outputAlphabet) s5
    have hcond : ((Sum.inr M.tm.k₁ : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inr M.tm.k₁ : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inl kTmp : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    have hlen : (s5.stk (.inr M.tm.k₁)).length = m := by
      change ((haltList M.tm encOut).stk M.tm.k₁).length = _
      simp [haltList, encOut, m]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws5) ((Store.mk.injEq ..).mpr ⟨?_, ?_⟩)
    · change (slBool.set (slBool.set hv none) none, none, M.tm.initialState) = _
      rw [slBool.set_set]
    · funext j
      rcases j with j | j
      · by_cases hjTmp : j = kTmp
        · subst j
          simp [s5, hstk6, hstk4, hstk2, combineStk, Function.update, haltList, encOut,
            Ne.symm hATmp, Ne.symm hBTmp, hkTmp, List.map_map, Function.comp_def,
            Equiv.invFun_as_coe, List.map_reverse]
          exact List.append_nil _
        · simp [s5, hstk6, combineStk, Function.update, hjTmp]
      · by_cases hjk : j = M.tm.k₁
        · subst j
          simp [combineStk, Function.update, emptySubStk]
        · simp [s5, combineStk, Function.update, haltList, emptySubStk, hjk]
  have hws6 : storeWorkSpace (.inl k₀) (.inl k₁) s6 ≤ S := r6.end_le_space
  -- Stage 7: kTmp -> kOut
  let s7 : Store (Sum.elim Γ M.tm.Γ) (σ × Option M.tm.Λ × M.tm.σ) :=
    ⟨(slBool.set hv none, none, M.tm.initialState),
      combineStk M.tm (Function.update hstk4 kOut (eab.map eOut.symm)) (emptySubStk M.tm)⟩
  have r7 : RunsWithin (.inl k₀) (.inl k₁) body
      (transferMapStackProg (.inl kTmp) (.inl kOut) (fun x => eOut.symm (eTmp x)) (slBool.liftEquiv eTmp))
      s6 (2 * m + 2) 0 S s7 := by
    have hr := transferMapStackProg_spec (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (.inl kTmp) (.inl kOut) (fun h => hTmpOut (Sum.inl.inj h))
      (fun x => eOut.symm (eTmp x)) (slBool.liftEquiv eTmp) s6
    have hcond : ((Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₀ ∧ (Sum.inl kTmp : K ⊕ M.tm.K) ≠ .inl k₁) ∨
        (Sum.inl kOut : K ⊕ M.tm.K) = .inl k₀ ∨ (Sum.inl kOut : K ⊕ M.tm.K) = .inl k₁ :=
      .inl ⟨fun h => hTmp0 (Sum.inl.inj h), fun h => hTmp1 (Sum.inl.inj h)⟩
    have hlen : (s6.stk (.inl kTmp)).length = m := by
      change (hstk6 kTmp).length = _; simp [hstk6, m]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws6) ((Store.mk.injEq ..).mpr ⟨?_, ?_⟩)
    · change (slBool.set (slBool.set hv none) none, none, M.tm.initialState) = _
      rw [slBool.set_set]
    · funext j
      rcases j with j | j
      · by_cases hjOut : j = kOut
        · subst j
          simp [s6, hstk6, hstk4, hstk2, combineStk, Function.update, Ne.symm hTmpOut,
            Ne.symm hAOut, Ne.symm hBOut, hkOut, List.map_map, Function.comp_def,
            ← List.map_reverse]
          exact List.append_nil _
        · by_cases hjTmp : j = kTmp
          · subst j
            simp [hstk4, hstk2, combineStk, Function.update, hjOut, Ne.symm hATmp,
              Ne.symm hBTmp, hkTmp]
          · simp [s6, hstk6, combineStk, Function.update, hjOut, hjTmp]
      · simp [s6, combineStk, Function.update]
  -- Compose all 7 stages!
  have r67 := r6.seq r7
  have r57 := r5.seq r67
  have r47 := r4.seq r57
  have r37 := r3.seq r47
  have r27 := r2.seq r37
  have r17 := r1.seq r27
  exact r17.mono (by omega) (by simp) (by dsimp only [S]; omega)

end FastMulProg

/-! ### Standalone Upgrade: `TM2ComputableInTime` → `TM2ComputableInTimeSpace` -/

/-- Any `TM2ComputableInTime` machine automatically enjoys a working-space bound
`space n = n + time n * maxPushCount M.tm`! -/
def tm2ComputableInTime_to_timeSpace
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInTime ea eb f) :
    TM2ComputableInTimeSpace ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time
  space n := n + M.time n * maxPushCount M.tm
  outputsFun a := by
    let _ := M.tm.kDecidableEq
    let _ := M.tm.kFin
    have hout := M.outputsFun a
    refine ⟨hout, fun i hi c hc => ?_⟩
    have htot : ∀ j ≤ i, ∀ c' : M.tm.Cfg,
        (flip bind M.tm.step)^[j] (some (initList M.tm ((ea a).map M.inputAlphabet.invFun))) = some c' →
        totalSubSpace M.tm c'.stk ≤ (ea a).length + j * maxPushCount M.tm := by
      intro j
      induction j with
      | zero =>
        intro _ c' hc'
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hc'
        subst hc'
        simp [totalSubSpace_initList]
      | succ j ih =>
        intro hj c' hc'
        rw [Function.iterate_succ_apply'] at hc'
        cases hprev : (flip bind M.tm.step)^[j]
            (some (initList M.tm ((ea a).map M.inputAlphabet.invFun))) with
        | none =>
          rw [hprev] at hc'; cases hc'
        | some c₀ =>
          rw [hprev] at hc'
          have hstep : M.tm.step c₀ = some c' := hc'
          have h1 := ih (by omega) c₀ hprev
          have h2 := totalSubSpace_step M.tm hstep
          have : (j + 1) * maxPushCount M.tm = j * maxPushCount M.tm + maxPushCount M.tm := by ring
          omega
    have hws_le_tot : workSpaceCfg M.tm c ≤ totalSubSpace M.tm c.stk := by
      unfold workSpaceCfg totalSubSpace
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h1 := htot i le_rfl c hc
    have hi_le : i ≤ M.time (ea a).length := le_trans hi hout.steps_le_m
    have hmul : i * maxPushCount M.tm ≤ M.time (ea a).length * maxPushCount M.tm :=
      Nat.mul_le_mul_right _ hi_le
    omega

end PrimeDirichletTM2.TM2
