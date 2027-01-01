module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGateGrid
public import SymPlGH.Paper.Section14WrapCrossChiReads

/-!
# Evaluating the colour crossings of a string (Lemma 14.51)

The side and rotation crossings act by the two rows of the crossing grid.
The branch has three rows. Its two copies of the same crossing initially
retain their separate labels. The periodic reader pattern identifies them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable (C : GateData T S)

private theorem chiPerm_append {σ : Fin n → H} {u v s t : List (Fin n)}
    (h : wordPerm σ u = wordPerm σ v) (k : wordPerm σ s = wordPerm σ t) :
    wordPerm σ (u ++ s) = wordPerm σ (v ++ t) := by
  rw [wordPerm_append, wordPerm_append, h, k]

section Right

variable {Y : List (Fin n)} {c c₁ : Fin n}

theorem crossRightPerm {σ : Fin n → H}
    (hp : wordPerm σ ([] ++ ([c] ++ Y)) = wordPerm σ (Y ++ ([c₁] ++ []))) :
    wordPerm σ (([] ++ ([c] ++ Y)) ++ []) = wordPerm σ (Y ++ [c₁]) := by
  rw [List.append_nil]
  exact hp

/-- The two layers of identities on the right of the bent crossing have no effect. -/
theorem eval_crossRightXW (p : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ [])))
    (ℓ : Expr.Labels R.Perms C.readers (crossRightXW p)) (h : LabOne (crossRightXW p) ℓ)
    (hp : wordPerm T.σ ([] ++ ([c] ++ Y)) = wordPerm T.σ (Y ++ ([c₁] ++ []))) :
    eval C (crossRightXW p) ℓ h (crossRightPerm hp) = eval C p ℓ.2.1.2.1 h.2.1.2.1 hp := by
  have h₁ := chiPerm_append hp (rfl : wordPerm T.σ [] = _)
  unfold crossRightXW at ℓ h ⊢
  rw [eval_comp C _ _ ℓ h h₁ (h₁.symm.trans (crossRightPerm hp)), eval_tensor C _ _ _ _ hp rfl,
    eval_id, tensor_ids_nil, eval_castSource, eval_tensor C _ _ _ _ rfl rfl, eval_id, eval_id, ids_tensor_ids]
  exact comp_ids _

end Right

section Pair

variable {A B D E U V : List (Fin n)}

theorem stackPerm {σ : Fin n → H} (e : D ++ V = U ++ B)
    (hp : wordPerm σ A = wordPerm σ B) (hq : wordPerm σ D = wordPerm σ E) :
    wordPerm σ (U ++ A) = wordPerm σ (E ++ V) :=
  (chiPerm_append (rfl : wordPerm σ U = _) hp).trans <|
    (congrArg (wordPerm σ) e.symm).trans (chiPerm_append hq rfl)

theorem eval_crossStack (p : OExpr S A B) (q : OExpr S D E) (e : D ++ V = U ++ B)
    (ℓ : Expr.Labels R.Perms C.readers
      (.comp (.tensor (.id U) p) (castSource e (.tensor q (.id V)))))
    (h : LabOne _ ℓ) (hp : wordPerm T.σ A = wordPerm T.σ B) (hq : wordPerm T.σ D = wordPerm T.σ E) :
    eval C _ ℓ h (stackPerm e hp hq) = stackSteps
      (eval C q (castSourceLabInv e _ ℓ.2.2).2.1 (one_castSource C e _ _ h.2.2).2.1 hq)
      (eval C p ℓ.2.1.2.2 h.2.1.2.2 hp) U V := by
  have h₁ := chiPerm_append (rfl : wordPerm T.σ U = _) hp
  rw [eval_comp C _ _ ℓ h h₁ (h₁.symm.trans (stackPerm e hp hq)), eval_castSource,
      eval_tensor C _ _ _ _ rfl hp, eval_tensor C _ _ _ _ hq rfl, eval_id, eval_id]
  rfl

end Pair

theorem eval_rotChiGW {Y CR CL CR' CL' YL : List (Fin n)}
    (SL : OExpr S CL' (YL ++ CL)) (SR : OExpr S (CR ++ YL) (Y ++ CR'))
    (e : (CR ++ YL) ++ CL = CR ++ (YL ++ CL))
    (ℓ : Expr.Labels R.Perms C.readers (rotChiGW SL SR e)) (h : LabOne _ ℓ)
    (hp : wordPerm T.σ CL' = wordPerm T.σ (YL ++ CL))
    (hq : wordPerm T.σ (CR ++ YL) = wordPerm T.σ (Y ++ CR')) :
    eval C (rotChiGW SL SR e) ℓ h (stackPerm e hp hq) = stackSteps
      (eval C SR (castSourceLabInv e _ ℓ.2.2).2.1 (one_castSource C e _ _ h.2.2).2.1 hq)
      (eval C SL ℓ.2.1.2.2 h.2.1.2.2 hp) CR CL :=
  eval_crossStack C SL SR e ℓ h hp hq

section Side

variable {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
  (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
  (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))

theorem eval_sideChiGXW (e : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers (sideChiGXW XR XD e)) (h : LabOne _ ℓ)
    (hp : wordPerm T.σ (([] ++ ([c₀] ++ Y)) ++ []) = wordPerm T.σ (Y ++ [c₁]))
    (hq : wordPerm T.σ ([c'₀] ++ (Y ++ [])) = wordPerm T.σ ([] ++ (Y ++ [c'₁]))) :
    eval C (sideChiGXW XR XD e) ℓ h (stackPerm e hp hq) = stackSteps
      (eval C XD (castSourceLabInv e _ ℓ.2.2).2.1 (one_castSource C e _ _ h.2.2).2.1 hq)
      (eval C XR ℓ.2.1.2.2 h.2.1.2.2 hp) [c'₀] [c₁] :=
  eval_crossStack C XR XD e ℓ h hp hq

variable
  (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
  (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁]))

theorem chiPerm {σ : Fin n → H}
    (hp : wordPerm σ (([] ++ ([c₀] ++ Y)) ++ []) = wordPerm σ (Y ++ [c₁]))
    (hq : wordPerm σ ([c'₀] ++ (Y ++ [])) = wordPerm σ ([] ++ (Y ++ [c'₁]))) :
    wordPerm σ (([c'₀] ++ [c₀]) ++ (([] ++ ([c₀] ++ Y)) ++ [])) =
      wordPerm σ (([] ++ (Y ++ [c'₁])) ++ ([c₁] ++ [c₁])) := by
  have p₁ := chiPerm_append (rfl : wordPerm σ ([c'₀] ++ [c₀]) = _) hp
  have p₂ := chiPerm_append (rfl : wordPerm σ [c'₀] = _) (chiPerm_append hp (rfl : wordPerm σ [c₁] = _))
  have p₃ := chiPerm_append hq (rfl : wordPerm σ ([c₁] ++ [c₁]) = _)
  exact p₁.trans ((congrArg (wordPerm σ) (by simp)).trans <|
    p₂.trans ((congrArg (wordPerm σ) (by simp)).trans p₃))

variable (ℓ : Expr.Labels R.Perms C.readers (chiGXW XR XD h₁ h₂)) (h : LabOne _ ℓ)
  (hp : wordPerm T.σ (([] ++ ([c₀] ++ Y)) ++ []) = wordPerm T.σ (Y ++ [c₁]))
  (hq : wordPerm T.σ ([c'₀] ++ (Y ++ [])) = wordPerm T.σ ([] ++ (Y ++ [c'₁])))

set_option maxHeartbeats 1000000 in
/-- Both appearances of the crossing of the right colour retain their labels. -/
theorem eval_chiGXW :
    let ℓ₂ := castSourceLabInv h₁ _ ℓ.2.2
    let u₂ := one_castSource C h₁ _ ℓ.2.2 h.2.2
    let ℓ₃ := castSourceLabInv h₂ _ ℓ₂.2.2
    let u₃ := one_castSource C h₂ _ ℓ₂.2.2 u₂.2.2
    eval C (chiGXW XR XD h₁ h₂) ℓ h (chiPerm hp hq) =
      stackSteps (eval C XD ℓ₃.2.1 u₃.2.1 hq)
        (stackSteps (eval C XR ℓ₂.2.1.2.2.2.1 u₂.2.1.2.2.2.1 hp)
          (eval C XR ℓ.2.1.2.2 h.2.1.2.2 hp) [c₀] [c₁]) [c'₀] ([c₁] ++ [c₁]) := by
  have p₁ := chiPerm_append (rfl : wordPerm T.σ ([c'₀] ++ [c₀]) = _) hp
  have pR := chiPerm_append hp (rfl : wordPerm T.σ [c₁] = _)
  have p₂ := chiPerm_append (rfl : wordPerm T.σ [c'₀] = _) pR
  have p₃ := (congrArg (wordPerm T.σ) h₂.symm).trans (chiPerm_append hq rfl)
  dsimp only
  unfold chiGXW at ℓ h ⊢
  rw [eval_comp C _ _ ℓ h p₁ (p₁.symm.trans (chiPerm hp hq)), eval_castSource,
    eval_comp C _ _ _ _ p₂ p₃, eval_castSource,
    eval_tensor C _ _ _ _ rfl hp, eval_tensor C _ _ _ _ rfl rfl,
    eval_tensor C _ _ _ _ rfl pR, eval_tensor C _ _ _ _ hp rfl,
    eval_tensor C _ _ _ _ hq rfl, eval_tensor C _ _ _ _ rfl rfl]
  simp only [eval_id,stackSteps]
  rw [ids_tensor_steps _ _ _ (by simp), comp_assoc _ _ _ (by simp) (by simp),
    tensor_assoc (ids C [c'₀]) (ids C [c₀]), ids_tensor_ids]

set_option maxHeartbeats 1200000 in
include h in
/-- The two copies of the right crossing have the same labels whenever
their reader numbers repeat after one cup and cap. -/
theorem chiGXW_same_labels (m : ℕ) (ns : ℕ → ℕ) (hlen : (readSlots XR).length = 4 * m)
    (hr : LayerReads (crossReadsPat m ns) (chiGXW XR XD h₁ h₂) ℓ) :
    (castSourceLabInv h₁ _ ℓ.2.2).2.1.2.2.2.1 = ℓ.2.1.2.2 := by
  have h' := one_castSource C h₁ _ ℓ.2.2 h.2.2
  refine labOne_eq_of_readSlots XR _ _ h'.2.1.2.2.2.1 h.2.1.2.2 ?_
  unfold chiGXW at ℓ hr
  obtain ⟨hA,hB⟩ := (layerReads_comp _ _ ℓ).mp hr
  have hP₁ := ((layerReads_tensor _ _ ℓ.2.1).mp hA).2
  have hlA : (readSlots (Expr.tensor (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR)).length = 4 * m := by
    simp [readSlots,hlen]
  rw [hlA] at hB
  have hB' := (layerReads_castSource h₁ _ ℓ.2.2 _ (castSourceLabInv_heq h₁ _ ℓ.2.2).symm).mp hB
  have hP₂ := ((layerReads_tensor _ _ _).mp ((layerReads_tensor _ _ _).mp
    ((layerReads_comp _ _ _).mp hB').1).2).1
  intro i hi
  obtain ⟨k,hk,e⟩ := List.getElem_of_mem hi
  have hki : (readSlots XR)[k]? = some i := by rw [List.getElem?_eq_getElem hk,e]
  exact (hP₂ k i hki).trans ((crossReadsPat_add_period m ns k).trans (hP₁ k i hki).symm)

set_option maxHeartbeats 1200000 in
/-- With the repeated reader pattern the three layers are precisely the branch grid. -/
theorem eval_chiGXW_branch (m : ℕ) (ns : ℕ → ℕ) (hlen : (readSlots XR).length = 4 * m)
    (hr : LayerReads (crossReadsPat m ns) (chiGXW XR XD h₁ h₂) ℓ) :
    let ℓ₂ := castSourceLabInv h₁ _ ℓ.2.2
    let u₂ := one_castSource C h₁ _ ℓ.2.2 h.2.2
    let ℓ₃ := castSourceLabInv h₂ _ ℓ₂.2.2
    let u₃ := one_castSource C h₂ _ ℓ₂.2.2 u₂.2.2
    eval C (chiGXW XR XD h₁ h₂) ℓ h (chiPerm hp hq) =
      branchSteps (eval C XD ℓ₃.2.1 u₃.2.1 hq)
        (eval C XR ℓ.2.1.2.2 h.2.1.2.2 hp) [c'₀] [c₀] [c₁] := by
  have eq := chiGXW_same_labels C XR XD h₁ h₂ ℓ h m ns hlen hr
  have e : eval C XR (castSourceLabInv h₁ _ ℓ.2.2).2.1.2.2.2.1
      (one_castSource C h₁ _ ℓ.2.2 h.2.2).2.1.2.2.2.1 hp =
      eval C XR ℓ.2.1.2.2 h.2.1.2.2 hp := eval_congr C rfl rfl HEq.rfl (heq_of_eq eq)
  dsimp only
  rw [eval_chiGXW C XR XD h₁ h₂ ℓ h hp hq, e, branchSteps_eq (A := Y) (U₁ := [c'₁]) (by simp [Moves])
    (by simp [Moves])]

end Side



end GateValue
end SymPlGH.Paper.StepsDiscs
