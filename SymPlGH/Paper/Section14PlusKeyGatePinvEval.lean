module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGatePinv
public import SymPlGH.Paper.Section14WrapCrossBentWord

/-!
# Evaluating the bent crossing of a string (Lemma 14.51)

The two reassociations in the expression for the crossing change the types of
the labels. Undoing the same source casts on the labels gives the three gates
of the bent crossing with their original reader entries.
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

private theorem pinvPerm_append {σ : Fin n → H} {u v s t : List (Fin n)}
    (h : wordPerm σ u = wordPerm σ v) (k : wordPerm σ s = wordPerm σ t) :
    wordPerm σ (u ++ s) = wordPerm σ (v ++ t) := by
  rw [wordPerm_append, wordPerm_append, h, k]

variable {Y Yd : List (Fin n)} {c c' : Fin n}

theorem pinvPerm {σ : Fin n → H}
    (hc : wordPerm σ [] = wordPerm σ (Y ++ Yd))
    (he : wordPerm σ (Yd ++ [c]) = wordPerm σ ([c'] ++ Yd))
    (hk : wordPerm σ (Yd ++ Y) = wordPerm σ []) :
    wordPerm σ ([] ++ ([c] ++ Y)) = wordPerm σ (Y ++ ([c'] ++ [])) := by
  have h₁ := pinvPerm_append hc (rfl : wordPerm σ ([c] ++ Y) = _)
  have h₂ := pinvPerm_append (rfl : wordPerm σ Y = _) (pinvPerm_append he (rfl : wordPerm σ Y = _))
  have h₃ := pinvPerm_append (rfl : wordPerm σ Y = _) (pinvPerm_append (rfl : wordPerm σ [c'] = _) hk)
  exact h₁.trans ((congrArg (wordPerm σ) (by simp)).trans <|
    h₂.trans ((congrArg (wordPerm σ) (by simp)).trans h₃))

variable (C : GateData T S) (rc : OExpr S [] (Y ++ Yd))
  (E : OExpr S (Yd ++ [c]) ([c'] ++ Yd)) (rk : OExpr S (Yd ++ Y) [])

set_option maxHeartbeats 800000 in
theorem eval_crossPinvXW (ℓ : Expr.Labels R.Perms C.readers (crossPinvXW rc E rk))
    (h : LabOne (crossPinvXW rc E rk) ℓ)
    (hc : wordPerm T.σ [] = wordPerm T.σ (Y ++ Yd))
    (he : wordPerm T.σ (Yd ++ [c]) = wordPerm T.σ ([c'] ++ Yd))
    (hk : wordPerm T.σ (Yd ++ Y) = wordPerm T.σ []) :
    let h₁ : Y ++ ((Yd ++ [c]) ++ Y) = (Y ++ Yd) ++ ([c] ++ Y) := by simp
    let h₂ : Y ++ ([c'] ++ (Yd ++ Y)) = Y ++ (([c'] ++ Yd) ++ Y) := by simp
    let last := Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c']) rk)
    let rest := Expr.comp (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y))) (castSource h₂ last)
    let ℓ₂ := castSourceLabInv h₁ rest ℓ.2.2
    let u₂ := one_castSource C h₁ rest ℓ.2.2 h.2.2
    let ℓ₃ := castSourceLabInv h₂ last ℓ₂.2.2
    let u₃ := one_castSource C h₂ last ℓ₂.2.2 u₂.2.2
    eval C (crossPinvXW rc E rk) ℓ h (pinvPerm hc he hk) =
      pinv Y c c' (eval C rc ℓ.2.1.2.1 h.2.1.2.1 hc)
        (eval C E ℓ₂.2.1.2.2.2.1 u₂.2.1.2.2.2.1 he)
        (eval C rk ℓ₃.2.2.2.2 u₃.2.2.2.2 hk) := by
  have p₁ := pinvPerm_append hc (rfl : wordPerm T.σ ([c] ++ Y) = _)
  have pE := pinvPerm_append he (rfl : wordPerm T.σ Y = _)
  have p₂ := pinvPerm_append (rfl : wordPerm T.σ Y = _) pE
  have pK := pinvPerm_append (rfl : wordPerm T.σ [c'] = _) hk
  have p₃ := pinvPerm_append (rfl : wordPerm T.σ Y = _) pK
  have p₃' : wordPerm T.σ (Y ++ (([c'] ++ Yd) ++ Y)) = wordPerm T.σ (Y ++ ([c'] ++ [])) :=
    (congrArg (wordPerm T.σ) (by simp)).trans p₃
  have p₂' := p₁.symm.trans (pinvPerm hc he hk)
  dsimp only
  unfold crossPinvXW at ℓ h ⊢
  rw [eval_comp C _ _ ℓ h p₁ p₂', eval_castSource,
    eval_comp C _ _ _ _ p₂ p₃', eval_castSource,
    eval_tensor C _ _ _ _ hc rfl, eval_tensor C _ _ _ _ rfl rfl,
    eval_tensor C _ _ _ _ rfl pE, eval_tensor C _ _ _ _ he rfl,
    eval_tensor C _ _ _ _ rfl pK, eval_tensor C _ _ _ _ rfl hk]
  simp only [eval_id, pinv]


end GateValue
end SymPlGH.Paper.StepsDiscs
