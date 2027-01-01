module

public import SymPlGH.Paper.Section14PlusKeyGateDual
public import SymPlGH.Paper.Section14PlusKeyGateGrid
public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand

/-!
# Evaluating a dual crossing

All three gates keep their original labels. In particular the reader values
of the crossing are obtained before bending either end of the colour.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}

/-- The boundary words of the dual crossing. -/
theorem dualCross_moves (Y u v k l : List (Fin n)) (η E ε : GateValue C)
    (hη : η.src = []) (hη' : η.tgt = l ++ v)
    (he : E.src = Y ++ l) (he' : E.tgt = k ++ Y)
    (hε : ε.src = u ++ k) (hε' : ε.tgt = []) :
    (dualCross Y u v η E ε).Moves Y u v := by
  simp (config := { maxDischargeDepth := 8 }) [Moves, dualCross, hη, hη', he, he', hε, hε']

variable (C : GateData T S) {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}

/-- The two identity factors of the left crossing disappear. -/
theorem eval_crossLeftXW (E : OExpr S (Y ++ [c₁]) ([c] ++ Y))
    (ℓ : Expr.Labels R.Perms C.readers (crossLeftXW E)) (h : LabOne (crossLeftXW E) ℓ)
    (hp : wordPerm T.σ ([] ++ (Y ++ [c₁])) = wordPerm T.σ ([c] ++ Y)) :
    eval C (crossLeftXW E) ℓ h hp = eval C E ℓ.2.1.2.2 h.2.1.2.2 hp := by
  unfold crossLeftXW at ℓ h ⊢
  rw [eval_comp C _ _ ℓ h hp rfl, eval_tensor C _ _ _ _ rfl hp,
    eval_id, ids_nil_tensor, eval_castSource, eval_tensor C _ _ _ _ rfl rfl,
    eval_id, eval_id, ids_tensor_ids]
  exact comp_ids _

/-- For an empty word the dual crossing is the other colour snake. -/
theorem dualCross_nil (u k : List (Fin n)) (η ε : GateValue C)
    (hε : ε.src = u ++ k)
    (hsnake : ids C u ⊠ₗ η ≫ₗ ε ⊠ₗ ids C u = ids C u) :
    dualCross [] u u η (ids C k) ε = ids C u := by
  simp only [dualCross, ids_nil_tensor, ids_tensor_ids, List.nil_append]
  have hi := ids_comp (ε ⊠ₗ ids C u)
  rw [tensor_src, ids_src, hε, List.append_assoc] at hi
  rw [hi, hsnake]

private theorem dPerm {σ : Fin n → H} {u v x y : List (Fin n)}
    (h : wordPerm σ u = wordPerm σ v) (k : wordPerm σ x = wordPerm σ y) :
    wordPerm σ (u ++ x) = wordPerm σ (v ++ y) := by
  rw [wordPerm_append, wordPerm_append, h, k]

theorem dualCrossPerm {σ : Fin n → H}
    (hc : wordPerm σ [] = wordPerm σ [c₁, c'₁])
    (he : wordPerm σ ([] ++ (Y ++ [c₁])) = wordPerm σ ([c] ++ Y))
    (hk : wordPerm σ [c'₀, c] = wordPerm σ []) :
    wordPerm σ ([c'₀] ++ (Y ++ [])) = wordPerm σ ([] ++ (Y ++ [c'₁])) := by
  have h₁ := dPerm (rfl : wordPerm σ [c'₀] = _) (dPerm (rfl : wordPerm σ Y = _) hc)
  have h₂ := dPerm (rfl : wordPerm σ [c'₀] = _) (dPerm he (rfl : wordPerm σ [c'₁] = _))
  have h₃ := dPerm hk (rfl : wordPerm σ (Y ++ [c'₁]) = _)
  exact h₁.trans ((congrArg (wordPerm σ) (by simp)).trans <|
    h₂.trans ((congrArg (wordPerm σ) (by simp)).trans h₃))

set_option maxHeartbeats 800000 in
/-- The dual crossing acts by the three labelled component gates at every lift. -/
theorem eval_crossDualXW (η : OExpr S [] [c₁, c'₁])
    (E : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (ε : OExpr S [c'₀, c] [])
    (ℓ : Expr.Labels R.Perms C.readers (crossDualXW η E ε)) (h : LabOne (crossDualXW η E ε) ℓ)
    (hc : wordPerm T.σ [] = wordPerm T.σ [c₁, c'₁])
    (he : wordPerm T.σ ([] ++ (Y ++ [c₁])) = wordPerm T.σ ([c] ++ Y))
    (hk : wordPerm T.σ [c'₀, c] = wordPerm T.σ []) :
    let h₁ : [c'₀] ++ (([] ++ (Y ++ [c₁])) ++ [c'₁]) = [c'₀] ++ (Y ++ [c₁, c'₁]) := by simp
    let h₂ : [c'₀, c] ++ (Y ++ [c'₁]) = [c'₀] ++ (([c] ++ Y) ++ [c'₁]) := by simp
    let last := Expr.tensor ε (Expr.tensor (Expr.id Y) (Expr.id [c'₁]))
    let rest := Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor E (Expr.id [c'₁]))) (castSource h₂ last)
    let ℓ' := castSourceLabInv h₁ rest ℓ.2.2
    let h' := one_castSource C h₁ rest ℓ.2.2 h.2.2
    let ℓ'' := castSourceLabInv h₂ last ℓ'.2.2
    let h'' := one_castSource C h₂ last ℓ'.2.2 h'.2.2
    eval C (crossDualXW η E ε) ℓ h (dualCrossPerm hc he hk) =
      dualCross Y [c'₀] [c'₁]
        (eval C η ℓ.2.1.2.2.2.2 h.2.1.2.2.2.2 hc)
        (eval C E ℓ'.2.1.2.2.2.1 h'.2.1.2.2.2.1 he)
        (eval C ε ℓ''.2.1 h''.2.1 hk) := by
  have pη := dPerm (rfl : wordPerm T.σ Y = _) hc
  have p₁ := dPerm (rfl : wordPerm T.σ [c'₀] = _) pη
  have pE := dPerm he (rfl : wordPerm T.σ [c'₁] = _)
  have p₂ := dPerm (rfl : wordPerm T.σ [c'₀] = _) pE
  have p₃ := dPerm hk (rfl : wordPerm T.σ (Y ++ [c'₁]) = _)
  have p₃' : wordPerm T.σ ([c'₀] ++ (([c] ++ Y) ++ [c'₁])) = wordPerm T.σ ([] ++ (Y ++ [c'₁])) :=
    (congrArg (wordPerm T.σ) (by simp)).trans p₃
  have p₂' := p₁.symm.trans (dualCrossPerm hc he hk)
  dsimp only
  unfold crossDualXW at ℓ h ⊢
  rw [eval_comp C _ _ ℓ h p₁ p₂', eval_castSource, eval_comp C _ _ _ _ p₂ p₃', eval_castSource,
    eval_tensor C _ _ _ _ rfl pη, eval_tensor C _ _ _ _ rfl hc,
    eval_tensor C _ _ _ _ rfl pE, eval_tensor C _ _ _ _ he rfl,
    eval_tensor C _ _ _ _ hk rfl, eval_tensor C _ _ _ _ rfl rfl]
  simp only [dualCross, eval_id]


end GateValue
end SymPlGH.Paper.StepsDiscs
