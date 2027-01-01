module

public import SymPlGH.Paper.Section14PlusKeyGateOuter

/-! # Choosing a bounded representative of a gate by its evaluated value -/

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


open RecordDatum
variable {u v w p l r : List (Fin n)}

structure Rep (C : GateData T S) (u v : List (Fin n)) where
  expr : Expr S u v
  lab : Expr.Labels R.Perms C.readers expr
  one : LabOne expr lab
  perm : wordPerm T.σ u = wordPerm T.σ v

def Rep.toValue (f : Rep C u v) := eval C f.expr f.lab f.one f.perm

theorem exists_rep (a : GateValue C) (hs : a.src = u) (ht : a.tgt = v) :
    ∃ f : Rep C u v, f.toValue = a := by
  subst u v
  refine ⟨⟨a.labelled, a.labels, a.one, a.perm⟩, GateValue.ext rfl rfl fun ρ => ?_⟩
  exact heq_of_eq (a.val_eq ρ).symm

/-- The representative is a function of the value and boundary words alone. -/
def present (a : GateValue C) (hs : a.src = u) (ht : a.tgt = v) : Rep C u v :=
  (a.exists_rep hs ht).choose

@[simp] theorem present_toValue (a : GateValue C) (hs : a.src = u) (ht : a.tgt = v) :
    (a.present hs ht).toValue = a := (a.exists_rep hs ht).choose_spec

theorem outside_nil (C : GateData T S) (ρ : H) (F : Expr S p ([] ++ (u ++ []))) (X : Expr S u w)
    (μ : Expr.Labels R.Perms C.readers F) (ξ : Expr.Labels R.Perms C.readers X) (hμ : LabOne F μ)
    (hp : wordPerm T.σ p = wordPerm T.σ ([] ++ (u ++ [])))
    (hX : Good C (leftLift T.σ [] ρ) X ξ)
    (h : eval C F μ hμ hp = ids C u) :
    HEq (C.atLift ρ (outside [] [] F X) (outLab C ρ [] [] F X μ ξ)) (C.atLift ρ X ξ) := by
  have hs : p = u := congrArg GateValue.src h
  have hc := outLab_good C ρ [] [] F X hμ hX
  have hF : HEq (C.atLift ρ F μ) (1 : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K) :=
    (heq_value h ρ).trans (heq_of_eq (ids_val C u ρ))
  unfold GateData.atLift
  rw [T.unitL_comp C.ha ρ _ _ _ hc]
  exact (heq_mul_words (by simp) (by simp) hs
    (T.heq_unitL_sandwich_nil C.laws C.ha C.ht ρ X _ hc.2.1) hF).trans
    (heq_of_eq (Matrix.mul_one (C.atLift ρ X ξ)))


end GateValue
end SymPlGH.Paper.StepsDiscs
