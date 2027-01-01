module

public import SymPlGH.Paper.Section14PlusKeyGateNotation
public import SymPlGH.Paper.Section14PlusKeyGateTensor
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-! # Transport of labelled syntax through gate evaluation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

variable (C : GateData T S) {u v w u' v' : List (Fin n)}


/-- Evaluation of a composite reads the two original component labels. -/
theorem eval_comp (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms C.readers (.comp f g)) (h : LabOne (.comp f g) ℓ)
    (hf : wordPerm T.σ u = wordPerm T.σ v) (hg : wordPerm T.σ v = wordPerm T.σ w) :
    eval C (.comp f g) ℓ h (hf.trans hg) =
      eval C f ℓ.2.1 h.2.1 hf ≫ₗ eval C g ℓ.2.2 h.2.2 hg := by
  rw [comp_eq (a := eval C f ℓ.2.1 h.2.1 hf) (b := eval C g ℓ.2.2 h.2.2 hg) rfl]
  refine GateValue.ext rfl rfl (fun ρ => heq_of_eq ?_)
  change C.atLift ρ (.comp f g) ℓ =
    C.atLift ρ g ℓ.2.2 * castWord T (rfl : v = v) * C.atLift ρ f ℓ.2.1
  rw [castWord_rfl, Matrix.mul_one]
  exact T.unitL_comp C.ha ρ f g ℓ (C.consistent (.comp f g) ℓ h ρ)

@[simp] theorem eval_id (u : List (Fin n))
    (ℓ : Expr.Labels R.Perms C.readers (.id (S := S) u)) (h : LabOne (.id u) ℓ) :
    eval C (.id u) ℓ h rfl = ids C u := by
  have he : ℓ = 1 := h
  subst ℓ
  rfl

/-- Nesting the identities one letter at a time gives the identity on the whole word. -/
@[simp] theorem eval_idsE : ∀ (u : List (Fin n))
    (ℓ : Expr.Labels R.Perms C.readers (idsE (S := S) u)) (h : LabOne (idsE u) ℓ),
    eval C (idsE u) ℓ h rfl = ids C u
  | [], ℓ, h => eval_id C _ ℓ h
  | [a], ℓ, h => eval_id C _ ℓ h
  | a :: b :: u, ℓ, h => by
    have hs := eval_tensor C (.id [a]) (idsE (b :: u)) ℓ h rfl rfl
    rw [eval_id, eval_idsE (b :: u), ids_tensor_ids] at hs
    exact hs

/-- Along equal words, evaluation depends only on the expression and labels. -/
theorem eval_congr (hu : u = u') (hv : v = v') {e : Expr S u v} {e' : Expr S u' v'}
    {ℓ : Expr.Labels R.Perms C.readers e} {ℓ' : Expr.Labels R.Perms C.readers e'}
    {h : LabOne e ℓ} {h' : LabOne e' ℓ'}
    {hp : wordPerm T.σ u = wordPerm T.σ v} {hp' : wordPerm T.σ u' = wordPerm T.σ v'}
    (he : HEq e e') (hl : HEq ℓ ℓ') :
    eval C e ℓ h hp = eval C e' ℓ' h' hp' := by
  subst u' v'
  cases he
  cases hl
  rfl

theorem one_castSource (hu : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (castSource hu e)) (h : LabOne (castSource hu e) ℓ) :
    LabOne e (castSourceLabInv hu e ℓ) := by
  subst u'
  exact h

/-- Remove a source cast, using the same inverse label transport as the crossing syntax. -/
theorem eval_castSource (hu : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (castSource hu e)) (h : LabOne (castSource hu e) ℓ)
    (hp : wordPerm T.σ u' = wordPerm T.σ v) :
    eval C (castSource hu e) ℓ h hp =
      eval C e (castSourceLabInv hu e ℓ) (one_castSource C hu e ℓ h)
        ((congrArg (wordPerm T.σ) hu).trans hp) := by
  subst u'
  rfl

/-- Inverse label transport at a cast target. -/
def castTargetLabInv (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (SymPlGH.Record.Direct.castTarget hv e)) :
    Expr.Labels R.Perms C.readers e := by
  subst v'
  exact ℓ

theorem one_castTarget (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (SymPlGH.Record.Direct.castTarget hv e))
    (h : LabOne (SymPlGH.Record.Direct.castTarget hv e) ℓ) :
    LabOne e (castTargetLabInv C hv e ℓ) := by
  subst v'
  exact h

theorem eval_castTarget (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (SymPlGH.Record.Direct.castTarget hv e))
    (h : LabOne (SymPlGH.Record.Direct.castTarget hv e) ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v') :
    eval C (SymPlGH.Record.Direct.castTarget hv e) ℓ h hp =
      eval C e (castTargetLabInv C hv e ℓ) (one_castTarget C hv e ℓ h)
        (hp.trans (congrArg (wordPerm T.σ) hv).symm) := by
  subst v'
  rfl

/-- Simultaneous transport, in the order used by the signature map of a coupon. -/
theorem eval_cast (hu : u = u') (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (hv ▸ hu ▸ e : Expr S u' v')
      (cast (Expr.labels_cast R.Perms C.readers hu hv e).symm ℓ)
      (by subst u' v'; exact h) (by subst u' v'; exact hp) = eval C e ℓ h hp := by
  subst u' v'
  rfl

/-- Evaluation is unchanged by transporting the source and its labels together. -/
theorem eval_castSourceLab (hu : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (castSource hu e) (castSourceLab hu e ℓ) (by subst u'; exact h)
      ((congrArg (wordPerm T.σ) hu).symm.trans hp) = eval C e ℓ h hp := by
  subst u'
  rfl

/-- The target cast with the name used by the record expansion. -/
theorem eval_castTarget_record (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers (Section14Record.castTarget hv e))
    (h : LabOne (Section14Record.castTarget hv e) ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v') :
    eval C (Section14Record.castTarget hv e) ℓ h hp =
      eval C e (castTargetLabInv C hv e ℓ) (one_castTarget C hv e ℓ h)
        (hp.trans (congrArg (wordPerm T.σ) hv).symm) :=
  eval_castTarget C hv e ℓ h hp


end GateValue
end SymPlGH.Paper.StepsDiscs
