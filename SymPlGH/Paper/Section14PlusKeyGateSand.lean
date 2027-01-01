module

public import SymPlGH.Paper.Section14PlusKeyGateNest
public import SymPlGH.Paper.Section14PlusKeyGateEval

/-! # Whiskering a factored gate by an arbitrary wrapped disc -/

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

theorem heq_value {a b : GateValue C} (h : a = b) (ρ : H) : HEq (a.value ρ) (b.value ρ) := by
  subst b
  rfl

theorem eval_sand (C : GateData T S) (l r : List (Fin n)) (f : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers f) (h : LabOne f ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (.tensor (.id l) (.tensor f (.id r))) (LiftedLetters.sandLab l r f ℓ)
      (by change Expr.top f ℓ = 1 ∧ _ ∧ _; exact ⟨h.top,rfl,h.top,h,rfl⟩)
      (by simp only [wordPerm_append, hp]) =
    ids C l ⊠ₗ eval C f ℓ h hp ⊠ₗ ids C r := by
  have hr : wordPerm T.σ (u ++ r) = wordPerm T.σ (v ++ r) := by rw [wordPerm_append, wordPerm_append, hp]
  rw [eval_tensor _ _ _ _ _ rfl hr, eval_tensor _ _ _ _ _ hp rfl]
  rfl

theorem heq_eval_split (C : GateData T S) (ρ : H)
    {z : List (Fin n)} (F : Expr S p z) (G : Expr S p (l ++ (u ++ r))) (g : Expr S u v)
    (μ : Expr.Labels R.Perms C.readers F) (ν : Expr.Labels R.Perms C.readers G)
    (γ : Expr.Labels R.Perms C.readers g)
    (hμ : LabOne F μ) (hν : LabOne G ν) (hγ : LabOne g γ)
    (hp : wordPerm T.σ p = wordPerm T.σ z)
    (hq : wordPerm T.σ p = wordPerm T.σ (l ++ (u ++ r))) (hk : wordPerm T.σ u = wordPerm T.σ v)
    (h : eval C F μ hμ hp = eval C G ν hν hq ≫ₗ ids C l ⊠ₗ eval C g γ hγ hk ⊠ₗ ids C r) :
    HEq (C.atLift ρ F μ)
      (C.atLift ρ (.tensor (.id l) (.tensor g (.id r))) (LiftedLetters.sandLab l r g γ) *
        C.atLift ρ G ν) := by
  rw [← eval_sand C l r g γ hγ hk, comp_eq (a := eval C G ν hν hq) (b := eval C _ _ _ _) rfl] at h
  have hv := heq_value h ρ
  change HEq (C.atLift ρ F μ)
    (C.atLift ρ (.tensor (.id l) (.tensor g (.id r))) (LiftedLetters.sandLab l r g γ) *
      castWord T (rfl : l ++ (u ++ r) = _) * C.atLift ρ G ν) at hv
  rwa [castWord_rfl, Matrix.mul_one] at hv


end GateValue
end SymPlGH.Paper.StepsDiscs
