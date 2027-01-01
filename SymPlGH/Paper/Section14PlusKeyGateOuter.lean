module

public import SymPlGH.Paper.Section14PlusKeyGateSand

/-! # Exact separation of one station from a wrapped disc -/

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
variable (C)
abbrev outside (l r : List (Fin n)) (F : Expr S p (l ++ (u ++ r))) (X : Expr S u w) :=
  Expr.comp F (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r)))

abbrev outLab (ρ : H) (l r : List (Fin n)) (F : Expr S p (l ++ (u ++ r))) (X : Expr S u w)
    (μ : Expr.Labels R.Perms C.readers F) (ξ : Expr.Labels R.Perms C.readers X) :
    Expr.Labels R.Perms C.readers (outside l r F X) :=
  compLab T C.act ρ F _ μ (LiftedLetters.sandLab l r X ξ)

abbrev Good (ρ : H) (F : Expr S u w) (μ : Expr.Labels R.Perms C.readers F) :=
  R.LiftConsistentNode C.laws T.dim T.σ (T.passage C.laws) C.mat C.A C.act C.readers ρ F μ

theorem outLab_good (ρ : H) (l r : List (Fin n)) (F : Expr S p (l ++ (u ++ r))) (X : Expr S u w)
    {μ : Expr.Labels R.Perms C.readers F} {ξ : Expr.Labels R.Perms C.readers X}
    (hμ : LabOne F μ) (hX : Good C (leftLift T.σ r ρ) X ξ) :
    Good C ρ (outside l r F X) (outLab C ρ l r F X μ ξ) :=
  compLab_consistent ρ F _ μ _ (C.consistent _ _ hμ ρ)
    (T.sandLab_consistent C.laws C.ha ρ l r X ξ hX)

theorem outLab_top (ρ : H) (l r : List (Fin n)) (F : Expr S p (l ++ (u ++ r))) (X : Expr S u w)
    {μ : Expr.Labels R.Perms C.readers F} (ξ : Expr.Labels R.Perms C.readers X) (hμ : LabOne F μ) :
    Expr.top (outside l r F X) (outLab C ρ l r F X μ ξ) = Expr.top X ξ := by
  change Expr.top X ξ * C.act _ (Expr.top F μ) = _
  rw [hμ.top, RecordDatum.act_one_right C.laws C.ha, mul_one]

set_option maxHeartbeats 1600000 in
/-- No requirement on the inner labels beyond their consistency at the lift of the inner disc. -/
theorem outside_nest (ρ : H) {a b d e : List (Fin n)}
    (hl : l = a ++ b) (hr : r = e ++ d)
    (F : Expr S p (l ++ (u ++ r))) (G : Expr S p (a ++ (v ++ d)))
    (g : Expr S v (b ++ (u ++ e))) (X : Expr S u w)
    (μ : Expr.Labels R.Perms C.readers F) (ν : Expr.Labels R.Perms C.readers G)
    (γ : Expr.Labels R.Perms C.readers g) (ξ : Expr.Labels R.Perms C.readers X)
    (hμ : LabOne F μ) (hν : LabOne G ν) (hγ : LabOne g γ)
    (hp : wordPerm T.σ p = wordPerm T.σ (l ++ (u ++ r)))
    (hq : wordPerm T.σ p = wordPerm T.σ (a ++ (v ++ d)))
    (hk : wordPerm T.σ v = wordPerm T.σ (b ++ (u ++ e)))
    (hX : Good C (leftLift T.σ r ρ) X ξ)
    (h : eval C F μ hμ hp = eval C G ν hν hq ≫ₗ ids C a ⊠ₗ eval C g γ hγ hk ⊠ₗ ids C d) :
    HEq (C.atLift ρ (outside l r F X) (outLab C ρ l r F X μ ξ))
      (C.atLift ρ (outside a d G (outside b e g X))
        (outLab C ρ a d G (outside b e g X) ν (outLab C (leftLift T.σ d ρ) b e g X γ ξ))) := by
  have hx : Good C (leftLift T.σ e (leftLift T.σ d ρ)) X ξ := by
    rw [← leftLift_append, ← hr]
    exact hX
  have hc := outLab_good C ρ l r F X hμ hX
  have hg := outLab_good C (leftLift T.σ d ρ) b e g X hγ hx
  have hc' := outLab_good C ρ a d G _ hν hg
  unfold GateData.atLift
  rw [T.unitL_comp C.ha ρ _ _ _ hc, T.unitL_comp C.ha ρ _ _ _ hc',
    unitL_sandwich_of_comp C.ha C.ht ρ a d _ _ _ hc'.2.1, Matrix.mul_assoc]
  refine heq_mul_words (by simp [hl,hr]) (by simp [hl,hr]) rfl ?_
    (heq_eval_split C ρ F G g μ ν γ hμ hν hγ hp hq hk h)
  exact T.heq_unitL_sandwich_assoc C.laws C.ha C.ht ρ a b e d hl hr X _ hc.2.1 _
    (T.sandLab_consistent C.laws C.ha ρ a d _ _ hg.2.1) rfl


end GateValue
end SymPlGH.Paper.StepsDiscs
