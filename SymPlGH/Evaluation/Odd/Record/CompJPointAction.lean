module

public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn

/-!
# The action of a new code on the pair of a fused letter, on any opening (Lemmas 15.17 and 13.19)

Lemma 15.17 (the action is natural for the code passages by the action squares and the
braid relation), Lemma 13.19 (opened points: the points of a code are read on the opened strand through a
natural dagger action), Lemma 15.17.

On an opening of a new code `J`, coordinates acting in the middle of the pair of a fused letter, naturally for every
code, give the passed partition `Θ_h = Σ_y Q_y (S_(y, h) ⊗ 1)` indexed by the vectors `h` of the code, with no law of
the code itself: it is natural for the passages of every code through the pair and through `J`
(`CodeOpening.pointTheta_natural`), has algebraic entries (`CodeOpening.pointTheta_algebraic`), and assembles into the
action matrix of `J` on the pair (`CodeOpening.pointAction`), whose slice at `h` is `Θ_h`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The passed partition of a natural action is natural** (Lemma 15.17): from the action square of the coordinates
on an opening, the passed partition of the actions of the vectors of the code is natural for the passage of every
code through the pair and through the code. No law of the code is used. -/
theorem CodeOpening.pointTheta_natural (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hAct : ∀ t a c w, passageBlock ((frobPairCarrier period N.V' N.W' j).pass t) a c * Act w =
      ∑ h₁, ∑ h₂, ∑ w', O.cable t (w', h₂) (h₁, w) • (Act w' *
        (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period N.V' N.W' j).pass t) a h₂)))
    (t : Bool ⊕ N.τ) :
    PassReaderNatural ((frobPairCarrier period N.V' N.W' j).pass t) (N.family.T t (Sum.inr J))
      (O.pointTheta j Act) :=
  refPassedPartition_natural ((pairFirstCarrier period N.V' N.W' j).braid t (Sum.inr J))
    (fun l' u i y => (Fintype.sum_ite_eq y fun l => N.family.T t (Sum.inr J) (l', u) (i, l)).symm)
    (fun a c l => middleAction_natural O.emb O.embIso Act Function.injective_id (hAct t) (O.cable_range t)
      (O.cable_restrict t) (fun _ _ _ x hx => absurd rfl (hx x)) a c l)

/-- **The passed partition of an action with algebraic entries has algebraic entries** (Section 15). -/
theorem CodeOpening.pointTheta_algebraic (O : CodeOpening N J X) (j : Fin 2)
    {Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ}
    (actAlg : ∀ w u v, IsAlgebraic ℚ (Act w u v)) (x : (N.family.code (Sum.inr J)).H) (u v) :
    IsAlgebraic ℚ (O.pointTheta j Act x u v) := by
  have hS : ∀ o i y z, IsAlgebraic ℚ (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) o i y z) :=
    fun o i y z => N.charged_algebraic _ (Sum.inr J) _ _
  have hQ : ∀ l y z, IsAlgebraic ℚ (middleAction O.emb Act l y z) := fun l y z => by
    unfold middleAction
    rw [Matrix.sum_apply]
    exact AlgEntries.sum _ _ fun w _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (O.embAlgebraic w _).mul (actAlg w y z)
  unfold CodeOpening.pointTheta refPassedPartition
  rw [Matrix.sum_apply]
  exact AlgEntries.sum _ _ fun l _ =>
    AlgEntries.mul (hQ l) (AlgEntries.kronecker (hS _ _) AlgEntries.one) u v

/-- **The action matrix of the code on the pair**: the entry at `(y, (h, y'))` is the entry `(y, y')` of the passed
partition at the vector `h`. -/
def CodeOpening.pointAction (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) :
    Matrix (Fin q × (Fin q × Unit)) ((N.family.code (Sum.inr J)).H × (Fin q × (Fin q × Unit))) ℂ :=
  fun y hy => O.pointTheta j Act hy.1 y hy.2

/-- The slice of the action matrix at a vector of the code is its passed partition. -/
theorem CodeOpening.pointAction_slice (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (h : (N.family.code (Sum.inr J)).H) :
    (O.pointAction j Act).submatrix id (fun y => (h, y)) = O.pointTheta j Act h :=
  rfl

end SymPlGH.Evaluation.Odd.Record
