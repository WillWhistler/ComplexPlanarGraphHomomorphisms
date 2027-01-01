module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift

/-!
# The fermion of the cut moves the roster cuts as a roster shift

See Lemma 17.16. When a fermion of the pointed cut category of a selected orbit is the cut
of a label `fl` on which the unit actions agree and which commutes with every label up to inversion, the label of
`r ⊗ f` is the roster shift of `r` by `fl` (`cutFermion_labelShift_eq_rosterShift`, from
`orbitRoster_labelShift_eq_rosterShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
  (cf : CutFermion S squares)

/-- **A fermion of the cut that is the image of a label moves the roster cuts as the roster shift by that label**
(Lemma 17.16): when the fermion is the cut of a label `fl` on which the unit actions agree and `fl` commutes with every
label up to inversion, the label of `r ⊗ f` is the roster shift of `r` by `fl`
(`orbitRoster_labelShift_eq_rosterShift`). -/
theorem cutFermion_labelShift_eq_rosterShift (fl : Ab) (hobj : cf.obj = orbitLabelCut S fl)
    (hcent : OrbitUnitCentral S (S.labels.obj fl)) (hcomm : ∀ b : Ab, b * fl = fl⁻¹ * b) :
    (orbitRosterPointed S squares).labelShift cf.square =
      (letI := S.finiteLabels; letI := (act); rosterShift S fl) := by
  revert hobj
  cases cf with
  | mk f ε _ _ _ =>
    intro hobj
    change f = orbitLabelCut S fl at hobj
    subst hobj
    exact orbitRoster_labelShift_eq_rosterShift S squares fl hcent ε hcomm

end SymPlGH.Evaluation.Symmetric
