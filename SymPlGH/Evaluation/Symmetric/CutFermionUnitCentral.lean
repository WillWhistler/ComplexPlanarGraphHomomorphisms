module

public import SymPlGH.Evaluation.Symmetric.OrbitCutUnitCorner
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift
public import SymPlGH.Evaluation.Symmetric.FermionTransport
public import SymPlGH.Evaluation.Symmetric.ReadingSteps

/-!
# A braided fermion of the cut is central for the unit actions

See Lemma 17.16. A
scalar acts in the same way on both sides of an object whose image under a faithful monoidal functor carries a
half-braiding (`unitEnd_eq_of_halfBraiding_map`, from `halfBraiding_scalar_comm`, `map_leftUnitEnd` and
`map_rightUnitEnd`). The inclusion of the orbit quotient into the pointed cut category is faithful and strict
monoidal, so the unit actions agree on an object whose image is a braided fermion of the cut
(`CutFermion.orbitUnitCentral`): the hypothesis `OrbitUnitCentral` of the roster shifts by the fermion label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Pair

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal
attribute [local instance] Corner.monoidal

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

section Transport

variable {Q : Type*} [Category Q] [MonoidalCategory Q] [Preadditive Q] [MonoidalPreadditive Q] [Linear ℂ Q]
  [MonoidalLinear ℂ Q]
  {Q' : Type*} [Category Q'] [MonoidalCategory Q'] [Preadditive Q'] [MonoidalPreadditive Q'] [Linear ℂ Q']
  [MonoidalLinear ℂ Q']

/-- **A scalar acts in the same way on both sides of an object whose image under a faithful monoidal functor carries a
half-braiding**: the two actions are carried by the functor (`map_leftUnitEnd`, `map_rightUnitEnd`) to the two actions
of the image scalar, which agree by `halfBraiding_scalar_comm`. -/
theorem unitEnd_eq_of_halfBraiding_map (G : Q ⥤ Q') [G.Monoidal] [G.Additive] [G.Faithful] {X : Q}
    (b : HalfBraiding (G.obj X)) (e : 𝟙_ Q ⟶ 𝟙_ Q) : leftUnitEnd X e = rightUnitEnd X e := by
  apply G.map_injective
  rw [map_leftUnitEnd, map_rightUnitEnd]
  exact halfBraiding_scalar_comm b _

end Transport

attribute [local instance] projectionInclMonoidal

/-- `projectionIncl (Dq)` is a faithful functor. -/
instance orbitCut_projectionIncl_faithful : (projectionIncl (Dq)).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg (fun k => k.hom.f) h
    exact h'

/-- **The unit actions agree on an object of the orbit quotient whose image in the pointed cut category is a braided
fermion** (Lemma 17.16: the transparent fermion is central): the half-braiding of the fermion transported along the
faithful strict monoidal inclusion of the orbit quotient into its projection completion. -/
theorem CutFermion.orbitUnitCentral
    {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}
    (cf : CutFermion S squares) (hb : cf.Braided) {L : N.Completed} (hco : cf.obj = orbitCompletedCut S L) :
    OrbitUnitCentral S L := by
  intro e
  cases cf with
  | mk f ε _ _ _ =>
    change f = orbitCompletedCut S L at hco
    subst hco
    exact unitEnd_eq_of_halfBraiding_map (projectionIncl (Dq)) (Classical.choice hb).toHalfBraiding e

end SymPlGH.Evaluation.Symmetric
