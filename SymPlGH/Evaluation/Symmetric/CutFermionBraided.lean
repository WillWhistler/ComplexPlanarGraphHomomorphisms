module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding

/-!
# Fermions of the pointed cut category with a fermion half-braiding

See Lemma 17.16. A fermion of the pointed
cut category of a selected orbit is braided when it carries a fermion half-braiding for its square
(`CutFermion.Braided`).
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
  {Ab : Type} [Group Ab] {S : CompletedOrbitSelection N Ab}
  {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

/-- **A fermion of the pointed cut category carrying a fermion half-braiding for its square** (Lemma 17.16). -/
def CutFermion.Braided (cf : CutFermion S squares) : Prop :=
  Nonempty (FermionBraiding (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point) cf.obj cf.square)

end SymPlGH.Evaluation.Symmetric
