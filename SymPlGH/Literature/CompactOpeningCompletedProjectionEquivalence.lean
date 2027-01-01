module

public import SymPlGH.Core.CStarIdempotentProjection
public import SymPlGH.Literature.CompactOpeningCompletedEnd
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# Projection and Karoubi envelopes of the completion

Every completed idempotent has a range projection in its endomorphism
C⋆-algebra. The two absorption identities give an isomorphism of the
corresponding corners and hence an equivalence of the envelopes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

section Equivalence

variable {d : ComplexDagger C} (N : CStarNorm d)

/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance completedProjectionKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ

/-- The inclusion of the self-adjoint corners into the completed Karoubi envelope is essentially surjective. -/
instance completedProjectionEssSurj : (projectionProperty N.dagger).ι.EssSurj where
  mem_essImage Q := by
    let X : C := Q.X
    let _ := N.completedEndCStarAlgebra X
    let a : N.CompletedEnd X := End.of Q.p
    have ha : a * a = a := End.ext Q.idem
    obtain ⟨p, hp, hpa, hap⟩ := SymPlGH.exists_starProjection_of_idempotent ha
    let q : Q.X ⟶ Q.X := p.asHom
    have idem : q ≫ q = q := congrArg End.asHom hp.isIdempotentElem
    have self : N.dagger.adjoint q = q := congrArg End.asHom hp.isSelfAdjoint.star_eq
    have pa : q ≫ Q.p = q := congrArg End.asHom hpa
    have ap : Q.p ≫ q = Q.p := congrArg End.asHom hap
    let P : DaggerKaroubi N.dagger := ⟨⟨Q.X, q, idem⟩, self⟩
    refine ⟨P, ⟨{
      hom := ⟨q, ?_⟩
      inv := ⟨Q.p, ?_⟩
      hom_inv_id := Karoubi.hom_ext _ _ pa
      inv_hom_id := Karoubi.hom_ext _ _ ap }⟩⟩
    · change q ≫ q ≫ Q.p = q
      rw [pa, idem]
    · change Q.p ≫ Q.p ≫ q = Q.p
      rw [ap, Q.idem]

/-- The completed projection envelope is equivalent to the ordinary Karoubi envelope. -/
def completedProjectionEquivalence : DaggerKaroubi N.dagger ≌ Karoubi N.Completed :=
  letI : (projectionProperty N.dagger).ι.IsEquivalence := {}
  (projectionProperty N.dagger).ι.asEquivalence

/-- The functor of the completed projection equivalence is the inclusion of projections. -/
@[simp]
theorem completedProjectionEquivalence_functor :
    N.completedProjectionEquivalence.functor = (projectionProperty N.dagger).ι := rfl

/-- `N.completedProjectionEquivalence.functor` is an additive functor. -/
instance completedProjectionEquivalence_functorAdditive : N.completedProjectionEquivalence.functor.Additive :=
  inferInstanceAs ((projectionProperty N.dagger).ι.Additive)

/-- `N.completedProjectionEquivalence.functor` is a `ℂ`-linear functor. -/
instance completedProjectionEquivalence_functorLinear : N.completedProjectionEquivalence.functor.Linear ℂ :=
  inferInstanceAs ((projectionProperty N.dagger).ι.Linear ℂ)

/-- The inverse of the projection equivalence is additive. -/
theorem completedProjectionEquivalence_inverseAdditive : N.completedProjectionEquivalence.inverse.Additive :=
  Equivalence.inverse_additive N.completedProjectionEquivalence

end Equivalence

section Monoidal

open MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [H : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance completedProjectionMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted H

/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance completedProjectionMonoidalPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive

/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance completedProjectionMonoidalLinear : MonoidalLinear ℂ N.Completed :=
  N.monoidal_completed_linear

/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance completedProjectionKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) :=
  IdempotentCompletion.monoidal

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance completedProjectionPropertyMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (monoidalDaggerCompleted D N H)

/-- `N.completedProjectionEquivalence.functor` is a monoidal functor. -/
instance completedProjectionEquivalence_functorMonoidal : N.completedProjectionEquivalence.functor.Monoidal :=
  inferInstanceAs ((projectionProperty N.dagger).ι.Monoidal)

/-- The inverse carries the completed tensor to the tensor on dagger corners. -/
@[instance_reducible]
def completedProjectionEquivalenceInverseMonoidal : N.completedProjectionEquivalence.inverse.Monoidal :=
  N.completedProjectionEquivalence.inverseMonoidal

end Monoidal

end SymPlGH.ComplexDagger.CStarNorm
