module

public import SymPlGH.Literature.CompactOpeningCompletedCornerLabels
public import SymPlGH.Literature.CompactOpeningCompletedPositive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Adjoint squares in the completed projection palette

The positive square root of a positive endomorphism supported by a
projection is supported by that same projection. Thus an adjoint square
has a square root in its original projection corner, and completing the
corners preserves this property.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory CategoryTheory.Idempotents ComplexDagger

private theorem exists_supported_sqrt {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p a : A) (pStar : star p = p) (support : a * p = a) (positive : 0 ≤ a) :
    ∃ s : A, star s = s ∧ s * s = a ∧ p * s * p = s := by
  let s := CFC.sqrt a
  have sStar : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq
  have sSquare : s * s = a := CFC.sqrt_mul_sqrt_self a positive
  have zero : star (s * (1 - p)) * (s * (1 - p)) = 0 := by
    calc
      star (s * (1 - p)) * (s * (1 - p)) = (1 - p) * ((s * s) * (1 - p)) := by
        simp only [star_mul, star_sub, star_one, pStar, sStar, mul_assoc]
      _ = 0 := by rw [sSquare, mul_sub, mul_one, support, sub_self, mul_zero]
  have sRight : s * p = s := by
    have complement := star_mul_self_eq_zero.mp zero
    rw [mul_sub, mul_one, sub_eq_zero] at complement
    exact complement.symm
  have sLeft : p * s = s := by
    simpa only [star_mul, pStar, sStar] using congrArg star sRight
  exact ⟨s, sStar, sSquare, by rw [sLeft, sRight]⟩

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d)

local notation "P" => DaggerKaroubi N.dagger
local notation "M" => completedProjectionNorm N

/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance projectionPositiveLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ

noncomputable local instance (X : C) : CStarAlgebra (N.CompletedEnd X) :=
  N.completedEndCStarAlgebra X

noncomputable local instance (X : C) : PartialOrder (N.CompletedEnd X) :=
  CStarAlgebra.spectralOrder _

local instance (X : C) : StarOrderedRing (N.CompletedEnd X) :=
  CStarAlgebra.spectralOrderedRing _

variable (squares : ∀ {X Y : N.Completed} (f : X ⟶ Y),
  ∃ g : X ⟶ X, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
private theorem projection_adjointSquare_exists {X Y : P} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ (DaggerKaroubi.dagger N.dagger).adjoint f =
      g ≫ (DaggerKaroubi.dagger N.dagger).adjoint g := by
  let U : C := X.obj.X
  let p : N.CompletedEnd U := End.of X.obj.p
  let f₀ := DaggerKaroubi.underlying N.dagger f
  let a : N.CompletedEnd U := End.of (f₀ ≫ N.dagger.adjoint f₀)
  have pStar : star p = p := End.ext X.property
  have support : a * p = a := by
    apply End.ext
    change X.obj.p ≫ f₀ ≫ N.dagger.adjoint f₀ = f₀ ≫ N.dagger.adjoint f₀
    rw [← Category.assoc, Karoubi.p_comp f.hom]
  have positive : 0 ≤ a := by
    obtain ⟨g, hg⟩ := squares f₀
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨End.of g, End.ext hg⟩
  obtain ⟨s, sStar, sSquare, corner⟩ := exists_supported_sqrt p a pStar support positive
  have supported : X.obj.p ≫ s.asHom ≫ X.obj.p = s.asHom := congrArg End.asHom corner
  let g : X ⟶ X := ObjectProperty.homMk (⟨s.asHom, supported⟩ : X.obj ⟶ X.obj)
  refine ⟨g, DaggerKaroubi.underlying_injective N.dagger ?_⟩
  change f₀ ≫ N.dagger.adjoint f₀ = s.asHom ≫ N.dagger.adjoint s.asHom
  have adjoint : N.dagger.adjoint s.asHom = s.asHom := congrArg End.asHom sStar
  rw [adjoint]
  exact (congrArg End.asHom sSquare).symm

include squares in
/-- The completed projection palette inherits the adjoint-square
property of the ambient completed category. -/
theorem completedProjection_adjointSquare_exists {X Y : (M).Completed} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g := by
  obtain ⟨f₀, rfl⟩ := DaggerKaroubi.completedNorm_map_surjective N (show P from X) (show P from Y) f
  obtain ⟨g, hg⟩ := projection_adjointSquare_exists N squares f₀
  refine ⟨(M).toCompleted.map g, ?_⟩
  change (M).completedComp ((M).embed f₀) ((M).completedAdjoint ((M).embed f₀)) =
    (M).completedComp ((M).embed g) ((M).completedAdjoint ((M).embed g))
  rw [(M).completedAdjoint_embed, (M).completedAdjoint_embed, (M).completedComp_embed,
    (M).completedComp_embed, hg]

end SymPlGH.CompactOpening
