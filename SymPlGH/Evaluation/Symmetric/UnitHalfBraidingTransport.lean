module

public import SymPlGH.Evaluation.Symmetric.CompletedHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.QuotientHalfBraiding
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom

/-!
# The carried half-braidings of the unit are the half-braidings of the unit

See Lemma 17.16. The completion of the Hom spaces,
the trivial projection corner and a monoidal quotient carry the half-braiding of the unit of the centre to the
half-braiding of the unit of the centre (`CStarNorm.completedHalfBraiding_unit`, `cornerHalfBraiding_unit`,
`quotientHalfBraiding_unit`), so the identity of the unit is central for the two
(`CStarNorm.completed_unit_central`, `cornerHalfBraiding_unit_central`). Completion and corners respect equal
braidings (`CStarNorm.completedHalfBraiding_congr`, `cornerHalfBraiding_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {D : MonoidalDagger C} (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

attribute [local instance] completedHalfBraidingMonoidal completedHalfBraidingPreadditive
  completedHalfBraidingLinear

/-- **The completed half-braiding of the unit is the half-braiding of the unit.** -/
theorem completedHalfBraiding_unit (U : N.Completed) :
    ((N.completedHalfBraiding (𝟙_ (Center C)).2).β U).hom = ((𝟙_ (Center N.Completed)).2.β U).hom := by
  let u : C := U
  change N.toCompleted.map ((λ_ u).hom ≫ (ρ_ u).inv) = N.toCompleted.map (λ_ u).hom ≫ N.toCompleted.map (ρ_ u).inv
  exact N.toCompleted.map_comp _ _

end SymPlGH.ComplexDagger.CStarNorm

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

section Corner

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

attribute [local instance] projectionHBKaroubiLinear projectionHBKaroubiMonoidal projectionHBKaroubiPreadditive
  projectionHBKaroubiMonoidalLinear projectionHBMonoidal

/-- **The corner half-braiding of the unit is the half-braiding of the unit.** -/
theorem cornerHalfBraiding_unit (U : DaggerKaroubi D.toComplexDagger) :
    ((cornerHalfBraiding D (𝟙_ (Center C)).2).β U).hom =
      ((𝟙_ (Center (DaggerKaroubi D.toComplexDagger))).2.β U).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rw [cornerHalfBraiding_β_f]
  change _ = ((𝟙 (𝟙_ C) ⊗ₘ U.obj.p) ≫ (λ_ U.obj.X).hom) ≫ (U.obj.p ≫ (ρ_ U.obj.X).inv)
  change (𝟙_ C ◁ U.obj.p) ≫ (λ_ U.obj.X).hom ≫ (ρ_ U.obj.X).inv = _
  rw [id_tensorHom, Category.assoc, leftUnitor_naturality_assoc, leftUnitor_naturality_assoc,
    ← Category.assoc U.obj.p U.obj.p, U.obj.idem]

/-- **Corner half-braidings of half-braidings with the same braidings have the same braidings.** -/
theorem cornerHalfBraiding_congr {Z : C} {b₁ b₂ : HalfBraiding Z} (h : ∀ W, (b₁.β W).hom = (b₂.β W).hom)
    (U : DaggerKaroubi D.toComplexDagger) :
    ((cornerHalfBraiding D b₁).β U).hom = ((cornerHalfBraiding D b₂).β U).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rw [cornerHalfBraiding_β_f, cornerHalfBraiding_β_f, h]

end Corner

section Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C)
  [stable : CategoryTheory.Quotient.WhiskerStable r]

attribute [local instance] CategoryTheory.Quotient.quotientHBMonoidal

/-- **The quotient half-braiding of the unit is the half-braiding of the unit.** -/
theorem quotientHalfBraiding_unit (U : CategoryTheory.Quotient r) :
    ((CategoryTheory.Quotient.quotientHalfBraiding r (𝟙_ (Center C)).2).β U).hom =
      ((𝟙_ (Center (CategoryTheory.Quotient r))).2.β U).hom :=
  (CategoryTheory.Quotient.functor r).map_comp _ _

end Quotient

end SymPlGH.Evaluation.Symmetric
