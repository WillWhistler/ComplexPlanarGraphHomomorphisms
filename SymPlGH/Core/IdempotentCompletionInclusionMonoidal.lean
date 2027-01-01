module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal inclusion into the idempotent completion

The inclusion equips every object with its identity idempotent.
Its comparison maps are identities on the original tensor carriers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The tensor of two identity corners has the same carrier and
projector as the identity corner of the tensor. -/
def includeTensorIso (X Y : C) :
    tensorObj ((toKaroubi C).obj X) ((toKaroubi C).obj Y) ≅ (toKaroubi C).obj (X ⊗ Y) :=
  cornerIso (Iso.refl (X ⊗ Y)) (by
    change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)
    rw [id_tensorHom_id])

/-- The forward map of the tensor comparison of the inclusion is the identity of `X ⊗ Y`. -/
@[simp]
theorem includeTensorIso_hom_f (X Y : C) : (includeTensorIso X Y).hom.f = 𝟙 (X ⊗ Y) := by
  change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) = _
  rw [id_tensorHom_id, Category.comp_id]

/-- The inverse map of the tensor comparison of the inclusion is the identity of `X ⊗ Y`. -/
@[simp]
theorem includeTensorIso_inv_f (X Y : C) : (includeTensorIso X Y).inv.f = 𝟙 (X ⊗ Y) :=
  Category.comp_id _

/-- Inclusion by the identity idempotent preserves the tensor and
unit with identity underlying comparisons. -/
def includeCoreMonoidal :
    letI := monoidal (C := C)
    (toKaroubi C).CoreMonoidal :=
  letI := monoidal (C := C)
  { εIso := Iso.refl _
    μIso := includeTensorIso
    μIso_hom_natural_left := fun {X Y} f Z => by
      apply Karoubi.hom_ext
      change (f ⊗ₘ 𝟙 Z) ≫ (includeTensorIso Y Z).hom.f =
        (includeTensorIso X Z).hom.f ≫ f ▷ Z
      simp only [includeTensorIso_hom_f, Category.comp_id, tensorHom_id]
      exact (Category.id_comp _).symm
    μIso_hom_natural_right := fun {X Y} Z f => by
      apply Karoubi.hom_ext
      change (𝟙 Z ⊗ₘ f) ≫ (includeTensorIso Z Y).hom.f =
        (includeTensorIso Z X).hom.f ≫ Z ◁ f
      simp only [includeTensorIso_hom_f, Category.comp_id, id_tensorHom]
      exact (Category.id_comp _).symm
    associativity := fun X Y Z => by
      apply Karoubi.hom_ext
      change ((includeTensorIso X Y).hom.f ⊗ₘ 𝟙 Z) ≫
          (includeTensorIso (X ⊗ Y) Z).hom.f ≫ (α_ X Y Z).hom =
        (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ X Y Z).hom) ≫
          (𝟙 X ⊗ₘ (includeTensorIso Y Z).hom.f) ≫ (includeTensorIso X (Y ⊗ Z)).hom.f
      simp only [includeTensorIso_hom_f, id_tensorHom_id, Category.id_comp, Category.comp_id]
      exact (congrArg (fun f : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z =>
        f ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom) (id_tensorHom_id (X ⊗ Y) Z)).trans
        (by simp only [Category.id_comp])
    left_unitality := fun X => by
      apply Karoubi.hom_ext
      change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom =
        (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (includeTensorIso (𝟙_ C) X).hom.f ≫ (λ_ X).hom
      simp only [includeTensorIso_hom_f, Category.id_comp]
    right_unitality := fun X => by
      apply Karoubi.hom_ext
      change (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom =
        (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ (includeTensorIso X (𝟙_ C)).hom.f ≫ (ρ_ X).hom
      simp only [includeTensorIso_hom_f, Category.id_comp] }

/-- The inclusion into the chosen monoidal idempotent completion. -/
@[instance_reducible]
def includeMonoidal :
    letI := monoidal (C := C)
    (toKaroubi C).Monoidal :=
  letI := monoidal (C := C)
  (includeCoreMonoidal (C := C)).toMonoidal

end SymPlGH.IdempotentCompletion
