module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetry of the idempotent completion

The braiding of the base intertwines the two tensor idempotents
by naturality. Restricting the braiding to these corners preserves
both hexagons and the symmetry identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The tensor product of corner morphisms is a corner morphism. -/
theorem tensorHom_cornerHom {A B X Y : Karoubi C} {f : A.X ⟶ B.X} {g : X.X ⟶ Y.X}
    (hf : A.p ≫ f = f ≫ B.p) (hg : X.p ≫ g = g ≫ Y.p) :
    tensorHom (cornerHom f hf) (cornerHom g hg) =
      cornerHom (X := tensorObj A X) (Y := tensorObj B Y) (f ⊗ₘ g) (by
        change (A.p ⊗ₘ X.p) ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (B.p ⊗ₘ Y.p)
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf, hg]) := by
  apply Karoubi.hom_ext
  simp only [tensorHom_f, cornerHom_f]
  exact (tensorHom_comp_tensorHom A.p X.p f g).symm

theorem whiskerLeft_corner {X Y : Karoubi C} (A : Karoubi C) {f : X.X ⟶ Y.X}
    (hf : X.p ≫ f = f ≫ Y.p) :
    tensorHom (𝟙 A) (cornerHom f hf) =
      cornerHom (X := tensorObj A X) (Y := tensorObj A Y) (A.X ◁ f) (by
        change (A.p ⊗ₘ X.p) ≫ (A.X ◁ f) = (A.X ◁ f) ≫ (A.p ⊗ₘ Y.p)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, hf, Category.comp_id,
          Category.id_comp]) := by
  have identity : A.p ≫ 𝟙 A.X = 𝟙 A.X ≫ A.p := by simp
  have compared := tensorHom_cornerHom identity hf
  simpa only [cornerHom_id, id_tensorHom] using compared

theorem whiskerRight_corner {X Y : Karoubi C} (A : Karoubi C) {f : X.X ⟶ Y.X}
    (hf : X.p ≫ f = f ≫ Y.p) :
    tensorHom (cornerHom f hf) (𝟙 A) =
      cornerHom (X := tensorObj X A) (Y := tensorObj Y A) (f ▷ A.X) (by
        change (X.p ⊗ₘ A.p) ≫ (f ▷ A.X) = (f ▷ A.X) ≫ (Y.p ⊗ₘ A.p)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, hf, Category.comp_id,
          Category.id_comp]) := by
  have identity : A.p ≫ 𝟙 A.X = 𝟙 A.X ≫ A.p := by simp
  have compared := tensorHom_cornerHom hf identity
  simpa only [cornerHom_id, tensorHom_id] using compared

section Braided

variable [BraidedCategory C]

/-- The base braiding restricts to the prescribed tensor corners. -/
def crossingIso (X Y : Karoubi C) : tensorObj X Y ≅ tensorObj Y X :=
  cornerIso (β_ X.X Y.X) (BraidedCategory.braiding_naturality X.p Y.p)

/-- The Karoubi envelope inherits the braiding of its base. -/
@[instance_reducible]
def braided :
    letI := monoidal (C := C)
    BraidedCategory (Karoubi C) :=
  letI := monoidal (C := C)
  { braiding := crossingIso
    braiding_naturality_right := fun X {Y Z} f => by
      change tensorHom (𝟙 X) f ≫ (crossingIso X Z).hom =
        (crossingIso X Y).hom ≫ tensorHom f (𝟙 X)
      apply Karoubi.hom_ext
      simp only [crossingIso, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f, Karoubi.id_f]
      exact BraidedCategory.braiding_naturality X.p f.f
    braiding_naturality_left := fun {X Y} f Z => by
      change tensorHom f (𝟙 Z) ≫ (crossingIso Y Z).hom =
        (crossingIso X Z).hom ≫ tensorHom (𝟙 Z) f
      apply Karoubi.hom_ext
      simp only [crossingIso, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f, Karoubi.id_f]
      exact BraidedCategory.braiding_naturality f.f Z.p
    hexagon_forward := fun X Y Z => by
      change (associator X Y Z).hom ≫ (crossingIso X (tensorObj Y Z)).hom ≫ (associator Y Z X).hom =
        tensorHom (crossingIso X Y).hom (𝟙 Z) ≫ (associator Y X Z).hom ≫
          tensorHom (𝟙 Y) (crossingIso X Z).hom
      simp only [associator, crossingIso, cornerIso, whiskerLeft_corner, whiskerRight_corner]
      simp only [cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, BraidedCategory.hexagon_forward]
    hexagon_reverse := fun X Y Z => by
      change (associator X Y Z).inv ≫ (crossingIso (tensorObj X Y) Z).hom ≫ (associator Z X Y).inv =
        tensorHom (𝟙 X) (crossingIso Y Z).hom ≫ (associator X Z Y).inv ≫
          tensorHom (crossingIso X Z).hom (𝟙 Y)
      simp only [associator, crossingIso, cornerIso, whiskerLeft_corner, whiskerRight_corner]
      simp only [cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, BraidedCategory.hexagon_reverse] }

end Braided

variable [SymmetricCategory C]

/-- The Karoubi envelope is symmetric for the induced tensor structure. -/
@[instance_reducible]
def symmetric :
    letI := monoidal (C := C)
    SymmetricCategory (Karoubi C) :=
  letI := monoidal (C := C)
  { __ := braided
    symmetry := fun X Y => by
      change (crossingIso X Y).hom ≫ (crossingIso Y X).hom = 𝟙 (tensorObj X Y)
      simp only [crossingIso, cornerIso, cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, SymmetricCategory.symmetry, Category.comp_id, Karoubi.id_f] }

end SymPlGH.IdempotentCompletion
