module

public import SymPlGH.Core.Matrix.MatrixEnvelopeMonoidal
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The original category embeds monoidally into its matrix sums

The embedding uses one summand per object. Its tensorator only
removes the two redundant singleton addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory
open scoped Classical

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

local notation "E" => Mat_.embedding C

set_option backward.isDefEq.respectTransparency.types false

local instance (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

local instance : Unique (unit : Mat_ C).ι := inferInstanceAs (Unique Unit)

local instance (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- Removing the pair of singleton summand addresses. -/
def embeddingTensorIso (X Y : C) : (E).obj X ⊗ (E).obj Y ≅ (E).obj (X ⊗ Y) :=
  routeIso (Equiv.prodUnique Unit Unit) (fun _ => Iso.refl _)

omit [MonoidalPreadditive C] in
/-- The tensor comparison of the embedding into matrix sums has the identity of `X ⊗ Y` as its
    single entry. -/
@[simp]
theorem embeddingTensorIso_hom_apply (X Y : C) (i : Unit × Unit) (j : Unit) :
    ((embeddingTensorIso X Y).hom : Mat_.Hom ((E).obj X ⊗ (E).obj Y) ((E).obj (X ⊗ Y))) i j =
      𝟙 (X ⊗ Y) := by
  obtain rfl : j = (Equiv.prodUnique Unit Unit) i := Subsingleton.elim _ _
  exact route_apply (X := (E).obj X ⊗ (E).obj Y) (Y := (E).obj (X ⊗ Y))
    (Equiv.prodUnique Unit Unit) (fun _ => 𝟙 _) i

/-- The one-summand embedding has the same tensor operations. -/
def embeddingCoreMonoidal : (E).CoreMonoidal where
  εIso := Iso.refl _
  μIso := embeddingTensorIso
  μIso_hom_natural_left f X := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply]
    have read : ∀ i j : Unit, (𝟙 ((E).obj X) : Mat_.Hom ((E).obj X) ((E).obj X)) i j = 𝟙 X := by
      intro i j
      obtain rfl : i = j := Subsingleton.elim _ _
      exact Mat_.id_apply_self ((E).obj X) i
    change (f ⊗ₘ (𝟙 ((E).obj X) : Mat_.Hom ((E).obj X) ((E).obj X)) () ()) ≫ 𝟙 _ =
      𝟙 _ ≫ (f ▷ X)
    erw [read, MonoidalCategory.tensorHom_id, Category.comp_id, Category.id_comp]
    rfl
  μIso_hom_natural_right X f := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply]
    have read : ∀ i j : Unit, (𝟙 ((E).obj X) : Mat_.Hom ((E).obj X) ((E).obj X)) i j = 𝟙 X := by
      intro i j
      obtain rfl : i = j := Subsingleton.elim _ _
      exact Mat_.id_apply_self ((E).obj X) i
    change ((𝟙 ((E).obj X) : Mat_.Hom ((E).obj X) ((E).obj X)) () () ⊗ₘ f) ≫ 𝟙 _ =
      𝟙 _ ≫ X ◁ f
    erw [read, id_tensorHom, Category.comp_id, Category.id_comp]
    rfl
  associativity X Y Z := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩ ⟨⟩
    simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply]
    change (((embeddingTensorIso X Y).hom : Mat_.Hom _ _) ((),()) () ⊗ₘ
        (𝟙 ((E).obj Z) : Mat_.Hom _ _) () ()) ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
      ((α_ ((E).obj X) ((E).obj Y) ((E).obj Z)).hom : Mat_.Hom _ _) (((),()),()) ((),(),()) ≫
        ((𝟙 ((E).obj X) : Mat_.Hom _ _) () () ⊗ₘ
          ((embeddingTensorIso Y Z).hom : Mat_.Hom _ _) ((),()) ()) ≫ 𝟙 _
    erw [embeddingTensorIso_hom_apply, embeddingTensorIso_hom_apply, Mat_.id_apply_self,
      Mat_.id_apply_self, id_tensorHom_id, id_tensorHom_id]
    erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    exact (route_apply (X := ((E).obj X ⊗ (E).obj Y) ⊗ (E).obj Z) (Y := (E).obj X ⊗ ((E).obj Y ⊗ (E).obj Z))
      (Equiv.prodAssoc Unit Unit Unit) (fun _ => (α_ X Y Z).hom) (((),()),())).symm
  left_unitality X := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply]
    change ((λ_ ((E).obj X)).hom : Mat_.Hom _ _) ((),()) () =
      ((𝟙 (unit : Mat_ C) : Mat_.Hom _ _) () () ⊗ₘ (𝟙 ((E).obj X) : Mat_.Hom _ _) () ()) ≫
        𝟙 _ ≫ (λ_ X).hom
    erw [Mat_.id_apply_self, Mat_.id_apply_self, id_tensorHom_id, Category.id_comp, Category.id_comp]
    exact route_apply (X := unit ⊗ (E).obj X) (Y := (E).obj X) (Equiv.uniqueProd Unit Unit)
      (fun _ => (λ_ X).hom) ((),())
  right_unitality X := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply]
    change ((ρ_ ((E).obj X)).hom : Mat_.Hom _ _) ((),()) () =
      ((𝟙 ((E).obj X) : Mat_.Hom _ _) () () ⊗ₘ (𝟙 (unit : Mat_ C) : Mat_.Hom _ _) () ()) ≫
        𝟙 _ ≫ (ρ_ X).hom
    erw [Mat_.id_apply_self, Mat_.id_apply_self, id_tensorHom_id, Category.id_comp, Category.id_comp]
    exact route_apply (X := (E).obj X ⊗ unit) (Y := (E).obj X) (Equiv.prodUnique Unit Unit)
      (fun _ => (ρ_ X).hom) ((),())

instance : (E).Monoidal := embeddingCoreMonoidal.toMonoidal

end SymPlGH.MatrixEnvelope
