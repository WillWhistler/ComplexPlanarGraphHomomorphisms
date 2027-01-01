module

public import SymPlGH.Literature.RightTensorCurl
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The adjoint of the dagger curl

See Theorem 13.32. With a unitary braiding, the adjoint of the curl of a cup and its
adjoint cap is the curl through the inverse crossing (`adjoint_rightTensorCurl`). When the
self-crossing is an involution, as on a transparent object, the curl is self-adjoint
(`rightTensorCurl_selfAdjoint`), and a unitary self-adjoint curl squares to the identity
(`sq_of_unitary_selfAdjoint`). A balanced curl of unitary factors is unitary
(`balanced_unitary`), and so is the compression of a unitary by a projection on its range
(`compression_unitary`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] (d : MonoidalDagger C)

omit [BraidedCategory C] in
/-- **The adjoint of the curl is the curl through the inverse crossing.** -/
theorem adjoint_rightTensorCurl {X D : C} (c : 𝟙_ C ⟶ X ⊗ D) (g : X ⊗ X ⟶ X ⊗ X) :
    d.adjoint (rightTensorCurl c (d.adjoint c) g) = rightTensorCurl c (d.adjoint c) (d.adjoint g) := by
  have ai : ∀ A B E : C, d.adjoint (α_ A B E).inv = (α_ A B E).hom := fun A B E => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have ri : ∀ A : C, d.adjoint (ρ_ A).inv = (ρ_ A).hom := fun A => by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  simp only [rightTensorCurl, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, d.adjoint_rightUnitor, ai, ri, d.adjoint_adjoint, Category.assoc]

/-- **An involutive unitary self-crossing makes the curl self-adjoint.** -/
theorem rightTensorCurl_selfAdjoint {X D : C} (c : 𝟙_ C ⟶ X ⊗ D)
    (unitary : d.adjoint (β_ X X).hom = (β_ X X).inv)
    (involutive : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _) :
    d.adjoint (rightTensorCurl c (d.adjoint c) (β_ X X).hom) =
      rightTensorCurl c (d.adjoint c) (β_ X X).hom := by
  rw [adjoint_rightTensorCurl, unitary]
  congr 1
  rw [← Category.comp_id (β_ X X).inv, ← involutive, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- **A unitary self-adjoint endomorphism squares to the identity.** -/
theorem sq_of_unitary_selfAdjoint {X : C} (f : X ⟶ X) (self : d.adjoint f = f)
    (unitary : f ≫ d.adjoint f = 𝟙 X) : f ≫ f = 𝟙 X := by
  rw [self] at unitary
  exact unitary

omit [BraidedCategory C] in
/-- **The compression of a unitary by a projection is unitary on the range.** -/
theorem compression_unitary {X : C} (p θ : X ⟶ X) (self : d.adjoint p = p) (idem : p ≫ p = p)
    (unitary : θ ≫ d.adjoint θ = 𝟙 X) : (p ≫ θ) ≫ d.adjoint (p ≫ θ) = p := by
  rw [d.adjoint_comp, self, Category.assoc, reassoc_of% unitary, idem]

/-- **A balanced curl of unitary factors is unitary** when the braiding is unitary. -/
theorem balanced_unitary (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    {X Y : C} {s : X ⟶ X} {t : Y ⟶ Y} (hs : s ≫ d.adjoint s = 𝟙 X)
    (ht : t ≫ d.adjoint t = 𝟙 Y) :
    (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (s ⊗ₘ t)) ≫
      d.adjoint (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (s ⊗ₘ t)) = 𝟙 _ := by
  have tens : d.adjoint (s ⊗ₘ t) = d.adjoint s ⊗ₘ d.adjoint t := by
    rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
    exact (tensorHom_def' (d.adjoint s) (d.adjoint t)).symm
  rw [d.adjoint_comp, d.adjoint_comp, tens, unitaryBraiding, unitaryBraiding]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hs, ht, id_tensorHom_id,
    Category.id_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

end SymPlGH.Tensor.Symmetry
