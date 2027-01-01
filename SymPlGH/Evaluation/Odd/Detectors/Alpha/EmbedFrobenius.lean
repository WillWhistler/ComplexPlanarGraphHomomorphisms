module

public import SymPlGH.Evaluation.Odd.Detectors.EmbedPair
public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# Frobenius algebras of one-summand objects of the matrix envelope (Section 44)

Section 44 (sums and ranges are formal; the chains `P` with their word inclusions, units and products
are arrows of the natural category): a special dagger
Frobenius algebra of `C` is one of its one-summand object in `Mat_ C`, with the same product and unit
as the single blocks (`embedFrobenius`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbF (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitF : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorF (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- A map between one-summand objects with one block. -/
def blockMap {X Y : Mat_ C} (f : ∀ i j, X.X i ⟶ Y.X j) : X ⟶ Y := fun i j => f i j

/-- **The Frobenius algebra of a one-summand object**, with the same product and unit. -/
def embedFrobenius (A : FrobeniusAlgebra d) : FrobeniusAlgebra (monoidalDagger d) where
  obj := (E).obj A.obj
  mul := blockMap (X := (E).obj A.obj ⊗ (E).obj A.obj) (Y := (E).obj A.obj) fun _ _ => A.mul
  unit := unitMap fun _ => A.unit
  mul_assoc := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, whiskerLeft_entry, id_entry, id_entry, assoc_hom_entry]
    change (A.mul ⊗ₘ 𝟙 A.obj) ≫ A.mul = (α_ A.obj A.obj A.obj).hom ≫ (𝟙 A.obj ⊗ₘ A.mul) ≫ A.mul
    rw [id_tensorHom, tensorHom_id]
    exact A.mul_assoc
  unit_mul := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, id_entry, leftUnitor_inv_entry, id_entry]
    change (λ_ A.obj).inv ≫ (A.unit ⊗ₘ 𝟙 A.obj) ≫ A.mul = 𝟙 A.obj
    rw [tensorHom_id]
    exact A.unit_mul
  mul_unit := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerLeft_entry, id_entry, rightUnitor_inv_entry, id_entry]
    change (ρ_ A.obj).inv ≫ (𝟙 A.obj ⊗ₘ A.unit) ≫ A.mul = 𝟙 A.obj
    rw [id_tensorHom]
    exact A.mul_unit
  special := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [monoidalDagger_adjoint_apply, id_entry]
    exact A.special
  frobenius := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerLeft_entry, whiskerRight_entry, id_entry, id_entry, assoc_inv_entry,
      monoidalDagger_adjoint_apply, monoidalDagger_adjoint_apply]
    change (𝟙 A.obj ⊗ₘ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ⊗ₘ 𝟙 A.obj) =
      A.mul ≫ d.adjoint A.mul
    rw [id_tensorHom, tensorHom_id]
    exact A.frobenius

end SymPlGH.Evaluation.Odd.Detectors.Envelope
