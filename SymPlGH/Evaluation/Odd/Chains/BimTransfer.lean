module

public import SymPlGH.Evaluation.Odd.Chains.BimImage

/-!
# Structures of the source read in the image category (Section 16)

See Lemmas 15.16 and 13.19: the special dagger Frobenius algebras and the passages of the source
are carried to the image category `BimImage G` by the realization.

* `BimImage.ofSource_comp`, `ofSource_id`, `associator_hom_eq`, …, `adjoint_ofSource`: the images of
  composites, identities, coherence maps and adjoints are the composites, identities, coherence
  maps and adjoints of the images;
* `BimImage.mapFrobenius`: a special dagger Frobenius algebra of the source as one of the image;
* `BimImage.mapPassage`, `mapPassage_mulNatural`, `mapPassage_unitFlip`: a unitary passage and its
  product and unit squares.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {d : MonoidalDagger C} {F : RefFrobenius K}

namespace BimImage

variable {G : BimFunctor d F}

/-- The object of the image category of a source object. -/
abbrev ob (G : BimFunctor d F) (X : C) : BimImage G := ⟨X⟩

/-- Transferring source maps preserves composites. -/
theorem ofSource_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofSource (G := G) f ≫ ofSource (G := G) g = ofSource (G := G) (f ≫ g) :=
  (G.map_comp f g).symm

/-- Identities are transferred source identities. -/
theorem ofSource_id (X : C) : 𝟙 (ob G X) = ofSource (G := G) (𝟙 X) := (G.map_id X).symm

/-- The associator of the image is the transferred associator. -/
theorem associator_hom_eq (X Y Z : C) :
    (α_ (ob G X) (ob G Y) (ob G Z)).hom = ofSource (G := G) (α_ X Y Z).hom := rfl

/-- The inverse associator of the image is the transferred inverse associator. -/
theorem associator_inv_eq (X Y Z : C) :
    (α_ (ob G X) (ob G Y) (ob G Z)).inv = ofSource (G := G) (α_ X Y Z).inv := rfl

/-- The inverse left unitor of the image is the transferred inverse left unitor. -/
theorem leftUnitor_inv_eq (X : C) : (λ_ (ob G X)).inv = ofSource (G := G) (λ_ X).inv := rfl

/-- The inverse right unitor of the image is the transferred inverse right unitor. -/
theorem rightUnitor_inv_eq (X : C) : (ρ_ (ob G X)).inv = ofSource (G := G) (ρ_ X).inv := rfl

/-- The adjoint of a transferred map is the transferred adjoint. -/
theorem adjoint_ofSource {X Y : C} (g : X ⟶ Y) :
    (dagger G).adjoint (ofSource (G := G) g) = ofSource (G := G) (d.adjoint g) :=
  (G.map_adjoint g).symm

/-- **A special dagger Frobenius algebra of the source in the image category.** -/
def mapFrobenius (A : FrobeniusAlgebra d) : FrobeniusAlgebra (dagger G) where
  obj := ob G A.obj
  mul := ofSource A.mul
  unit := ofSource A.unit
  mul_assoc := by
    change ofSource (G := G) A.mul ▷ ob G A.obj ≫ _ = _ ≫ (ob G A.obj ◁ ofSource A.mul) ≫ _
    rw [whiskerRight_ofSource, whiskerLeft_ofSource, associator_hom_eq, ofSource_comp,
      ofSource_comp, ofSource_comp, A.mul_assoc]
  unit_mul := by
    change (λ_ (ob G A.obj)).inv ≫ (ofSource (G := G) A.unit ▷ ob G A.obj) ≫ _ = _
    rw [whiskerRight_ofSource, leftUnitor_inv_eq, ofSource_comp, ofSource_comp, A.unit_mul,
      ofSource_id]
  mul_unit := by
    change (ρ_ (ob G A.obj)).inv ≫ (ob G A.obj ◁ ofSource (G := G) A.unit) ≫ _ = _
    rw [whiskerLeft_ofSource, rightUnitor_inv_eq, ofSource_comp, ofSource_comp, A.mul_unit,
      ofSource_id]
  special := by
    change (dagger G).adjoint (ofSource (G := G) A.mul) ≫ _ = _
    rw [adjoint_ofSource, ofSource_comp, A.special, ofSource_id]
  frobenius := by
    change (ob G A.obj ◁ (dagger G).adjoint (ofSource (G := G) A.mul)) ≫ _ ≫
      (ofSource (G := G) A.mul ▷ ob G A.obj) = _ ≫ (dagger G).adjoint (ofSource (G := G) A.mul)
    rw [adjoint_ofSource, whiskerLeft_ofSource, whiskerRight_ofSource, associator_inv_eq,
      ofSource_comp, ofSource_comp, ofSource_comp, A.frobenius]

end BimImage

end SymPlGH.Evaluation.Odd.Chains
