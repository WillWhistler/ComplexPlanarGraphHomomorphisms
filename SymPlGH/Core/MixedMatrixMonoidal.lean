module

public import SymPlGH.Core.MixedMatrixDiagram
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Ordered mixed tensor words as a monoidal category

The tensor of two Hom matrices is their ordered Kronecker product.
The associators and unitors are precisely the corresponding basis
bijections. Their equations hold in the generated spans by
faithfulness of the matrix read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedMatrixCategory

open CategoryTheory
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {F : MixedMatrixAlphabet V A}

local notation "I[" X "]" => MixedMatrixWord.Index V A (MixedMatrixCategory.word X)
local notation "C" => MixedMatrixCategory F

/-- Concatenate the two original groups of factors. -/
def tensorObj (X Y : C) : C := ⟨.tensor X.word Y.word⟩

/-- The empty ordered word. -/
def unitObj (F : MixedMatrixAlphabet V A) : MixedMatrixCategory F := ⟨.empty⟩

/-- Juxtapose in the same order as the input and output words. -/
def tensorHom {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorObj X Z ⟶ tensorObj Y W :=
  ⟨read f ⊗ₖ read g, F.tensor_mem f.2 g.2⟩

theorem MixedMatrixMonoidal.tensorHom_identity (X Y : C) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext Matrix.one_kronecker_one
open MixedMatrixMonoidal

theorem MixedMatrixMonoidal.tensorHom_comp {X Y Z U V' W : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : U ⟶ V') (q : V' ⟶ W) :
    tensorHom (f ≫ g) (p ≫ q) = tensorHom f p ≫ tensorHom g q := by
  apply read_injective
  change ((read g * read f) ⊗ₖ (read q * read p)) =
    (read g ⊗ₖ read q) * (read f ⊗ₖ read p)
  rw [Matrix.mul_kronecker_mul]

def MixedMatrixMonoidal.isoOfEquivRead {X Y : C} (f : X ⟶ Y) (e : I[X] ≃ I[Y])
    (h : read f = ofEquiv e) : X ≅ Y where
  hom := f
  inv := adjoint f
  hom_inv_id := by
    apply read_injective
    change (read f)ᴴ * read f = 1
    rw [h, ofEquiv_adj, ofEquiv_trans]
    rw [show e.trans e.symm = Equiv.refl _ from Equiv.ext fun x => e.symm_apply_apply x]
    exact ofEquiv_refl
  inv_hom_id := by
    apply read_injective
    change read f * (read f)ᴴ = 1
    rw [h, ofEquiv_adj, ofEquiv_trans]
    rw [show e.symm.trans e = Equiv.refl _ from Equiv.ext fun x => e.apply_symm_apply x]
    exact ofEquiv_refl

/-- Rebracketing keeps each occupied factor unchanged. -/
def assocIso (X Y Z : C) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfEquivRead (ofDiagram (.associate X.word Y.word Z.word))
    (Equiv.prodAssoc I[X] I[Y] I[Z]) rfl

/-- The left unitor removes the empty coordinate. -/
def leftUnitIso (X : C) : tensorObj (unitObj F) X ≅ X :=
  isoOfEquivRead (ofDiagram (.leftUnit X.word)) (Equiv.uniqueProd I[X] Unit) rfl

/-- The right unitor removes the empty coordinate. -/
def rightUnitIso (X : C) : tensorObj X (unitObj F) ≅ X :=
  isoOfEquivRead (ofDiagram (.rightUnit X.word)) (Equiv.prodUnique I[X] Unit) rfl

theorem MixedMatrixMonoidal.assocIso_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (assocIso X' Y' Z').hom =
      (assocIso X Y Z).hom ≫ tensorHom f (tensorHom g h) := by
  apply read_injective
  change ofEquiv (Equiv.prodAssoc I[X'] I[Y'] I[Z']) * ((read f ⊗ₖ read g) ⊗ₖ read h) =
    (read f ⊗ₖ (read g ⊗ₖ read h)) * ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x,y,z⟩ ⟨⟨u,v⟩,w⟩
  exact mul_assoc _ _ _

theorem MixedMatrixMonoidal.leftUnitIso_natural {X Y : C} (f : X ⟶ Y) :
    tensorHom (𝟙 (unitObj F)) f ≫ (leftUnitIso Y).hom = (leftUnitIso X).hom ≫ f := by
  apply read_injective
  change ofEquiv (Equiv.uniqueProd I[Y] Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ read f) =
    read f * ofEquiv (Equiv.uniqueProd I[X] Unit)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y ⟨u,x⟩
  cases u
  change (1 : Matrix Unit Unit ℂ) () () * read f y x = read f y x
  rw [Matrix.one_apply_eq, one_mul]

theorem MixedMatrixMonoidal.rightUnitIso_natural {X Y : C} (f : X ⟶ Y) :
    tensorHom f (𝟙 (unitObj F)) ≫ (rightUnitIso Y).hom = (rightUnitIso X).hom ≫ f := by
  apply read_injective
  change ofEquiv (Equiv.prodUnique I[Y] Unit) * (read f ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
    read f * ofEquiv (Equiv.prodUnique I[X] Unit)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y ⟨x,u⟩
  cases u
  change read f y x * (1 : Matrix Unit Unit ℂ) () () = read f y x
  rw [Matrix.one_apply_eq, mul_one]

instance : MonoidalCategoryStruct C where
  tensorObj := tensorObj
  whiskerLeft := fun X {_ _} f => tensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj F
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

instance : MonoidalCategory C :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_identity)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocIso_natural)
    (leftUnitor_naturality := leftUnitIso_natural)
    (rightUnitor_naturality := rightUnitIso_natural)
    (pentagon := fun W X Y Z => by
      apply read_injective
      change (((1 : Matrix I[W] I[W] ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])) *
          ofEquiv (Equiv.prodAssoc I[W] (I[X] × I[Y]) I[Z])) *
          (ofEquiv (Equiv.prodAssoc I[W] I[X] I[Y]) ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)) =
        ofEquiv (Equiv.prodAssoc I[W] I[X] (I[Y] × I[Z])) *
          ofEquiv (Equiv.prodAssoc (I[W] × I[X]) I[Y] I[Z])
      rw [← ofEquiv_refl (X := I[W]), ← ofEquiv_refl (X := I[Z]), ofEquiv_prod, ofEquiv_prod,
        ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
      rfl)
    (triangle := fun X Y => by
      apply read_injective
      change ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd I[Y] Unit)) *
          ofEquiv (Equiv.prodAssoc I[X] Unit I[Y]) =
        ofEquiv (Equiv.prodUnique I[X] Unit) ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ)
      rw [← ofEquiv_refl (X := I[X]), ← ofEquiv_refl (X := I[Y]), ofEquiv_prod, ofEquiv_prod, ofEquiv_trans]
      rfl)

end SymPlGH.MixedMatrixCategory
