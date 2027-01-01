module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Finite coordinate spaces

The ℂ-linear monoidal dagger category in which (Section 13)
calculates in coordinates: objects are finite index types, arrows are
complex matrices acting on columns, the tensor product is the Kronecker
product and the dagger is the conjugate transpose. Associators and unitors
are the permutation matrices of the canonical reindexings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Matrix
open scoped Matrix Kronecker

/-- A finite coordinate space: a finite index type of its basis. -/
structure Coord : Type 1 where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]

attribute [instance] Coord.fin Coord.dec

namespace Coord

instance : Category.{0} Coord where
  Hom X Y := Matrix Y.ι X.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix Z.ι Y.ι ℂ from g) * (show Matrix Y.ι X.ι ℂ from f)
  id_comp _ := Matrix.mul_one _
  comp_id _ := Matrix.one_mul _
  assoc _ _ _ := (Matrix.mul_assoc _ _ _).symm

/-- An arrow as its matrix. -/
def mat {X Y : Coord} (f : X ⟶ Y) : Matrix Y.ι X.ι ℂ := f

/-- A matrix as an arrow. -/
def ofMat {X Y : Coord} (M : Matrix Y.ι X.ι ℂ) : X ⟶ Y := M

/-- The matrix of the morphism built from a matrix `M` is `M`. -/
@[simp] theorem mat_ofMat {X Y : Coord} (M : Matrix Y.ι X.ι ℂ) : mat (ofMat (X := X) M) = M := rfl
/-- The morphism built from the matrix of `f` is `f`. -/
@[simp] theorem ofMat_mat {X Y : Coord} (f : X ⟶ Y) : ofMat (mat f) = f := rfl

/-- Two morphisms of coordinate spaces with the same matrix are equal. -/
@[ext] theorem hom_ext {X Y : Coord} {f g : X ⟶ Y} (h : mat f = mat g) : f = g := h

/-- The matrix of a composite is the product of the matrices, in reverse order. -/
@[simp] theorem mat_comp {X Y Z : Coord} (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat g * mat f := rfl
/-- The matrix of an identity morphism is the identity matrix. -/
@[simp] theorem mat_id (X : Coord) : mat (𝟙 X) = 1 := rfl

instance (X Y : Coord) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (Matrix Y.ι X.ι ℂ))
instance (X Y : Coord) : Module ℂ (X ⟶ Y) := inferInstanceAs (Module ℂ (Matrix Y.ι X.ι ℂ))

/-- The matrix of a sum of morphisms is the sum of their matrices. -/
@[simp] theorem mat_add {X Y : Coord} (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl
/-- The matrix of the zero morphism is the zero matrix. -/
@[simp] theorem mat_zero {X Y : Coord} : mat (0 : X ⟶ Y) = 0 := rfl
/-- The matrix of a scalar multiple of a morphism is the scalar multiple of its matrix. -/
@[simp] theorem mat_smul {X Y : Coord} (c : ℂ) (f : X ⟶ Y) : mat (c • f) = c • mat f := rfl
/-- The matrix of a negated morphism is the negated matrix. -/
@[simp] theorem mat_neg {X Y : Coord} (f : X ⟶ Y) : mat (-f) = -mat f := rfl
/-- The matrix of a difference of morphisms is the difference of their matrices. -/
@[simp] theorem mat_sub {X Y : Coord} (f g : X ⟶ Y) : mat (f - g) = mat f - mat g := rfl

instance : Preadditive Coord where
  add_comp _ _ _ f f' g := by ext1; simp [Matrix.mul_add]
  comp_add _ _ _ f g g' := by ext1; simp [Matrix.add_mul]

instance : Linear ℂ Coord where
  smul_comp _ _ _ c f g := by ext1; simp
  comp_smul _ _ _ f c g := by ext1; simp

/-- The permutation matrix of a reindexing. -/
def permMatrix {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℂ :=
  fun b a => if b = e a then 1 else 0

/-- Left multiplication by the permutation matrix of `e` reindexes the rows along `e.symm`. -/
theorem permMatrix_mul {α β γ : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) (M : Matrix α γ ℂ) :
    permMatrix e * M = M.submatrix e.symm id := by
  ext b c
  simp only [Matrix.mul_apply, permMatrix, ite_mul, one_mul, zero_mul, submatrix_apply, id]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    have hb : ¬ b = e a := by intro hb; apply ha; rw [hb]; simp
    simp [hb]
  · simp

/-- Right multiplication by the permutation matrix of `e` reindexes the columns along `e`. -/
theorem mul_permMatrix {α β γ : Type} [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix γ β ℂ) :
    M * permMatrix e = M.submatrix id e := by
  ext c a
  simp only [Matrix.mul_apply, permMatrix, mul_ite, mul_one, mul_zero, submatrix_apply, id]
  simp

/-- The adjoint of the permutation matrix of `e` is the permutation matrix of `e.symm`. -/
theorem permMatrix_conjTranspose {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (permMatrix e)ᴴ = permMatrix e.symm := by
  ext a b
  simp only [conjTranspose_apply, permMatrix]
  by_cases h : b = e a
  · subst h; simp
  · have h2 : ¬ a = e.symm b := by intro h'; apply h; rw [h']; simp
    simp [h, h2]

/-- The permutation matrix of `e` times that of `e.symm` is the identity. -/
theorem permMatrix_mul_symm {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    permMatrix e * permMatrix e.symm = 1 := by
  rw [permMatrix_mul]
  ext b b'
  simp only [submatrix_apply, permMatrix, id, Matrix.one_apply]
  by_cases h : b = b'
  · subst h; simp
  · have h2 : ¬ e.symm b = e.symm b' := by intro h'; apply h; simpa using h'
    simp [h, h2]

/-- The permutation matrix of `e.symm` times that of `e` is the identity. -/
theorem permMatrix_symm_mul {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    permMatrix e.symm * permMatrix e = 1 := by
  simpa using permMatrix_mul_symm e.symm

/-- Permutation matrices multiply as their equivalences compose. -/
theorem permMatrix_mul_permMatrix {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (e : β ≃ γ) (f : α ≃ β) : permMatrix e * permMatrix f = permMatrix (f.trans e) := by
  rw [permMatrix_mul]
  ext c a
  simp only [submatrix_apply, permMatrix, id, Equiv.trans_apply]
  by_cases h : c = e (f a)
  · subst h; simp
  · have h2 : ¬ e.symm c = f a := by intro h'; apply h; rw [← h']; simp
    simp [h, h2]

/-- The Kronecker product of an identity with a permutation matrix is the permutation matrix of the
    product equivalence. -/
theorem one_kronecker_permMatrix {α β γ : Type} [DecidableEq α] [DecidableEq γ] (e : β ≃ γ) :
    (1 : Matrix α α ℂ) ⊗ₖ permMatrix e = permMatrix (Equiv.prodCongr (Equiv.refl α) e) := by
  ext ⟨x, c⟩ ⟨x', b⟩
  by_cases hx : x = x' <;> by_cases hc : c = e b <;> simp [kroneckerMap_apply, permMatrix, Matrix.one_apply, hx, hc]

/-- The Kronecker product of a permutation matrix with an identity is the permutation matrix of the
    product equivalence. -/
theorem permMatrix_kronecker_one {α β γ : Type} [DecidableEq α] [DecidableEq γ] (e : β ≃ γ) :
    permMatrix e ⊗ₖ (1 : Matrix α α ℂ) = permMatrix (Equiv.prodCongr e (Equiv.refl α)) := by
  ext ⟨c, x⟩ ⟨b, x'⟩
  by_cases hx : x = x' <;> by_cases hc : c = e b <;> simp [kroneckerMap_apply, permMatrix, Matrix.one_apply, hx, hc]

/-- The tensor product of coordinate spaces. -/
abbrev tensor (X Y : Coord) : Coord := ⟨X.ι × Y.ι⟩

/-- The unit coordinate space. -/
abbrev unit : Coord := ⟨PUnit⟩

/-- An isomorphism from a reindexing. -/
def permIso (X Y : Coord) (e : X.ι ≃ Y.ι) : X ≅ Y where
  hom := ofMat (permMatrix e)
  inv := ofMat (permMatrix e.symm)
  hom_inv_id := by ext1; exact permMatrix_symm_mul e
  inv_hom_id := by ext1; exact permMatrix_mul_symm e

instance : MonoidalCategoryStruct Coord where
  tensorObj := tensor
  whiskerLeft X _ _ f := ofMat ((1 : Matrix X.ι X.ι ℂ) ⊗ₖ mat f)
  whiskerRight f Y := ofMat (mat f ⊗ₖ (1 : Matrix Y.ι Y.ι ℂ))
  tensorHom f g := ofMat (mat f ⊗ₖ mat g)
  tensorUnit := unit
  associator X Y Z := permIso (tensor (tensor X Y) Z) (tensor X (tensor Y Z)) (Equiv.prodAssoc _ _ _)
  leftUnitor X := permIso (tensor unit X) X (Equiv.punitProd _)
  rightUnitor X := permIso (tensor X unit) X (Equiv.prodPUnit _)

/-- The matrix of a tensor product of morphisms is the Kronecker product of their matrices. -/
@[simp] theorem mat_tensorHom {X₁ Y₁ X₂ Y₂ : Coord} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    mat (f ⊗ₘ g) = mat f ⊗ₖ mat g := rfl
/-- The matrix of a left whiskering `X ◁ f` is `1 ⊗ₖ mat f`. -/
@[simp] theorem mat_whiskerLeft (X : Coord) {Y Z : Coord} (f : Y ⟶ Z) :
    mat (X ◁ f) = (1 : Matrix X.ι X.ι ℂ) ⊗ₖ mat f := rfl
/-- The matrix of a right whiskering `f ▷ Z` is `mat f ⊗ₖ 1`. -/
@[simp] theorem mat_whiskerRight {X Y : Coord} (f : X ⟶ Y) (Z : Coord) :
    mat (f ▷ Z) = mat f ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ) := rfl
/-- The matrix of the associator is the permutation matrix of the product associativity
    equivalence. -/
@[simp] theorem mat_associator_hom (X Y Z : Coord) :
    mat (α_ X Y Z).hom = permMatrix (Equiv.prodAssoc X.ι Y.ι Z.ι) := rfl
/-- The matrix of the inverse associator is the permutation matrix of the inverse associativity
    equivalence. -/
@[simp] theorem mat_associator_inv (X Y Z : Coord) :
    mat (α_ X Y Z).inv = permMatrix (Equiv.prodAssoc X.ι Y.ι Z.ι).symm := rfl
/-- The matrix of the left unitor is the permutation matrix of `PUnit × X ≃ X`. -/
@[simp] theorem mat_leftUnitor_hom (X : Coord) :
    mat (λ_ X).hom = permMatrix (Equiv.punitProd X.ι) := rfl
/-- The matrix of the inverse left unitor is the permutation matrix of `X ≃ PUnit × X`. -/
@[simp] theorem mat_leftUnitor_inv (X : Coord) :
    mat (λ_ X).inv = permMatrix (Equiv.punitProd X.ι).symm := rfl
/-- The matrix of the right unitor is the permutation matrix of `X × PUnit ≃ X`. -/
@[simp] theorem mat_rightUnitor_hom (X : Coord) :
    mat (ρ_ X).hom = permMatrix (Equiv.prodPUnit X.ι) := rfl
/-- The matrix of the inverse right unitor is the permutation matrix of `X ≃ X × PUnit`. -/
@[simp] theorem mat_rightUnitor_inv (X : Coord) :
    mat (ρ_ X).inv = permMatrix (Equiv.prodPUnit X.ι).symm := rfl

instance : MonoidalCategory Coord := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun X Y => by ext1; simp)
  (id_tensorHom := fun X Y Z f => rfl)
  (tensorHom_id := fun f Y => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by ext1; simp [mul_kronecker_mul])
  (associator_naturality := fun f₁ f₂ f₃ => by
    ext1
    simp only [mat_comp, mat_tensorHom, mat_associator_hom]
    rw [permMatrix_mul, mul_permMatrix]
    ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [kroneckerMap_apply, mul_assoc]
    rfl)
  (leftUnitor_naturality := fun f => by
    ext1
    simp only [mat_comp, mat_tensorHom, mat_leftUnitor_hom, mat_id]
    rw [permMatrix_mul, mul_permMatrix]
    ext a ⟨u, a'⟩
    rcases u with ⟨⟩
    simp [kroneckerMap_apply])
  (rightUnitor_naturality := fun f => by
    ext1
    simp only [mat_comp, mat_tensorHom, mat_rightUnitor_hom, mat_id]
    rw [permMatrix_mul, mul_permMatrix]
    ext a ⟨a', u⟩
    rcases u with ⟨⟩
    simp [kroneckerMap_apply])
  (pentagon := fun W X Y Z => by
    ext1
    simp only [mat_comp, mat_tensorHom, mat_associator_hom, mat_id]
    rw [one_kronecker_permMatrix, permMatrix_kronecker_one, permMatrix_mul_permMatrix,
      permMatrix_mul_permMatrix, permMatrix_mul_permMatrix]
    congr 1)
  (triangle := fun X Y => by
    ext1
    simp only [mat_comp, mat_tensorHom, mat_associator_hom, mat_leftUnitor_hom, mat_rightUnitor_hom,
      mat_id]
    rw [one_kronecker_permMatrix, permMatrix_kronecker_one, permMatrix_mul_permMatrix]
    congr 1)

instance : MonoidalPreadditive Coord where
  whiskerLeft_zero := by intros; ext1; simp
  zero_whiskerRight := by intros; ext1; simp
  whiskerLeft_add := by intros; ext1; simp [kronecker_add]
  add_whiskerRight := by intros; ext1; simp [add_kronecker]

instance : MonoidalLinear ℂ Coord where
  whiskerLeft_smul := by intros; ext1; simp [kronecker_smul]
  smul_whiskerRight := by intros; ext1; simp [smul_kronecker]

/-- The conjugate transpose as a conjugate-linear map of arrows. -/
def adjointMap (X Y : Coord) : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := ofMat (mat f)ᴴ
  map_add' f g := by ext1; simp [conjTranspose_add]
  map_smul' c f := by ext1; simp [conjTranspose_smul]

/-- The matrix of the adjoint of a morphism is the conjugate transpose of its matrix. -/
@[simp] theorem mat_adjointMap {X Y : Coord} (f : X ⟶ Y) : mat (adjointMap X Y f) = (mat f)ᴴ := rfl

/-- The dagger of finite coordinate spaces. -/
def dagger : MonoidalDagger Coord where
  adjoint := adjointMap _ _
  adjoint_adjoint f := by ext1; simp
  adjoint_comp f g := by ext1; simp [conjTranspose_mul]
  adjoint_id X := by ext1; simp
  adjoint_whiskerLeft X _ _ f := by
    ext1
    change ((1 : Matrix X.ι X.ι ℂ) ⊗ₖ mat f)ᴴ = (1 : Matrix X.ι X.ι ℂ) ⊗ₖ (mat f)ᴴ
    rw [conjTranspose_kronecker, conjTranspose_one]
  adjoint_whiskerRight f Z := by
    ext1
    change (mat f ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ))ᴴ = (mat f)ᴴ ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one]
  adjoint_associator X Y Z := by ext1; simp [permMatrix_conjTranspose]
  adjoint_leftUnitor X := by ext1; simp [permMatrix_conjTranspose]
  adjoint_rightUnitor X := by ext1; simp [permMatrix_conjTranspose]

end Coord

end SymPlGH.Evaluation.Frames
