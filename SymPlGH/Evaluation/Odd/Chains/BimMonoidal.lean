module

public import SymPlGH.Evaluation.Odd.Chains.BimCoherence
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The bimodules over the reference as a monoidal dagger category

See Section 43 (finite Hilbert bimodules over a fixed finite-dimensional algebra `K`
with the special dagger Frobenius normalization, with the balanced product and its
unitary identifications suppressed) and Lemma 15.16. The balanced product, the regular bimodule,
the comparison associator and the action unitors make `BimCat F` a monoidal category
(`bimMonoidal`); whiskering is linear (`bimMonoidalPreadditive`, `bimMonoidalLinear`), and the
conjugate transpose is a monoidal dagger for which the coherence maps are unitary
(`BimCat.bimMonoidalDagger`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- The tensor product, unit and structure morphisms on `BimCat F`. -/
instance bimMonoidalStruct : MonoidalCategoryStruct (BimCat F) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj F
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- The monoidal structure on `BimCat F`. -/
instance bimMonoidal : MonoidalCategory (BimCat F) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

/-- The matrix of a tensor product of maps is the tensor matrix of their matrices. -/
@[simp] theorem mat_tensorHom' {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    mat (f ⊗ₘ g) = tmat (mat f) (mat g) := rfl

/-- The tensor matrix is additive in its first argument. -/
theorem tmat_add_left {M M' N N' : BimCat F} (f f' : Matrix M'.bim.ι M.bim.ι ℂ)
    (g : Matrix N'.bim.ι N.bim.ι ℂ) : tmat (N := N) (N' := N') (f + f') g = tmat f g + tmat f' g := by
  unfold tmat; rw [add_kronecker, Matrix.mul_add, Matrix.add_mul]

/-- The tensor matrix is additive in its second argument. -/
theorem tmat_add_right {M M' N N' : BimCat F} (f : Matrix M'.bim.ι M.bim.ι ℂ)
    (g g' : Matrix N'.bim.ι N.bim.ι ℂ) : tmat (M := M) (M' := M') f (g + g') = tmat f g + tmat f g' := by
  unfold tmat; rw [kronecker_add, Matrix.mul_add, Matrix.add_mul]

/-- The tensor matrix is homogeneous in its first argument. -/
theorem tmat_smul_left {M M' N N' : BimCat F} (c : ℂ) (f : Matrix M'.bim.ι M.bim.ι ℂ)
    (g : Matrix N'.bim.ι N.bim.ι ℂ) : tmat (N := N) (N' := N') (c • f) g = c • tmat f g := by
  unfold tmat; rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-- The tensor matrix is homogeneous in its second argument. -/
theorem tmat_smul_right {M M' N N' : BimCat F} (c : ℂ) (f : Matrix M'.bim.ι M.bim.ι ℂ)
    (g : Matrix N'.bim.ι N.bim.ι ℂ) : tmat (M := M) (M' := M') f (c • g) = c • tmat f g := by
  unfold tmat; rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The tensor matrix with zero second argument is zero. -/
theorem tmat_zero_right {M M' N N' : BimCat F} (f : Matrix M'.bim.ι M.bim.ι ℂ) :
    tmat (M := M) (M' := M') (N := N) (N' := N') f 0 = 0 := by
  unfold tmat; rw [kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The tensor matrix with zero first argument is zero. -/
theorem tmat_zero_left {M M' N N' : BimCat F} (g : Matrix N'.bim.ι N.bim.ι ℂ) :
    tmat (M := M) (M' := M') (N := N) (N' := N') 0 g = 0 := by
  unfold tmat; rw [zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

end BimCat

open BimCat

/-- The tensor product on `BimCat F` is additive in each variable. -/
instance bimMonoidalPreadditive : MonoidalPreadditive (BimCat F) where
  whiskerLeft_zero := BimHom.ext (tmat_zero_right _)
  zero_whiskerRight := BimHom.ext (tmat_zero_left _)
  whiskerLeft_add f g := BimHom.ext (tmat_add_right _ f.mat g.mat)
  add_whiskerRight f g := BimHom.ext (tmat_add_left f.mat g.mat _)

/-- The tensor product on `BimCat F` is `ℂ`-linear in each variable. -/
instance bimMonoidalLinear : MonoidalLinear ℂ (BimCat F) where
  whiskerLeft_smul _ _ _ r f := BimHom.ext (tmat_smul_right r _ f.mat)
  smul_whiskerRight r _ _ f _ := BimHom.ext (tmat_smul_left r f.mat _)

namespace BimCat

/-- The conjugate transpose of a tensor matrix is the tensor matrix of the conjugate transposes. -/
theorem tmat_conjTranspose {M M' N N' : BimCat F} (f : Matrix M'.bim.ι M.bim.ι ℂ)
    (g : Matrix N'.bim.ι N.bim.ι ℂ) :
    (tmat (M := M) (M' := M') (N := N) (N' := N') f g)ᴴ = tmat fᴴ gᴴ := by
  unfold tmat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    Matrix.mul_assoc]

/-- **The monoidal dagger of the bimodules over the reference.** -/
def bimMonoidalDagger : SymPlGH.MonoidalDagger (BimCat F) where
  toComplexDagger := bimDagger
  adjoint_whiskerLeft X _ _ f := BimHom.ext (by
    change (tmat (1 : Matrix X.bim.ι X.bim.ι ℂ) (mat f))ᴴ = tmat 1 (mat f)ᴴ
    rw [tmat_conjTranspose, conjTranspose_one])
  adjoint_whiskerRight f X := BimHom.ext (by
    change (tmat (mat f) (1 : Matrix X.bim.ι X.bim.ι ℂ))ᴴ = tmat (mat f)ᴴ 1
    rw [tmat_conjTranspose, conjTranspose_one])
  adjoint_associator _ _ _ := rfl
  adjoint_leftUnitor _ := rfl
  adjoint_rightUnitor _ := rfl

end BimCat

end SymPlGH.Evaluation.Odd.Chains
