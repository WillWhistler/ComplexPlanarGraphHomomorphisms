module

public import SymPlGH.Core.Code.CodeDiagramCompletion
public import SymPlGH.Core.Code.CodeDiagramSumMonoidal
public import SymPlGH.Core.IdempotentCompletionMonoidal
public import SymPlGH.Tensor.Category.Growth
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The monoidal code completion and its tensor powers

The ordinary matrix read of a split summand still uses its full
underlying carrier. These carrier dimensions multiply under tensor
products, which bounds the endomorphism dimensions and lengths.
Every split summand retracts from a finite sum of powers of the one
code generator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramCompletion

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents CategoryTheory.MonoidalCategory
open scoped Matrix Kronecker

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

instance : MonoidalCategory (CodeDiagramCompletion S) :=
  IdempotentCompletion.monoidal

/-- This tensor read uses the full underlying carriers, including the
chosen idempotents in the two tensor summands. -/
@[simp]
theorem matrixRead_tensorHom {X Y Z W : CodeDiagramCompletion S} (f : X ⟶ Y) (g : Z ⟶ W) :
    matrixRead S _ _ (f ⊗ₘ g) =
      (matrixRead S X Y f ⊗ₖ matrixRead S Z W g).submatrix
        (CodeDiagramSum.tensorIndexSplit S Y.X W.X) (CodeDiagramSum.tensorIndexSplit S X.X Z.X) :=
  CodeDiagramSum.matrixRead_tensorHom S f.f g.f

instance : MonoidalPreadditive (CodeDiagramCompletion S) where
  whiskerLeft_zero := by
    intro X Y Z
    change 𝟙 X ⊗ₘ (0 : Y ⟶ Z) = 0
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_zero, Matrix.kronecker_zero, Matrix.submatrix_apply, Matrix.zero_apply]
  zero_whiskerRight := by
    intro X Y Z
    change (0 : Y ⟶ Z) ⊗ₘ 𝟙 X = 0
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_zero, Matrix.zero_kronecker, Matrix.submatrix_apply, Matrix.zero_apply]
  whiskerLeft_add := by
    intro X Y Z f g
    change 𝟙 X ⊗ₘ (f + g) = (𝟙 X ⊗ₘ f) + (𝟙 X ⊗ₘ g)
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_add, Matrix.kronecker_add, Matrix.submatrix_apply, Matrix.add_apply]
  add_whiskerRight := by
    intro X Y Z f g
    change (f + g) ⊗ₘ 𝟙 X = (f ⊗ₘ 𝟙 X) + (g ⊗ₘ 𝟙 X)
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_add, Matrix.add_kronecker, Matrix.submatrix_apply, Matrix.add_apply]

instance : MonoidalLinear ℂ (CodeDiagramCompletion S) where
  whiskerLeft_smul := by
    intro X Y Z c f
    change 𝟙 X ⊗ₘ (c • f) = c • (𝟙 X ⊗ₘ f)
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_smul, Matrix.kronecker_smul, Matrix.submatrix_apply, Matrix.smul_apply]
  smul_whiskerRight := by
    intro c X Y f Z
    change (c • f) ⊗ₘ 𝟙 Z = c • (f ⊗ₘ 𝟙 Z)
    apply matrixRead_injective S _ _
    ext y x
    simp only [matrixRead_tensorHom, map_smul, Matrix.smul_kronecker, Matrix.submatrix_apply, Matrix.smul_apply]

/-- The single original code object, included before splitting idempotents. -/
def generator : CodeDiagramCompletion S :=
  (includeWord S).obj (CodeDiagramWord.generator S)

/-- The index set of a tensor product has the product size. -/
@[simp]
theorem card_underlyingIndex_tensorObj (X Y : CodeDiagramCompletion S) :
    Fintype.card (underlyingIndex S (X ⊗ Y)) =
      Fintype.card (underlyingIndex S X) * Fintype.card (underlyingIndex S Y) := by
  exact (Fintype.card_congr (CodeDiagramSum.tensorIndexSplit S X.X Y.X)).trans (Fintype.card_prod _ _)

end SymPlGH.CodeDiagramCompletion
