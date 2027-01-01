module

public import SymPlGH.Core.Code.CodeDiagramSumMatrixRead

/-!
# Tensor products of finite sums of code words

The tensor product distributes over the numbered summands. Its full
matrix is the Kronecker product, read in the ordered basis obtained
by splitting each summand label and its word coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramSum

open CategoryTheory
open scoped Matrix Kronecker

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

/-- Number a pair of summands in lexicographic order. -/
def summandProduct (X Y : CodeDiagramSum S) :
    Fin X.size × Fin Y.size ≃ Fin (X.size * Y.size) :=
  finProdFinEquiv

/-- Tensor distribution of two ordered finite sums. -/
def tensorObj (X Y : CodeDiagramSum S) : CodeDiagramSum S :=
  NumberedMatrixSum.ofFamily fun i : Fin (X.size * Y.size) =>
    let p := (summandProduct S X Y).symm i
    CodeDiagramWord.tensorObj S (X.summand p.1) (Y.summand p.2)

/-- Tensor the admitted blocks of two finite-sum morphisms. -/
def tensorHom {X Y Z W : CodeDiagramSum S} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorObj S X Z ⟶ tensorObj S Y W :=
  NumberedMatrixSum.ofEntries fun i j =>
    let p := (summandProduct S X Z).symm i
    let q := (summandProduct S Y W).symm j
    CodeDiagramWord.tensorHom S (NumberedMatrixSum.entry f p.1 q.1)
      (NumberedMatrixSum.entry g p.2 q.2)

def sigmaProduct {A B : Type} (P : A → Type) (Q : B → Type) :
    (Σ p : A × B, P p.1 × Q p.2) ≃ (Σ a : A, P a) × (Σ b : B, Q b) where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
  left_inv := by rintro ⟨⟨_, _⟩, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Split both the summand address and the word coordinates of a
tensor-product basis element. -/
def tensorIndexSplit (X Y : CodeDiagramSum S) :
    index S (tensorObj S X Y) ≃ index S X × index S Y :=
  (Equiv.sigmaCongr (summandProduct S X Y).symm (fun i =>
    let p := (summandProduct S X Y).symm i
    (Fin.appendEquiv (X.summand p.1).length (Y.summand p.2).length).symm)).trans
      (sigmaProduct (fun i => CodeWordIndex I (X.summand i).length)
        (fun j => CodeWordIndex I (Y.summand j).length))

/-- The matrix reading of a tensor product of morphisms is the reindexed Kronecker product of the
    readings. -/
@[simp]
theorem matrixRead_tensorHom {X Y Z W : CodeDiagramSum S} (f : X ⟶ Y) (g : Z ⟶ W) :
    matrixRead S _ _ (tensorHom S f g) =
      (matrixRead S X Y f ⊗ₖ matrixRead S Z W g).submatrix
        (tensorIndexSplit S Y W) (tensorIndexSplit S X Z) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- The tensor product of identities is the identity. -/
theorem tensorHom_id (X Y : CodeDiagramSum S) :
    tensorHom S (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj S X Y) := by
  apply matrixRead_injective S _ _
  simp only [matrixRead_tensorHom, matrixRead_id, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorHom_comp {X Y Z A B C : CodeDiagramSum S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : A ⟶ B) (q : B ⟶ C) :
    tensorHom S (f ≫ g) (p ≫ q) = tensorHom S f p ≫ tensorHom S g q := by
  apply matrixRead_injective S _ _
  simp only [matrixRead_tensorHom, matrixRead_comp, Matrix.mul_kronecker_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ (tensorIndexSplit S Y B) _).symm

end SymPlGH.CodeDiagramSum
