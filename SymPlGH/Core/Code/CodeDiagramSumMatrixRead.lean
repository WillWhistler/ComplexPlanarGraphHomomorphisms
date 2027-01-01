module

public import SymPlGH.Core.Code.CodeDiagramWordCategory
public import SymPlGH.Core.NumberedMatrixSumCategory
public import Mathlib.Data.Fintype.BigOperators

/-!
# Faithful matrix reads of finite sums of code words

Each formal sum has the disjoint union of the ordered bases of its
summands. A morphism is a matrix of diagram-span blocks. Its read on
the full basis is faithful, preserves identity and composition, and
takes the reflected block matrix to the conjugate transpose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory
open scoped Matrix

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

/-- The small category of numbered finite sums of code words. -/
abbrev CodeDiagramSum := NumberedMatrixSum (CodeDiagramWord S)

namespace CodeDiagramSum

/-- The actual basis of a sum, with the summand number retained. -/
abbrev index (X : CodeDiagramSum S) :=
  Σ i : Fin X.size, CodeWordIndex I (X.summand i).length

/-- Flatten the diagram-span matrix over the summand indices to a
complex matrix over the disjoint union of their ordered bases. -/
def matrixRead (X Y : CodeDiagramSum S) :
    (X ⟶ Y) →ₗ[ℂ] Matrix (index S Y) (index S X) ℂ where
  toFun f := Matrix.of fun y x =>
    CodeDiagramWord.matrixRead S (X.summand x.1) (Y.summand y.1)
      (NumberedMatrixSum.entry f x.1 y.1) y.2 x.2
  map_add' f g := by
    ext y x
    change CodeDiagramWord.matrixRead S _ _ (NumberedMatrixSum.entry (f + g) x.1 y.1) y.2 x.2 =
      CodeDiagramWord.matrixRead S _ _ (NumberedMatrixSum.entry f x.1 y.1) y.2 x.2 +
        CodeDiagramWord.matrixRead S _ _ (NumberedMatrixSum.entry g x.1 y.1) y.2 x.2
    rw [NumberedMatrixSum.entry_add, map_add]
    rfl
  map_smul' r f := by
    ext y x
    change CodeDiagramWord.matrixRead S _ _ (NumberedMatrixSum.entry (r • f) x.1 y.1) y.2 x.2 =
      r • CodeDiagramWord.matrixRead S _ _ (NumberedMatrixSum.entry f x.1 y.1) y.2 x.2
    rw [NumberedMatrixSum.entry_smul, map_smul]
    rfl

/-- The matrix read of a morphism of sums reads the blocks. -/
@[simp]
theorem matrixRead_apply {X Y : CodeDiagramSum S} (f : X ⟶ Y)
    (y : index S Y) (x : index S X) :
    matrixRead S X Y f y x =
      CodeDiagramWord.matrixRead S (X.summand x.1) (Y.summand y.1)
        (NumberedMatrixSum.entry f x.1 y.1) y.2 x.2 :=
  rfl

/-- The matrix reading of morphisms between finite sums of code words is injective. -/
theorem matrixRead_injective (X Y : CodeDiagramSum S) : Function.Injective (matrixRead S X Y) := by
  intro f g h
  apply NumberedMatrixSum.hom_ext
  intro i j
  apply CodeDiagramWord.matrixRead_injective S _ _
  ext y x
  exact congrArg (fun M => M ⟨j, y⟩ ⟨i, x⟩) h

/-- The matrix reading of an identity morphism is the identity matrix. -/
@[simp]
theorem matrixRead_id (X : CodeDiagramSum S) :
    matrixRead S X X (𝟙 X) = 1 := by
  ext ⟨j, y⟩ ⟨i, x⟩
  by_cases same : i = j
  · subst j
    simp [Matrix.one_apply, Sigma.mk.injEq]
  · have unequal : (⟨j, y⟩ : index S X) ≠ ⟨i, x⟩ :=
      fun h => same (congrArg Sigma.fst h).symm
    simp [unequal, NumberedMatrixSum.entry_id_of_ne X same]

/-- The matrix reading of a composite is the product of the matrix readings. -/
@[simp]
theorem matrixRead_comp {X Y Z : CodeDiagramSum S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixRead S X Z (f ≫ g) = matrixRead S Y Z g * matrixRead S X Y f := by
  ext ⟨k, z⟩ ⟨i, x⟩
  simp only [matrixRead_apply, NumberedMatrixSum.entry_comp, map_sum, Matrix.sum_apply,
    CodeDiagramWord.matrixRead_comp, Matrix.mul_apply, Fintype.sum_sigma]

/-- Take the adjoint of every block and transpose the summand matrix. -/
def adjoint {X Y : CodeDiagramSum S} (f : X ⟶ Y) : Y ⟶ X :=
  NumberedMatrixSum.ofEntries fun i j => CodeDiagramWord.adjoint S (NumberedMatrixSum.entry f j i)

/-- The matrix reading of an adjoint is the conjugate transpose of the matrix reading. -/
@[simp]
theorem matrixRead_adjoint {X Y : CodeDiagramSum S} (f : X ⟶ Y) :
    matrixRead S Y X (adjoint S f) = (matrixRead S X Y f)ᴴ :=
  rfl

/-- The adjoint of a matrix readout lies in the range of readouts. -/
theorem adjoint_read_in_range {X Y : CodeDiagramSum S} (f : X ⟶ Y) :
    (matrixRead S X Y f)ᴴ ∈ (matrixRead S Y X).range :=
  ⟨adjoint S f, matrixRead_adjoint S f⟩

/-- Include a word and a diagram morphism as one-summand matrices. -/
def includeWord : CodeDiagramWord S ⥤ CodeDiagramSum S where
  obj := NumberedMatrixSum.single
  map f := NumberedMatrixSum.ofEntries fun _ _ => f
  map_id X := by
    apply NumberedMatrixSum.hom_ext
    intro i j
    obtain rfl : j = i := @Subsingleton.elim (Fin 1) _ j i
    exact (NumberedMatrixSum.entry_id_self (NumberedMatrixSum.single X) j).symm
  map_comp f g := by
    apply NumberedMatrixSum.hom_ext
    intro i j
    rw [NumberedMatrixSum.entry_comp]
    change f ≫ g = ∑ _ : Fin 1, f ≫ g
    simp

/-- An included word of length `n` has `card I ^ n` indices. -/
@[simp]
theorem card_index_includeWord (n : ℕ) :
    Fintype.card (index S ((includeWord S).obj ⟨n⟩)) = Fintype.card I ^ n := by
  change Fintype.card ((Σ _ : Fin 1, CodeWordIndex I n)) = _
  rw [Fintype.card_sigma]
  simp

end CodeDiagramSum

end SymPlGH
