module

public import SymPlGH.Core.Code.CodeDiagramSumMatrixRead
public import SymPlGH.Core.ConcreteMatrixCategorySemisimple

/-!
# The complex-linear idempotent completion of the code diagrams

A formal object is an idempotent on a finite sum of code words. The
linear read is still its concrete matrix between the two underlying
sum coordinates. Generalized inverses in the original diagram spaces
give the abelian and finite semisimple structures of the completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

/-- The small idempotent completion of the additive diagram category. -/
abbrev CodeDiagramCompletion := Karoubi (CodeDiagramSum S)

namespace CodeDiagramCompletion

instance : Linear ℂ (CodeDiagramCompletion S) :=
  karoubiLinear ℂ

instance : Abelian (CodeDiagramCompletion S) :=
  karoubiAbelianOfMatrixRead (CodeDiagramSum.index S) (CodeDiagramSum.matrixRead S)
    (CodeDiagramSum.matrixRead_injective S) (CodeDiagramSum.matrixRead_id S)
    (CodeDiagramSum.matrixRead_comp S) (CodeDiagramSum.adjoint_read_in_range S)

/-- The concrete basis index of the underlying sum of an idempotent. -/
abbrev underlyingIndex (X : CodeDiagramCompletion S) :=
  CodeDiagramSum.index S X.X

/-- Read a corner morphism in the ordered basis of its underlying sum. -/
def matrixRead (X Y : CodeDiagramCompletion S) :
    (X ⟶ Y) →ₗ[ℂ] Matrix (underlyingIndex S Y) (underlyingIndex S X) ℂ :=
  (CodeDiagramSum.matrixRead S X.X Y.X).comp (karoubiHomLinearInclusion ℂ X Y)

/-- The matrix reading of morphisms of the completion is injective. -/
theorem matrixRead_injective (X Y : CodeDiagramCompletion S) :
    Function.Injective (matrixRead S X Y) :=
  (CodeDiagramSum.matrixRead_injective S X.X Y.X).comp (fun f g h => Karoubi.hom_ext f g h)

/-- The matrix reading of an identity morphism is the matrix of the object's idempotent. -/
@[simp]
theorem matrixRead_id (X : CodeDiagramCompletion S) :
    matrixRead S X X (𝟙 X) = CodeDiagramSum.matrixRead S X.X X.X X.p :=
  rfl

/-- The matrix reading of a composite is the product of the matrix readings. -/
@[simp]
theorem matrixRead_comp {X Y Z : CodeDiagramCompletion S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixRead S X Z (f ≫ g) = matrixRead S Y Z g * matrixRead S X Y f :=
  CodeDiagramSum.matrixRead_comp S f.f g.f

/-- Include an original code word as the whole of its one-summand sum. -/
def includeWord : CodeDiagramWord S ⥤ CodeDiagramCompletion S :=
  CodeDiagramSum.includeWord S ⋙ toKaroubi (CodeDiagramSum S)

/-- An included word of length `n` has `card I ^ n` underlying indices. -/
@[simp]
theorem card_underlyingIndex_includeWord (n : ℕ) :
    Fintype.card (underlyingIndex S ((includeWord S).obj ⟨n⟩)) = Fintype.card I ^ n :=
  CodeDiagramSum.card_index_includeWord S n

/-- The inclusion of words into the completion is complex linear on morphisms. -/
@[simp]
theorem includeWord_map_smul {X Y : CodeDiagramWord S} (c : ℂ) (f : X ⟶ Y) :
    (includeWord S).map (c • f) = c • (includeWord S).map f :=
  rfl

end CodeDiagramCompletion

end SymPlGH
