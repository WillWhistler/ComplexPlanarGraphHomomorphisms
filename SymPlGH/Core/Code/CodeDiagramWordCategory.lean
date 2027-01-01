module

public import SymPlGH.Core.Code.CodeDiagramMatrices
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fintype.Shrink

/-!
# The complex-linear category of code words

Objects are finite powers of the generating code. A morphism is a
matrix in the span of diagram reads at the specified pair of
widths. Composition and adjoint are the original matrix operations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory
open scoped Matrix

/-- A word of copies of the generating code. -/
structure CodeDiagramWord {I : Type} (S : CodeDiagramSeed I) where
  length : ℕ

namespace CodeDiagramWord

variable {I : Type} (S : CodeDiagramSeed I)

/-- The monoidal unit word consists of zero copies of the code. -/
def empty : CodeDiagramWord S := ⟨0⟩

/-- The distinguished one-copy generator. -/
def generator : CodeDiagramWord S := ⟨1⟩

/-- Ordered concatenation of code words. -/
def tensorObj (X Y : CodeDiagramWord S) : CodeDiagramWord S :=
  ⟨X.length + Y.length⟩

variable [Fintype I] [DecidableEq I]

instance : SmallCategory (CodeDiagramWord S) where
  Hom X Y := S.homSpan X.length Y.length
  id X := ⟨1, S.one_mem_homSpan X.length⟩
  comp f g := ⟨g.1 * f.1, S.mul_mem_homSpan f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.1)
  comp_id f := Subtype.ext (Matrix.one_mul f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (CodeDiagramWord S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (S.homSpan X.length Y.length))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.add_mul g.1 g'.1 f.1)

instance : Linear ℂ (CodeDiagramWord S) where
  homModule X Y := inferInstanceAs (Module ℂ (S.homSpan X.length Y.length))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul g.1 c f.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c g.1 f.1)

/-- Read a morphism as its concrete matrix in the two ordered bases. -/
def matrixRead (X Y : CodeDiagramWord S) :
    (X ⟶ Y) →ₗ[ℂ] CodeWordMatrix I X.length Y.length :=
  (S.homSpan X.length Y.length).subtype

/-- The matrix reading of morphisms between code words is injective. -/
theorem matrixRead_injective (X Y : CodeDiagramWord S) :
    Function.Injective (matrixRead S X Y) :=
  Subtype.val_injective

/-- The matrix reading of an identity morphism is the identity matrix. -/
@[simp]
theorem matrixRead_id (X : CodeDiagramWord S) :
    matrixRead S X X (𝟙 X) = 1 := rfl

/-- The matrix reading of a composite is the product of the matrix readings. -/
@[simp]
theorem matrixRead_comp {X Y Z : CodeDiagramWord S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixRead S X Z (f ≫ g) = matrixRead S Y Z g * matrixRead S X Y f := rfl

/-- The literal matrix read of one generated diagram is a morphism.
The span remains available for linear combinations of such morphisms. -/
def ofDiagram {X Y : CodeDiagramWord S} (D : CodeDiagram X.length Y.length) :
    X ⟶ Y :=
  ⟨S.read D, S.read_mem_homSpan D⟩

/-- The matrix read of a diagram morphism is the read of the diagram. -/
@[simp]
theorem matrixRead_ofDiagram {X Y : CodeDiagramWord S} (D : CodeDiagram X.length Y.length) :
    matrixRead S X Y (ofDiagram S D) = S.read D := rfl

/-- The normalized code product on the two-copy word. -/
def mul : tensorObj S (generator S) (generator S) ⟶ generator S :=
  ofDiagram S .mul

/-- The code unit from the empty word. -/
def unit : empty S ⟶ generator S := ofDiagram S .unit

/-- The distinguished vacuum state from the empty word. -/
def vacuum : empty S ⟶ generator S := ofDiagram S .vacuum

/-- The generating cabled exchange on two copies of the code. -/
def exchange : tensorObj S (generator S) (generator S) ⟶ tensorObj S (generator S) (generator S) :=
  ofDiagram S .exchange

/-- Reflect the matrix adjoint back into the reversed diagram Hom. -/
def adjoint {X Y : CodeDiagramWord S} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨f.1ᴴ, S.adjoint_mem_homSpan f.2⟩

/-- The matrix reading of an adjoint is the conjugate transpose of the matrix reading. -/
@[simp]
theorem matrixRead_adjoint {X Y : CodeDiagramWord S} (f : X ⟶ Y) :
    matrixRead S Y X (adjoint S f) = (matrixRead S X Y f)ᴴ := rfl

/-- Tensor morphisms by ordered Kronecker multiplication. -/
def tensorHom {X Y Z W : CodeDiagramWord S} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorObj S X Z ⟶ tensorObj S Y W :=
  ⟨codeWordKronecker f.1 g.1, S.kronecker_mem_homSpan f.2 g.2⟩

/-- The matrix reading of a tensor product of morphisms is the Kronecker product of the readings. -/
@[simp]
theorem matrixRead_tensorHom {X Y Z W : CodeDiagramWord S} (f : X ⟶ Y) (g : Z ⟶ W) :
    matrixRead S _ _ (tensorHom S f g) =
      codeWordKronecker (matrixRead S X Y f) (matrixRead S Z W g) := rfl

/-- The tensor product of identities is the identity. -/
theorem tensorHom_id (X Y : CodeDiagramWord S) :
    tensorHom S (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj S X Y) :=
  Subtype.ext (codeWordKronecker_one X.length Y.length)

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorHom_comp {X Y Z U V W : CodeDiagramWord S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    tensorHom S (f ≫ g) (p ≫ q) = tensorHom S f p ≫ tensorHom S g q :=
  Subtype.ext (codeWordKronecker_mul f.1 p.1 g.1 q.1)

end CodeDiagramWord

end SymPlGH
