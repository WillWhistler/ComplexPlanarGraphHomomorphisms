module

public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fintype.Shrink

/-!
# The finite matrix spans of a mixed diagram alphabet

Compositions and juxtaposition keep the ordered source and
target words. Literal reads generate each Hom space, which is
also closed under the Hilbert-space adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Kronecker

/-- A family of matrix generators at their actual ordered cuts. -/
structure MixedMatrixAlphabet (V A : Type) where
  Generator : MixedMatrixWord → MixedMatrixWord → Type
  read : {X Y : MixedMatrixWord} → Generator X Y → MixedMatrixWord.WordMatrix V A X Y

/-- Literal diagrams over a typed alphabet. Rebracketing and the
two unit maps retain all nonempty factors in order. -/
inductive MixedMatrixDiagram (G : MixedMatrixWord → MixedMatrixWord → Type) :
    MixedMatrixWord → MixedMatrixWord → Type
  | generator {X Y} : G X Y → MixedMatrixDiagram G X Y
  | identity (X) : MixedMatrixDiagram G X X
  | associate (X Y Z) : MixedMatrixDiagram G (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | leftUnit (X) : MixedMatrixDiagram G (.tensor .empty X) X
  | rightUnit (X) : MixedMatrixDiagram G (.tensor X .empty) X
  | compose {X Y Z} : MixedMatrixDiagram G X Y → MixedMatrixDiagram G Y Z → MixedMatrixDiagram G X Z
  | parallel {X Y Z W} :
      MixedMatrixDiagram G X Y → MixedMatrixDiagram G Z W → MixedMatrixDiagram G (.tensor X Z) (.tensor Y W)
  | adjoint {X Y} : MixedMatrixDiagram G X Y → MixedMatrixDiagram G Y X

namespace MixedMatrixAlphabet

open MixedMatrixWord

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  (F : MixedMatrixAlphabet V A)

local notation "M[" X "," Y "]" => WordMatrix V A X Y
local notation "I[" X "]" => Index V A X

/-- The physical matrix read of one diagram. -/
def diagramRead : {X Y : MixedMatrixWord} → MixedMatrixDiagram F.Generator X Y → M[X,Y]
  | _, _, .generator label => F.read label
  | _, _, .identity _ => 1
  | _, _, .associate X Y Z => OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])
  | _, _, .leftUnit X => OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd I[X] Unit)
  | _, _, .rightUnit X => OrderedCoordinateMatrix.ofEquiv (Equiv.prodUnique I[X] Unit)
  | _, _, .compose g h => diagramRead h * diagramRead g
  | _, _, .parallel g h => diagramRead g ⊗ₖ diagramRead h
  | _, _, .adjoint g => (diagramRead g)ᴴ

/-- The Hom spaces of the generated complex-linear category. -/
def homSpan (X Y : MixedMatrixWord) : Submodule ℂ M[X,Y] :=
  Submodule.span ℂ (Set.range (F.diagramRead : MixedMatrixDiagram F.Generator X Y → M[X,Y]))

/-- The read of a diagram lies in the hom span. -/
theorem diagramRead_mem {X Y : MixedMatrixWord} (D : MixedMatrixDiagram F.Generator X Y) :
    F.diagramRead D ∈ F.homSpan X Y :=
  Submodule.subset_span ⟨D,rfl⟩

/-- The hom spans of a mixed diagram alphabet are closed under composition. -/
theorem comp_mem {X Y Z : MixedMatrixWord} {g : M[X,Y]} {h : M[Y,Z]}
    (gMem : g ∈ F.homSpan X Y) (hMem : h ∈ F.homSpan Y Z) : h * g ∈ F.homSpan X Z := by
  refine Submodule.span_induction₂ (p := fun G H _ _ => H * G ∈ F.homSpan X Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ gMem hMem
  · rintro _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
    exact F.diagramRead_mem (.compose D E)
  · intro _ _
    rw [Matrix.mul_zero]
    exact (F.homSpan X Z).zero_mem
  · intro _ _
    rw [Matrix.zero_mul]
    exact (F.homSpan X Z).zero_mem
  · intro _ _ _ _ _ _ x y
    rw [Matrix.mul_add]
    exact (F.homSpan X Z).add_mem x y
  · intro _ _ _ _ _ _ x y
    rw [Matrix.add_mul]
    exact (F.homSpan X Z).add_mem x y
  · intro r _ _ _ _ mem
    rw [Matrix.mul_smul]
    exact (F.homSpan X Z).smul_mem r mem
  · intro r _ _ _ _ mem
    rw [Matrix.smul_mul]
    exact (F.homSpan X Z).smul_mem r mem

/-- The hom spans of a mixed diagram alphabet are closed under Kronecker products. -/
theorem tensor_mem {X Y Z W : MixedMatrixWord} {g : M[X,Y]} {h : M[Z,W]}
    (gMem : g ∈ F.homSpan X Y) (hMem : h ∈ F.homSpan Z W) :
    (g ⊗ₖ h : M[.tensor X Z,.tensor Y W]) ∈ F.homSpan (.tensor X Z) (.tensor Y W) := by
  let span := F.homSpan (.tensor X Z) (.tensor Y W)
  change (g ⊗ₖ h : M[.tensor X Z,.tensor Y W]) ∈ span
  refine Submodule.span_induction₂ (p := fun G H _ _ => (G ⊗ₖ H : M[.tensor X Z,.tensor Y W]) ∈ span)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ gMem hMem
  · rintro _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
    exact F.diagramRead_mem (.parallel D E)
  · intro _ _
    rw [Matrix.zero_kronecker]
    exact span.zero_mem
  · intro _ _
    rw [Matrix.kronecker_zero]
    exact span.zero_mem
  · intro _ _ _ _ _ _ x y
    rw [Matrix.add_kronecker]
    exact span.add_mem x y
  · intro _ _ _ _ _ _ x y
    rw [Matrix.kronecker_add]
    exact span.add_mem x y
  · intro r _ _ _ _ mem
    rw [Matrix.smul_kronecker]
    exact span.smul_mem r mem
  · intro r _ _ _ _ mem
    rw [Matrix.kronecker_smul]
    exact span.smul_mem r mem

/-- The hom spans of a mixed diagram alphabet are closed under adjoints. -/
theorem adjoint_mem {X Y : MixedMatrixWord} {g : M[X,Y]} (mem : g ∈ F.homSpan X Y) :
    gᴴ ∈ F.homSpan Y X := by
  refine Submodule.span_induction (p := fun G _ => Gᴴ ∈ F.homSpan Y X) ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨D,rfl⟩
    exact F.diagramRead_mem (.adjoint D)
  · rw [Matrix.conjTranspose_zero]
    exact (F.homSpan Y X).zero_mem
  · intro _ _ _ _ x y
    rw [Matrix.conjTranspose_add]
    exact (F.homSpan Y X).add_mem x y
  · intro r _ _ x
    rw [Matrix.conjTranspose_smul]
    exact (F.homSpan Y X).smul_mem (star r) x

end MixedMatrixAlphabet

/-- The category generated by one specified mixed diagram alphabet. -/
structure MixedMatrixCategory {V A : Type} (F : MixedMatrixAlphabet V A) where
  word : MixedMatrixWord

namespace MixedMatrixCategory

open CategoryTheory
open MixedMatrixWord (Index WordMatrix)

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {F : MixedMatrixAlphabet V A}

instance : SmallCategory (MixedMatrixCategory F) where
  Hom X Y := F.homSpan X.word Y.word
  id X := ⟨1, F.diagramRead_mem (.identity X.word)⟩
  comp f g := ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.1)
  comp_id f := Subtype.ext (Matrix.one_mul f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (MixedMatrixCategory F) where
  homGroup X Y := inferInstanceAs (AddCommGroup (F.homSpan X.word Y.word))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.mul_add h.1 f.1 g.1)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.add_mul g.1 h.1 f.1)

instance : Linear ℂ (MixedMatrixCategory F) where
  homModule X Y := inferInstanceAs (Module ℂ (F.homSpan X.word Y.word))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.mul_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.smul_mul r g.1 f.1)

/-- The same finite-coordinate read on each generated Hom space. -/
abbrev read {X Y : MixedMatrixCategory F} (f : X ⟶ Y) : WordMatrix V A X.word Y.word := f.1

/-- The matrix reading of morphisms of the mixed matrix category is injective. -/
theorem read_injective {X Y : MixedMatrixCategory F} : Function.Injective (read (X := X) (Y := Y)) :=
  Subtype.val_injective

/-- A literal diagram as a morphism of its generated span. -/
def ofDiagram {X Y : MixedMatrixCategory F} (D : MixedMatrixDiagram F.Generator X.word Y.word) :
    X ⟶ Y :=
  ⟨F.diagramRead D, F.diagramRead_mem D⟩

/-- The physical adjoint, with input and output words exchanged. -/
def adjoint {X Y : MixedMatrixCategory F} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨(read f)ᴴ, F.adjoint_mem f.2⟩

end MixedMatrixCategory
end SymPlGH
