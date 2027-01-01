module

public import SymPlGH.Evaluation.Symmetric.Completion
public import SymPlGH.Decision.Spaces.Rigid
public import SymPlGH.Decision.Spaces.Completion
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Literature.CompactOpeningProjectedSquareBounds
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The ranges of a typed family

The ranges of a typed family are the words with a generated self-adjoint idempotent and the
generated maps between them (`TypedFamily.Ranges`). For native letter duals the right mate of a
generated map is its transpose in the paired coordinates, so mates commute with the adjoint and the
ranges are closed under duals. The ranges form a braided, right rigid monoidal dagger category with
positive dagger, scalar unit, unitary braiding and algebraic square bounds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped Matrix ComplexOrder
open OrderedCoordinateMatrix

namespace Obj

variable {L : Type} {F : Alphabet L} (D : LetterDuals F)

/-- For native letter duals the right mate is the transpose in the paired coordinates. -/
theorem read_letterMate {X Y : Obj F} (f : X ⟶ Y) :
    letI := rigidOfLetterDuals D
    read (fᘁ) = Matrix.of fun a b => read f ((D.equiv Y.word).symm b) ((D.equiv X.word).symm a) := by
  let _ := rigidOfLetterDuals D
  have h := mate_matrix (D.equiv X.word) (D.equiv Y.word) (read f)
  rw [← h, ← ofEquiv_adj, ← ofEquiv_adj]
  rfl

/-- For native letter duals mates commute with the adjoint. -/
theorem adjoint_letterMate {X Y : Obj F} (f : X ⟶ Y) :
    letI := rigidOfLetterDuals D
    adjoint (fᘁ) = (adjoint f)ᘁ := by
  let _ := rigidOfLetterDuals D
  apply read_injective
  rw [read_adjoint, read_letterMate, read_letterMate, read_adjoint]
  ext a b
  rfl

end Obj

section Ranges

variable {L : Type} {F₁ : Alphabet L} (Φ : TypedFamily F₁)

/-- The words with a generated self-adjoint idempotent. -/
def TypedFamily.rangeProperty : ObjectProperty Φ.Completed :=
  projectionProperty (Obj.complexDagger F₁)

instance : (Φ.rangeProperty).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Obj.monoidalDagger F₁)

/-- **The ranges of a typed family**: words with a generated self-adjoint idempotent and the
generated maps between their ranges. -/
abbrev TypedFamily.Ranges : Type := (Φ.rangeProperty).FullSubcategory

/-- The dual of a range is a range. -/
theorem TypedFamily.range_dual (X : Φ.Completed) (h : Φ.rangeProperty X) :
    Φ.rangeProperty (Xᘁ) := by
  let _ := Obj.rigidOfLetterDuals Φ.duals
  change Obj.adjoint ((X.p)ᘁ) = (X.p)ᘁ
  rw [Obj.adjoint_letterMate]
  exact congrArg (fun q : X.X ⟶ X.X => qᘁ) h

instance : RightRigidCategory Φ.Ranges := fullRightRigid _ Φ.range_dual

/-- The conjugate transpose on the ranges. -/
abbrev TypedFamily.rangeDagger : MonoidalDagger Φ.Ranges :=
  DaggerKaroubi.monoidalDagger (Obj.monoidalDagger F₁)

/-- The braiding of the ranges is unitary. -/
theorem TypedFamily.range_braiding_unitary (X Y : Φ.Ranges) :
    Φ.rangeDagger.adjoint (β_ X Y).hom = (β_ X Y).inv := by
  let _ := Φ.braidedObj
  apply DaggerKaroubi.underlying_injective (Obj.complexDagger F₁)
  have hX : (Obj.monoidalDagger F₁).adjoint X.obj.p = X.obj.p := X.property
  have hY : (Obj.monoidalDagger F₁).adjoint Y.obj.p = Y.obj.p := Y.property
  change (Obj.monoidalDagger F₁).adjoint ((X.obj.p ⊗ₘ Y.obj.p) ≫ (β_ X.obj.X Y.obj.X).hom) =
    (Y.obj.p ⊗ₘ X.obj.p) ≫ (β_ X.obj.X Y.obj.X).inv
  rw [(Obj.monoidalDagger F₁).adjoint_comp, DaggerKaroubi.adjoint_tensor, hX, hY]
  exact (BraidedCategory.braiding_inv_naturality Y.obj.p X.obj.p).symm

/-- Every map of ranges has an algebraic square bound. -/
theorem TypedFamily.range_squareBound {X Y : Φ.Ranges} (f : X ⟶ Y) :
    ∃ r : ℝ, Φ.rangeDagger.toComplexDagger.SquareBound f r :=
  ComplexDagger.squareBound_of_projectedMatrixRead Φ.rangeDagger.toComplexDagger
    (fun X : Φ.Ranges => Word.Index F₁.dim X.obj.X.word)
    (fun _ _ =>
      { toFun := fun g => Obj.read g.hom.f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ eq => ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (Obj.read_injective eq))) f

end Ranges

section Strand

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The strand as a range. -/
def TypedFamily.strandRange : Φ.Ranges :=
  ⟨(toKaroubi (Obj F₁)).obj ⟨.letter ()⟩, (Obj.complexDagger F₁).adjoint_id _⟩

end Strand

end SymPlGH.Decision.Spaces
