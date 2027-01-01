module

public import SymPlGH.Evaluation.Symmetric.Passage
public import SymPlGH.Evaluation.Symmetric.Rigid
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Core.IdempotentCompletionRigid
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The completed braided category of a typed family

See Section 17.

A typed family is an alphabet whose generated maps carry a passage and whose letters have
native duals (`TypedFamily`). Its completion (`TypedFamily.Completed`) is the idempotent
completion of the category of generated maps: objects are words with a generated idempotent,
arrows are generated maps between the ranges. It is a ℂ-linear braided monoidal category,
idempotent complete, with right and left duals. When the passage is involutive, it is
symmetric (`TypedFamily.symmetric`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents

variable {L : Type} (F : Alphabet L)

/-- **A typed family** (Lemma 17.16 and Section 15): generated maps with a passage and native
duals of letters. -/
structure TypedFamily where
  passage : Passage F
  duals : LetterDuals F

namespace TypedFamily

variable {F} (Φ : TypedFamily F)

/-- The braided category of generated maps of a typed family. -/
@[instance_reducible]
def braidedObj : BraidedCategory (Obj F) := Obj.braidedOfPassage Φ.passage

/-- The right duals of the generated maps of a typed family. -/
@[instance_reducible]
def rigidObj : RightRigidCategory (Obj F) := Obj.rigidOfLetterDuals Φ.duals

/-- **The completion of a typed family**: words with a generated idempotent, and the
generated maps between their ranges. -/
def Completed (_Φ : TypedFamily F) : Type := Karoubi (Obj F)

instance : Category (Φ.Completed) := inferInstanceAs (Category (Karoubi (Obj F)))

instance : Preadditive (Φ.Completed) := inferInstanceAs (Preadditive (Karoubi (Obj F)))

instance : Linear ℂ (Φ.Completed) := karoubiLinear ℂ

instance : IsIdempotentComplete (Φ.Completed) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi (Obj F)))

instance : MonoidalCategory (Φ.Completed) := IdempotentCompletion.monoidal (C := Obj F)

instance : MonoidalPreadditive (Φ.Completed) :=
  CompactOpening.karoubi_monoidal_preadditive (C := Obj F)

instance : MonoidalLinear ℂ (Φ.Completed) := CompactOpening.karoubi_monoidal_linear (C := Obj F)

instance : BraidedCategory (Φ.Completed) :=
  letI := Φ.braidedObj
  IdempotentCompletion.braided (C := Obj F)

instance : RightRigidCategory (Φ.Completed) :=
  letI := Φ.rigidObj
  IdempotentCompletion.rightRigid (C := Obj F)

instance : LeftRigidCategory (Φ.Completed) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- An involutive passage makes the completion symmetric. -/
@[instance_reducible]
def symmetric (involutive : ∀ X Y, Φ.passage.c Y X * Φ.passage.c X Y = 1) :
    SymmetricCategory (Φ.Completed) :=
  letI := Obj.symmetricOfPassage Φ.passage involutive
  IdempotentCompletion.symmetric (C := Obj F)

end TypedFamily

end SymPlGH.Decision.Spaces
