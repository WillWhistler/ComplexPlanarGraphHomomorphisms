module

public import Mathlib.Tactic

/-!
# Three consecutive blocks of finite variables

The base variables of a face-gauge instance are allocated in three
source-sized blocks: face states, vertex charges, and local prefix
states. This file gives their index maps and an exact equivalence
between one assignment and the three component assignments.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Split an assignment on two consecutive finite blocks. -/
def finiteTwoBlockAssignmentEquiv
    (first second : ℕ) (Value : Type) :
    (Fin (first + second) → Value) ≃
      (Fin first → Value) × (Fin second → Value) :=
  (Equiv.arrowCongr
    (finSumFinEquiv (m := first) (n := second)).symm
    (Equiv.refl Value)).trans
      (Equiv.sumArrowEquivProdArrow (Fin first) (Fin second) Value)

/-- The first block of the split assignment is the assignment on the first `first` indices. -/
@[simp] theorem finiteTwoBlockAssignmentEquiv_first
    (first second : ℕ) (Value : Type)
    (assignment : Fin (first + second) → Value)
    (index : Fin first) :
    (finiteTwoBlockAssignmentEquiv first second Value
      assignment).1 index =
      assignment (Fin.castAdd second index) := by
  rfl

/-- The second block of the split assignment is the assignment on the indices after the first
    `first`. -/
@[simp] theorem finiteTwoBlockAssignmentEquiv_second
    (first second : ℕ) (Value : Type)
    (assignment : Fin (first + second) → Value)
    (index : Fin second) :
    (finiteTwoBlockAssignmentEquiv first second Value
      assignment).2 index =
      assignment (Fin.natAdd first index) := by
  rfl

/-- An ID in the face block of the complete base assignment. -/
def finiteFaceBlockIndex
    (faces vertices prefixes : ℕ)
    (index : Fin faces) :
    Fin (faces + (vertices + prefixes)) :=
  Fin.castAdd (vertices + prefixes) index

/-- An ID in the vertex-charge block. -/
def finiteChargeBlockIndex
    (faces vertices prefixes : ℕ)
    (index : Fin vertices) :
    Fin (faces + (vertices + prefixes)) :=
  Fin.natAdd faces (Fin.castAdd prefixes index)

/-- An ID in the local-prefix block. -/
def finitePrefixBlockIndex
    (faces vertices prefixes : ℕ)
    (index : Fin prefixes) :
    Fin (faces + (vertices + prefixes)) :=
  Fin.natAdd faces (Fin.natAdd vertices index)

/-- A face variable keeps its index in the three-block numbering. -/
@[simp] theorem finiteFaceBlockIndex_val
    (faces vertices prefixes : ℕ)
    (index : Fin faces) :
    (finiteFaceBlockIndex faces vertices prefixes index).val =
      index.val := rfl

/-- Charge indices come after the face indices. -/
@[simp] theorem finiteChargeBlockIndex_val
    (faces vertices prefixes : ℕ)
    (index : Fin vertices) :
    (finiteChargeBlockIndex faces vertices prefixes index).val =
      faces + index.val := rfl

/-- The numeric index of the `index`-th prefix variable is `faces + vertices + index`. -/
@[simp] theorem finitePrefixBlockIndex_val
    (faces vertices prefixes : ℕ)
    (index : Fin prefixes) :
    (finitePrefixBlockIndex faces vertices prefixes index).val =
      faces + vertices + index.val := by
  simp [finitePrefixBlockIndex, Nat.add_assoc]

/-- The three consecutive variable blocks as a product of finite
function spaces. -/
def finiteThreeBlockAssignmentEquiv
    (faces vertices prefixes : ℕ) (Value : Type) :
    (Fin (faces + (vertices + prefixes)) → Value) ≃
      (Fin faces → Value) ×
        ((Fin vertices → Value) × (Fin prefixes → Value)) :=
  (finiteTwoBlockAssignmentEquiv faces
    (vertices + prefixes) Value).trans
      (Equiv.prodCongr (Equiv.refl _)
        (finiteTwoBlockAssignmentEquiv vertices prefixes Value))

/-- The face block of the split assignment reads the assignment at the face indices. -/
@[simp] theorem finiteThreeBlockAssignmentEquiv_face
    (faces vertices prefixes : ℕ) (Value : Type)
    (assignment : Fin (faces + (vertices + prefixes)) → Value)
    (index : Fin faces) :
    (finiteThreeBlockAssignmentEquiv faces vertices prefixes
      Value assignment).1 index =
      assignment (finiteFaceBlockIndex faces vertices prefixes
        index) := by
  rfl

/-- The charge block of the split assignment reads the assignment at the charge indices. -/
@[simp] theorem finiteThreeBlockAssignmentEquiv_charge
    (faces vertices prefixes : ℕ) (Value : Type)
    (assignment : Fin (faces + (vertices + prefixes)) → Value)
    (index : Fin vertices) :
    (finiteThreeBlockAssignmentEquiv faces vertices prefixes
      Value assignment).2.1 index =
      assignment (finiteChargeBlockIndex faces vertices prefixes
        index) := by
  rfl

/-- The prefix block of the split assignment reads the assignment at the prefix indices. -/
@[simp] theorem finiteThreeBlockAssignmentEquiv_prefix
    (faces vertices prefixes : ℕ) (Value : Type)
    (assignment : Fin (faces + (vertices + prefixes)) → Value)
    (index : Fin prefixes) :
    (finiteThreeBlockAssignmentEquiv faces vertices prefixes
      Value assignment).2.2 index =
      assignment (finitePrefixBlockIndex faces vertices prefixes
        index) := by
  rfl

/-- Pinning a face-block variable becomes a pin on precisely the face
component; charge and prefix assignments remain unrestricted. -/
def finiteThreeBlockPinnedAssignmentEquiv
    (faces vertices prefixes : ℕ) (Value : Type)
    [One Value] (root : Fin faces) :
    {assignment : Fin (faces + (vertices + prefixes)) → Value //
      assignment
        (finiteFaceBlockIndex faces vertices prefixes root) = 1} ≃
      {face : Fin faces → Value // face root = 1} ×
        ((Fin vertices → Value) × (Fin prefixes → Value)) := by
  let block := finiteThreeBlockAssignmentEquiv
    faces vertices prefixes Value
  let first :
      {assignment : Fin (faces + (vertices + prefixes)) → Value //
        assignment
          (finiteFaceBlockIndex faces vertices prefixes root) = 1} ≃
        {parts : (Fin faces → Value) ×
            ((Fin vertices → Value) × (Fin prefixes → Value)) //
          parts.1 root = 1} :=
    Equiv.subtypeEquiv block (fun assignment => by
      change assignment
          (finiteFaceBlockIndex faces vertices prefixes root) = 1 ↔
        (finiteThreeBlockAssignmentEquiv
          faces vertices prefixes Value assignment).1 root = 1
      rw [finiteThreeBlockAssignmentEquiv_face])
  let second :
      {parts : (Fin faces → Value) ×
          ((Fin vertices → Value) × (Fin prefixes → Value)) //
        parts.1 root = 1} ≃
        {face : Fin faces → Value // face root = 1} ×
          ((Fin vertices → Value) × (Fin prefixes → Value)) := {
    toFun := fun parts => (⟨parts.1.1, parts.2⟩, parts.1.2)
    invFun := fun parts => ⟨(parts.1.1, parts.2), parts.1.2⟩
    left_inv := by
      intro parts
      apply Subtype.ext
      rfl
    right_inv := by
      intro parts
      rfl }
  exact first.trans second

/-- The face block of the pinned split assignment reads the assignment at the face indices. -/
@[simp] theorem finiteThreeBlockPinnedAssignmentEquiv_face
    (faces vertices prefixes : ℕ) (Value : Type)
    [One Value] (root : Fin faces)
    (assignment :
      {assignment : Fin (faces + (vertices + prefixes)) → Value //
        assignment
          (finiteFaceBlockIndex faces vertices prefixes root) = 1})
    (index : Fin faces) :
    (finiteThreeBlockPinnedAssignmentEquiv
      faces vertices prefixes Value root assignment).1.1 index =
      assignment.1
        (finiteFaceBlockIndex faces vertices prefixes index) := by
  rfl

/-- The charge block of the pinned split assignment reads the assignment at the charge indices. -/
@[simp] theorem finiteThreeBlockPinnedAssignmentEquiv_charge
    (faces vertices prefixes : ℕ) (Value : Type)
    [One Value] (root : Fin faces)
    (assignment :
      {assignment : Fin (faces + (vertices + prefixes)) → Value //
        assignment
          (finiteFaceBlockIndex faces vertices prefixes root) = 1})
    (index : Fin vertices) :
    (finiteThreeBlockPinnedAssignmentEquiv
      faces vertices prefixes Value root assignment).2.1 index =
      assignment.1
        (finiteChargeBlockIndex faces vertices prefixes index) := by
  rfl

/-- The prefix block of the pinned split assignment reads the assignment at the prefix indices. -/
@[simp] theorem finiteThreeBlockPinnedAssignmentEquiv_prefix
    (faces vertices prefixes : ℕ) (Value : Type)
    [One Value] (root : Fin faces)
    (assignment :
      {assignment : Fin (faces + (vertices + prefixes)) → Value //
        assignment
          (finiteFaceBlockIndex faces vertices prefixes root) = 1})
    (index : Fin prefixes) :
    (finiteThreeBlockPinnedAssignmentEquiv
      faces vertices prefixes Value root assignment).2.2 index =
      assignment.1
        (finitePrefixBlockIndex faces vertices prefixes index) := by
  rfl

end SymPlGH.Core
