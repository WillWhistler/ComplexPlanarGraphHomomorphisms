module

public import SymPlGH.Core.Boolean.BooleanAssignmentRemoval

/-!
# Involutive Boolean pivot-coordinate shears

Changing a residual basis vector by a pivot vector toggles that
pivot's old coordinate. This file packages the resulting one- and
two-pivot assignment shears as explicit equivalences. The correction
functions remain parameters, so no polar representation is assumed.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Toggle the distinguished bit by an arbitrary function of the
unchanged survivor assignment. The same map is its inverse. -/
def booleanXorShearOne {α : Type*} (correction : α → Bool) :
    (Bool × α) ≃ (Bool × α) where
  toFun pair := (pair.1.xor (correction pair.2), pair.2)
  invFun pair := (pair.1.xor (correction pair.2), pair.2)
  left_inv pair := by
    rcases pair with ⟨bit, rest⟩
    simp
  right_inv pair := by
    rcases pair with ⟨bit, rest⟩
    simp

/-- Two independent pivot bits are toggled by functions of the
unchanged survivor assignment. -/
def booleanXorShearTwo {α : Type*}
    (firstCorrection secondCorrection : α → Bool) :
    (Bool × Bool × α) ≃ (Bool × Bool × α) where
  toFun triple :=
    (triple.1.xor (firstCorrection triple.2.2),
      triple.2.1.xor (secondCorrection triple.2.2),
        triple.2.2)
  invFun triple :=
    (triple.1.xor (firstCorrection triple.2.2),
      triple.2.1.xor (secondCorrection triple.2.2),
        triple.2.2)
  left_inv triple := by
    rcases triple with ⟨first, second, rest⟩
    simp
  right_inv triple := by
    rcases triple with ⟨first, second, rest⟩
    simp

/-- The one-pivot shear followed by coordinate reinsertion is an
explicit assignment equivalence with the physical survivor order. -/
def booleanAssignmentShearedRemoveOne {n : ℕ}
    (pivot : Fin n)
    (correction : (Fin (n - 1) → Bool) → Bool) :
    (Bool × (Fin (n - 1) → Bool)) ≃ (Fin n → Bool) :=
  (booleanXorShearOne correction).trans
    (booleanAssignmentRemoveOne pivot)

/-- At the pivot, the sheared assignment of `pair` is `pair.1` xor `correction pair.2`. -/
@[simp] theorem booleanAssignmentShearedRemoveOne_pivot
    {n : ℕ} (pivot : Fin n)
    (correction : (Fin (n - 1) → Bool) → Bool)
    (pair : Bool × (Fin (n - 1) → Bool)) :
    booleanAssignmentShearedRemoveOne pivot
      correction pair pivot =
        pair.1.xor (correction pair.2) := by
  simp [booleanAssignmentShearedRemoveOne,
    booleanXorShearOne]

/-- At the index that `removeOneEquivOfIndex pivot` sends to `i`, the sheared assignment of `pair`
    is `pair.2 i`. -/
@[simp] theorem booleanAssignmentShearedRemoveOne_survivor
    {n : ℕ} (pivot : Fin n)
    (correction : (Fin (n - 1) → Bool) → Bool)
    (pair : Bool × (Fin (n - 1) → Bool))
    (i : Fin (n - 1)) :
    booleanAssignmentShearedRemoveOne pivot correction pair
      ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
        pivot).symm i).val = pair.2 i := by
  simp [booleanAssignmentShearedRemoveOne,
    booleanXorShearOne]

/-- The two-pivot shear followed by coordinate reinsertion. -/
def booleanAssignmentShearedRemoveTwo {n : ℕ}
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCorrection secondCorrection :
      (Fin (n - 2) → Bool) → Bool) :
    (Bool × Bool × (Fin (n - 2) → Bool)) ≃
      (Fin n → Bool) :=
  (booleanXorShearTwo
    firstCorrection secondCorrection).trans
      (booleanAssignmentRemoveTwo first second hdistinct)

/-- At the first pivot, the doubly sheared assignment of `triple` is `triple.1` xor
    `firstCorrection triple.2.2`. -/
@[simp] theorem booleanAssignmentShearedRemoveTwo_first
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCorrection secondCorrection :
      (Fin (n - 2) → Bool) → Bool)
    (triple : Bool × Bool × (Fin (n - 2) → Bool)) :
    booleanAssignmentShearedRemoveTwo first second
      hdistinct firstCorrection secondCorrection
        triple first =
          triple.1.xor (firstCorrection triple.2.2) := by
  simp [booleanAssignmentShearedRemoveTwo,
    booleanXorShearTwo]

/-- At the second pivot, the doubly sheared assignment of `triple` is `triple.2.1` xor
    `secondCorrection triple.2.2`. -/
@[simp] theorem booleanAssignmentShearedRemoveTwo_second
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCorrection secondCorrection :
      (Fin (n - 2) → Bool) → Bool)
    (triple : Bool × Bool × (Fin (n - 2) → Bool)) :
    booleanAssignmentShearedRemoveTwo first second
      hdistinct firstCorrection secondCorrection
        triple second =
          triple.2.1.xor (secondCorrection triple.2.2) := by
  simp [booleanAssignmentShearedRemoveTwo,
    booleanXorShearTwo]

/-- At the index that `removeTwoEquivOfDistinct first second` sends to `i`, the doubly sheared
    assignment of `triple` is `triple.2.2 i`. -/
@[simp] theorem booleanAssignmentShearedRemoveTwo_survivor
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCorrection secondCorrection :
      (Fin (n - 2) → Bool) → Bool)
    (triple : Bool × Bool × (Fin (n - 2) → Bool))
    (i : Fin (n - 2)) :
    booleanAssignmentShearedRemoveTwo first second
      hdistinct firstCorrection secondCorrection triple
        ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm i).val =
          triple.2.2 i := by
  simp [booleanAssignmentShearedRemoveTwo,
    booleanXorShearTwo]

end SymPlGH.Core
