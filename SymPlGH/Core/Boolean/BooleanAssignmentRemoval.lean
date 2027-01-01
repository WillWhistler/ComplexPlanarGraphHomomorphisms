module

public import SymPlGH.Encoding.FinRemoval

/-!
# Boolean assignments across one or two deleted indices

The physical row and column deletion maps have corresponding exact
equivalences of Boolean assignment spaces. These maps only partition
coordinates; algebraic pivot shears are separate transformations.
-/

@[expose] public section

namespace SymPlGH.Core

/-- An assignment to a finite index set is exactly a bit at one
selected index and an assignment to its ordered survivors. -/
def booleanAssignmentRemoveOne {n : ℕ} (pivot : Fin n) :
    (Bool × (Fin (n - 1) → Bool)) ≃ (Fin n → Bool) where
  toFun pair i :=
    if h : i = pivot then pair.1 else
      pair.2 (SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
        pivot ⟨i, h⟩)
  invFun bits :=
    (bits pivot,
      fun i => bits
        ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
          pivot).symm i).val)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext i
      simp [SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex_symm_ne]
  right_inv bits := by
    funext i
    by_cases h : i = pivot
    · simp [h]
    · simp [h]

/-- The reassembled assignment takes the pivot value at the pivot. -/
@[simp] theorem booleanAssignmentRemoveOne_pivot
    {n : ℕ} (pivot : Fin n)
    (pair : Bool × (Fin (n - 1) → Bool)) :
    booleanAssignmentRemoveOne pivot pair pivot = pair.1 := by
  simp [booleanAssignmentRemoveOne]

/-- The reassembled assignment takes the remaining values at the survivors. -/
@[simp] theorem booleanAssignmentRemoveOne_survivor
    {n : ℕ} (pivot : Fin n)
    (pair : Bool × (Fin (n - 1) → Bool))
    (i : Fin (n - 1)) :
    booleanAssignmentRemoveOne pivot pair
      ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
        pivot).symm i).val = pair.2 i := by
  simp [booleanAssignmentRemoveOne,
    SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex_symm_ne]

/-- Two named distinct coordinates and the ordered survivors give
exactly the original Boolean assignment. -/
def booleanAssignmentRemoveTwo {n : ℕ}
    (first second : Fin n) (hdistinct : first ≠ second) :
    (Bool × Bool × (Fin (n - 2) → Bool)) ≃
      (Fin n → Bool) where
  toFun triple i :=
    if hfirst : i = first then triple.1 else
      if hsecond : i = second then triple.2.1 else
        triple.2.2
          (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct
              ⟨i, hfirst, hsecond⟩)
  invFun bits :=
    (bits first, bits second,
      fun i => bits
        ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm i).val)
  left_inv triple := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp [hdistinct.symm]
      · funext i
        have hne :=
          ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm i).property
        simp [hne.1, hne.2]
  right_inv bits := by
    funext i
    by_cases hfirst : i = first
    · simp [hfirst]
    · by_cases hsecond : i = second
      · simp [hsecond, hdistinct.symm]
      · simp [hfirst, hsecond]

/-- The reassembled assignment takes the first value at the first pivot. -/
@[simp] theorem booleanAssignmentRemoveTwo_first
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (triple : Bool × Bool × (Fin (n - 2) → Bool)) :
    booleanAssignmentRemoveTwo first second hdistinct
      triple first = triple.1 := by
  simp [booleanAssignmentRemoveTwo]

/-- The reassembled assignment takes the second value at the second pivot. -/
@[simp] theorem booleanAssignmentRemoveTwo_second
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (triple : Bool × Bool × (Fin (n - 2) → Bool)) :
    booleanAssignmentRemoveTwo first second hdistinct
      triple second = triple.2.1 := by
  simp [booleanAssignmentRemoveTwo, hdistinct.symm]

/-- The reassembled assignment takes the remaining values at the survivors. -/
@[simp] theorem booleanAssignmentRemoveTwo_survivor
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second)
    (triple : Bool × Bool × (Fin (n - 2) → Bool))
    (i : Fin (n - 2)) :
    booleanAssignmentRemoveTwo first second hdistinct triple
      ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm i).val =
        triple.2.2 i := by
  have hne :=
    ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm i).property
  simp [booleanAssignmentRemoveTwo, hne.1, hne.2]

end SymPlGH.Core
