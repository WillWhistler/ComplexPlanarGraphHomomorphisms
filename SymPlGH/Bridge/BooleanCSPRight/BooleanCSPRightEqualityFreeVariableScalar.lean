module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityVariableMerge

/-!
# Retained-variable equality fusion and its exact scalar

The numeric raw CSP printer can retain the second variable slot as
an isolated row. Replacing every use of that slot by the first
variable and deleting one right EQ₂ row then doubles the Boolean
partition value. This module proves the source-independent finite-sum
identity, including arbitrary other factors and repeated occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators

variable {V D K : Type*}
variable [DecidableEq V]
variable [CommSemiring K]

/-- Keep the removed variable as one free slot while redirecting all
of its old occurrences to the first endpoint. -/
def mergeAssignmentKeepSlot
    (first second : V) (assignment : V → D) : V → D :=
  fun vertex => if vertex = second then assignment first
    else assignment vertex

/-- Separate the independent assignment at the soon-to-be isolated
second slot from all other variables. -/
def freeSecondAssignmentEquiv (second : V) :
    (V → D) ≃
      (({vertex : V // vertex ≠ second} → D) × D) where
  toFun assignment :=
    ((fun vertex => assignment vertex.1), assignment second)
  invFun pair := fun vertex =>
    if h : vertex = second then pair.2
      else pair.1 ⟨vertex, h⟩
  left_inv assignment := by
    funext vertex
    by_cases h : vertex = second
    · subst vertex
      simp
    · simp [h]
  right_inv pair := by
    apply Prod.ext
    · funext vertex
      simp [vertex.property]
    · simp

/-- Redirecting the second slot ignores its now-free value and is
exactly the assignment used by semantic equality contraction. -/
theorem mergeAssignmentKeepSlot_freeSecond
    (first second : V) (hne : first ≠ second)
    (restricted : {vertex : V // vertex ≠ second} → D)
    (free : D) :
    mergeAssignmentKeepSlot first second
        ((freeSecondAssignmentEquiv second).symm
          (restricted, free)) =
      ((equalAssignmentsEquiv first second hne).symm
        restricted).1 := by
  funext vertex
  by_cases h : vertex = second
  · subst vertex
    simp [mergeAssignmentKeepSlot, freeSecondAssignmentEquiv,
      equalAssignmentsEquiv, hne]
  · simp [mergeAssignmentKeepSlot, freeSecondAssignmentEquiv,
      equalAssignmentsEquiv, h]

variable [Fintype V] [Fintype D] [DecidableEq D]

/-- A raw compiler that leaves the merged-away Boolean variable
isolated creates exactly one factor of two. The equation is valid for
every other source weight, including loops, repeated variable ports
and nullary constraints. -/
theorem sum_binaryEquality_merge_keepSlot
    (first second : V) (hne : first ≠ second)
    (weight : (V → D) → K) :
    (∑ assignment : V → D,
      weight (mergeAssignmentKeepSlot first second assignment)) =
      (Fintype.card D : K) *
        (∑ assignment : V → D,
          (if assignment first = assignment second then 1 else 0 : K) *
            weight assignment) := by
  let e := freeSecondAssignmentEquiv (D := D) second
  rw [sum_binaryEquality_merge first second hne weight]
  calc
    (∑ assignment : V → D,
        weight (mergeAssignmentKeepSlot first second assignment)) =
      ∑ pair : (({vertex : V // vertex ≠ second} → D) × D),
        weight (mergeAssignmentKeepSlot first second (e.symm pair)) := by
          apply Fintype.sum_equiv e
          intro assignment
          simp [e]
    _ = ∑ restricted : ({vertex : V // vertex ≠ second} → D),
          ∑ free : D,
            weight (((equalAssignmentsEquiv first second hne).symm
              restricted).1) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro restricted _
          apply Finset.sum_congr rfl
          intro free _
          rw [mergeAssignmentKeepSlot_freeSecond]
    _ = (Fintype.card D : K) *
          ∑ restricted : ({vertex : V // vertex ≠ second} → D),
            weight (((equalAssignmentsEquiv first second hne).symm
              restricted).1) := by
          simp [Finset.mul_sum]

end SymPlGH.Bridge
