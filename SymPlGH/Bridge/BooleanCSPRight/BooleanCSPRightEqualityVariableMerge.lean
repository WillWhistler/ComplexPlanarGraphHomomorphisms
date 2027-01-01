module

public import SymPlGH.Problem.CSP

/-!
# Semantic contraction of one right equality constraint

A binary equality constraint in an unrestricted Boolean CSP identifies its
two variables.  This statement is independent of a fixed-copy Holant
compiler.  It accounts for equal endpoints and isolated variables: a
distinct endpoint is removed from the variable type, while a self-equality
row contributes one and leaves the variable type unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators

variable {V D K : Type*}
variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable [CommSemiring K]

/-- Assignments satisfying a single equality row are exactly assignments
on all variables except its second endpoint. -/
def equalAssignmentsEquiv (first second : V) (hne : first ≠ second) :
    { assignment : V → D // assignment first = assignment second } ≃
      ({ vertex : V // vertex ≠ second } → D) where
  toFun assignment vertex := assignment.1 vertex.1
  invFun restricted :=
    ⟨fun vertex => if h : vertex = second then
        restricted ⟨first, hne⟩
      else restricted ⟨vertex, h⟩,
      by simp [hne]⟩
  left_inv assignment := by
    apply Subtype.ext
    funext vertex
    by_cases h : vertex = second
    · subst vertex
      simp [assignment.property]
    · simp [h]
  right_inv restricted := by
    funext vertex
    simp [vertex.property]

/-- Exact partition-sum contraction for distinct variables, with no
factor for an isolated endpoint and no assumption on the other factors. -/
theorem sum_binaryEquality_merge
    (first second : V) (hne : first ≠ second)
    (weight : (V → D) → K) :
    (∑ assignment : V → D,
      (if assignment first = assignment second then 1 else 0 : K) *
        weight assignment) =
    ∑ restricted : ({ vertex : V // vertex ≠ second } → D),
      weight ((equalAssignmentsEquiv first second hne).symm
        restricted).1 := by
  classical
  let e := equalAssignmentsEquiv (D := D) first second hne
  calc
    _ = ∑ assignment : V → D,
        if assignment first = assignment second then
          weight assignment else 0 := by
            apply Finset.sum_congr rfl
            intro assignment _
            split_ifs <;> simp
    _ = ∑ assignment ∈ (Finset.univ : Finset (V → D)) with
          assignment first = assignment second,
          weight assignment := by
            rw [Finset.sum_filter]
    _ = ∑ assignment :
          { assignment : V → D // assignment first = assignment second },
          weight assignment.1 := by
            apply Finset.sum_subtype
            intro assignment
            simp
    _ = ∑ restricted : ({ vertex : V // vertex ≠ second } → D),
          weight (e.symm restricted).1 := by
            apply Fintype.sum_equiv e
            intro assignment
            simp

end SymPlGH.Bridge
