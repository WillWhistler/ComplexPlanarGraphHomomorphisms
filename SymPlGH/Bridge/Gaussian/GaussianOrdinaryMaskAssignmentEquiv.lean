module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalModeSupport

/-!
# Boolean assignments and physical wire masks

A physical mask in the partial-cup expansion chooses the zero state on
its edges. Its complement chooses the occupied state. This finite
equivalence is independent of chart support and of the matrix entries.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open scoped Classical

/-- The ordinary Boolean assignment selected by a physical wire mask. -/
def ordinaryAssignmentOfWireMask {e : ℕ}
    (mask : Finset (Fin e)) : Fin e → Fin 2 :=
  fun edge => if edge ∈ mask then 0 else 1

/-- The physical wire mask selecting the zero state of an assignment. -/
def ordinaryWireMaskOfAssignment {e : ℕ}
    (assignment : Fin e → Fin 2) : Finset (Fin e) :=
  Finset.univ.filter fun edge => assignment edge = 0

/-- The assignment of a wire mask has the occupation bits of that mask. -/
theorem ordinaryAssignmentOfWireMask_occupation {e : ℕ}
    (mask : Finset (Fin e)) :
    ordinaryOccupationBits (ordinaryAssignmentOfWireMask mask) =
      ordinaryOccupationOfWireMask mask := by
  funext edge
  by_cases h : edge ∈ mask <;>
    simp [ordinaryOccupationBits, ordinaryOccupationOfWireMask,
      ordinaryAssignmentOfWireMask, h]

/-- An edge lies in the wire mask of an assignment exactly when it is assigned `0`. -/
theorem ordinaryWireMaskOfAssignment_apply {e : ℕ}
    (assignment : Fin e → Fin 2) (edge : Fin e) :
    edge ∈ ordinaryWireMaskOfAssignment assignment ↔
      assignment edge = 0 := by
  simp [ordinaryWireMaskOfAssignment]

/-- The wire mask of the assignment of a mask is the mask. -/
theorem ordinaryWireMaskOfAssignment_ofWireMask {e : ℕ}
    (mask : Finset (Fin e)) :
    ordinaryWireMaskOfAssignment
      (ordinaryAssignmentOfWireMask mask) = mask := by
  ext edge
  by_cases h : edge ∈ mask <;>
    simp [ordinaryWireMaskOfAssignment_apply,
      ordinaryAssignmentOfWireMask, h]

/-- The assignment of the wire mask of an assignment is the assignment. -/
theorem ordinaryAssignmentOfWireMask_ofAssignment {e : ℕ}
    (assignment : Fin e → Fin 2) :
    ordinaryAssignmentOfWireMask
      (ordinaryWireMaskOfAssignment assignment) = assignment := by
  funext edge
  by_cases h : assignment edge = 0
  · simp [ordinaryAssignmentOfWireMask,
      ordinaryWireMaskOfAssignment_apply, h]
  · have hone : assignment edge = 1 := by
      omega
    simp [ordinaryAssignmentOfWireMask,
      ordinaryWireMaskOfAssignment_apply, hone]

/-- Every physical mask is exactly one official Boolean edge
assignment, and conversely. -/
def ordinaryWireMaskAssignmentEquiv (e : ℕ) :
    Finset (Fin e) ≃ (Fin e → Fin 2) where
  toFun := ordinaryAssignmentOfWireMask
  invFun := ordinaryWireMaskOfAssignment
  left_inv := ordinaryWireMaskOfAssignment_ofWireMask
  right_inv := ordinaryAssignmentOfWireMask_ofAssignment

/-- Reindex any finite physical-mask sum as an official assignment
sum. No support restriction or coefficient hypothesis is needed. -/
theorem ordinaryWireMaskSum_eq_assignmentSum
    {e : ℕ} {K : Type*} [AddCommMonoid K]
    (term : Finset (Fin e) → K) :
    (∑ mask : Finset (Fin e), term mask) =
      ∑ assignment : Fin e → Fin 2,
        term (ordinaryWireMaskOfAssignment assignment) := by
  exact Fintype.sum_equiv (ordinaryWireMaskAssignmentEquiv e)
    term (fun assignment =>
      term (ordinaryWireMaskOfAssignment assignment))
    (by intro mask; simp [ordinaryWireMaskAssignmentEquiv,
      ordinaryWireMaskOfAssignment_ofWireMask])

end SymPlGH.Bridge.Gaussian
