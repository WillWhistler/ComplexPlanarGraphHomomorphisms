module

public import SymPlGH.Problem.Primary.PrimaryFourierWordPayment
public import SymPlGH.Problem.CoefficientFieldBranches
public import SymPlGH.Problem.GridCoreInvertibility

/-!
# Transporting the original phased block into the common number field

The class labels, degree periods and residue choices are unchanged.
The public query to the original field converts its answer by
the fixed forward coordinate map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ}
    (D : TwinPhaseCompletionData F l r q q)
    (E : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] E.K)

/-- Embed phases and the quotient without changing the physical
numbers, classes or residues. -/
def mapField : TwinPhaseCompletionData E l r q q where
  leftClass := D.leftClass
  rightClass := D.rightClass
  core i j := φ (D.core i j)
  leftPhase i := φ (D.leftPhase i)
  rightPhase i := φ (D.rightPhase i)
  period := D.period
  period_pos := D.period_pos
  leftPhase_pow i := by rw [← map_pow,D.leftPhase_pow,map_one]
  rightPhase_pow i := by rw [← map_pow,D.rightPhase_pow,map_one]
  couponExponent := D.couponExponent

local notation "G" => D.mapField E φ

set_option backward.isDefEq.respectTransparency false in
/-- A full common order on the normalized moment rows is a finite
root-or-zero bound for the original word compiler. -/
def normalizedMomentAtProductRoots (modulus : ℕ) (positive : 0 < modulus)
    (roots : ∀ side degree i, D.normalizedMomentAt side degree i = 0 ∨
      D.normalizedMomentAt side degree i ^ modulus = 1) :
    ProductRootResources D.normalizedCompletedPresentation where
  leftOrder := modulus
  leftPositive := positive
  leftRootOrZero := fun mark i => by
    let d := Fin.cast D.normalizedCompleted_leftFields_length mark
    have read : D.normalizedCompletedPresentation.leftFields.get mark i = D.normalizedMomentAt false d.val i := by
      change (List.ofFn D.normalizedLeftMoment).get (Fin.cast List.length_ofFn.symm d) i =
        D.normalizedLeftMoment (D.degreeResidue d.val) i
      rw [List.get_ofFn]
      congr 1
      exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)
    rw [read]
    exact roots false d.val i
  rightOrder := modulus
  rightPositive := positive
  rightRootOrZero := fun mark i => by
    let d := Fin.cast D.normalizedCompleted_rightFields_length mark
    have read : D.normalizedCompletedPresentation.rightFields.get mark i = D.normalizedMomentAt true d.val i := by
      change (List.ofFn D.normalizedRightMoment).get (Fin.cast List.length_ofFn.symm d) i =
        D.normalizedRightMoment (D.degreeResidue d.val) i
      rw [List.get_ofFn]
      congr 1
      exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)
    rw [read]
    exact roots true d.val i

end SymPlGH.TwoSorted.TwinPhaseCompletionData
