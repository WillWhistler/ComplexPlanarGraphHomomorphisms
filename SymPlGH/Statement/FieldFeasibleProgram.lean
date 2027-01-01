module

public import SymPlGH.Statement.FieldLastCoordinateProgram
public import SymPlGH.Bridge.Rational.RationalGaussianPhysicalSystemSource

/-!
# Solvability of a linear system over a presented field

Lemma 15.24: independent columns of this product are kept; elimination by minors, or fraction-free
elimination with pivoting, keeps intermediate systems within the same polynomial bound; and Gram inversion
and the choice of independent columns are linear algebra of polynomial size on numbers of polynomial
height, by the determinant bound in the fixed field.

A system `A z = b` over a presented number field `K` is solvable exactly when its regular
representation over `ℚ` is (`FieldSolve.rationalSystem_iff`), which the rational feasibility
program decides (`rationalGaussianPhysicalSystemFeasibilityProgram_feasible_iff`). A column is
independent of a list of columns exactly when the system with those columns and the column as
right-hand side is not solvable.

* `fieldFeasibleProgram P`: the test, on `((rows of A, b), markers)`.
* `fieldFeasibleProgram_iff`: it accepts exactly the solvable systems.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Core
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

/-- **The solvability test over the presented field.** -/
def fieldFeasibleProgram :
    Program ((List (List P.K) × List P.K) × List Unit) Bool (fieldSystemBits P) boolBitEncoding :=
  rationalGaussianPhysicalSystemFeasibilityProgram.comp (rationalSystemProgram P 1)

/-- **The test accepts exactly the solvable systems.** -/
theorem fieldFeasibleProgram_iff {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) P.K) (b : Fin m → P.K) :
    (fieldFeasibleProgram P).run
        ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) = true ↔
      ∃ z : Fin (n + 1) → P.K, A.mulVec z = b := by
  have hlist : (rationalSystemProgram P 1).run
      ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      ((List.ofFn fun r => List.ofFn (ratMatrix P 1 A r), List.ofFn (ratRhs P b)),
        List.replicate ((n + 1) * P.dimension) ()) := by
    simp only [rationalSystemProgram, Program.parallel_run, coefficientProgram_run, rhsProgram_run,
      markerProgram_run]
  rw [fieldFeasibleProgram, Program.comp_run, hlist,
    rationalGaussianPhysicalSystemFeasibilityProgram_feasible_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fieldOfRat P 1 x, (rationalSystem_iff P 1 A b x).mp hx⟩
  · rintro ⟨z, hz⟩
    refine ⟨ratOfField P 1 z, (rationalSystem_iff P 1 A b _).mpr ?_⟩
    rw [fieldOfRat_ratOfField, hz]

end SymPlGH.Statement.FieldSolve
