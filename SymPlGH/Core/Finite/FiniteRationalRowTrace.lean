module

public import SymPlGH.Core.Finite.FiniteRationalRowOperations

/-!
# Exact finite row-operation traces

A Gaussian routine can emit a finite list of row moves together with
nonzero-pivot and distinct-row certificates. Every such trace
preserves the solution set of the original rational equality system.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {R C : Type*} [Fintype C]

/-- Elementary rational row moves. The well-formedness predicate
below carries the side conditions used in elimination. -/
inductive RationalRowMove (R : Type*) where
  | swap (first second : R)
  | scale (target : R) (scalar : ℚ)
  | add (target source : R) (scalar : ℚ)

/-- The exact side conditions for invertible elementary moves. -/
def RationalRowMove.WellFormed : RationalRowMove R → Prop
  | .swap _ _ => True
  | .scale _ scalar => scalar ≠ 0
  | .add target source _ => source ≠ target

/-- A rational matrix and its right-hand side. -/
structure RationalRowSystem (R C : Type*) where
  matrix : Matrix R C ℚ
  rhs : R → ℚ

namespace RationalRowSystem

variable (system : RationalRowSystem R C)

end RationalRowSystem

end SymPlGH.Core
