module

public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cramer coordinates for accepted feature-row witnesses

The accepted feature rows restricted to their distinct pivot columns
form an invertible square matrix. Any coefficient witness for a row
in their span is therefore unique and each coefficient is a quotient
of a determinant with one selected row replaced by the witnessed
pivot-value row. This is the algebraic height interface for the
compact builder's normalized sample coefficients; its actual witness
lists and bit encoding are linked in a later theorem.
-/

namespace SymPlGH.Bridge

open Matrix

variable {K ι : Type*} [Field K]
  [Fintype ι] [DecidableEq ι]

end SymPlGH.Bridge
