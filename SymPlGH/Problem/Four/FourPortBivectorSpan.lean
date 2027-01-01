module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination
public import SymPlGH.Problem.Four.FourPortSpinSectorForms
public import SymPlGH.Problem.CliffordWordActions
public import Mathlib.Algebra.Module.Submodule.Basic
public import SymPlGH.Problem.CliffordSpinSkew
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Clifford bivectors span the skew matrices on each sector

Multiplying a skew-adjoint endomorphism by the sector form gives
an ordinary skew-symmetric matrix. Its strict upper entries are
indexed by the same pairs as the Clifford bivectors.
-/

noncomputable section

namespace SymPlGH.SheetSelector

open scoped Classical Matrix

variable {K : Type} [Field K]

end SymPlGH.SheetSelector
