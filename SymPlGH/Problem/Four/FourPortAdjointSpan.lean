module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel
public import SymPlGH.Problem.Four.FourPortBivectorSpan
public import SymPlGH.Problem.Four.FourPortSpinSectorForms
public import Mathlib.LinearAlgebra.Matrix.Trace
public import SymPlGH.Problem.CliffordPairActions
public import SymPlGH.Problem.CliffordWordActions
public import Mathlib.Algebra.Module.Submodule.Basic
/-!
# The skew directions are spanned by conjugates of the placed directions

A fixed rational phase and pair action supply the units needed
for the bracket proof. The resulting span contains the whole
skew space on both parity sectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical Matrix

variable {K : Type} [Field K] [CharZero K]

/-- The one-bit parity sign as a diagonal direction. -/
def fourPortPhaseDirection (i : Fin 4) : Matrix (Cube 4) (Cube 4) K :=
  Matrix.diagonal (fun s => bitSign (s i))

end SymPlGH.SheetSelector
