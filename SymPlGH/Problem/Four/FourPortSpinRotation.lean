module

public import SymPlGH.Problem.CliffordPairActions
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rotation of the four-port parity pairing

The cyclic change of boundary cut exchanges the two alternating
pairs of bits. The resulting form is multiplied by the total
parity sign on each sector.
-/

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K]

end SymPlGH.SheetSelector
