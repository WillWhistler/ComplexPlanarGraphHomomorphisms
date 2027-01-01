module

public import SymPlGH.Problem.CliffordPairActions
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import SymPlGH.Problem.CliffordWordActions
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Clifford bivectors are skew for the four-port pairing

Complementing the bits before a position contributes its prefix
parity. The alternating pairing sign then gives the skew relation.
-/

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K]

end SymPlGH.SheetSelector
