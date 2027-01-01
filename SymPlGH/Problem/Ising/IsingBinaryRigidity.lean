module

public import SymPlGH.Problem.Ising.IsingMonomialFrame
public import SymPlGH.Problem.Ising.IsingRectangleWeights
public import SymPlGH.Problem.Ising.IsingFaceProbes

/-!
# Untied binary rigidity

A product dressing normalizes three live corners of a support
face to one, two and two. A negative square minor would give the
fourth weight minus four. Its correlation contradicts the product
diagonal law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH
open scoped Classical BigOperators Matrix

local notation "flipBit" => PlanarHom.Boolean.flip

variable {d : ℕ} {K : Type*} [Field K] [CharZero K]

namespace UntiedBinaryFrame

variable (F : UntiedBinaryFrame d K)

end UntiedBinaryFrame

end SymPlGH.IsingProbes
