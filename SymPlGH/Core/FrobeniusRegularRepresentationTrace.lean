module

public import SymPlGH.Core.FrobeniusRegularPointRepresentation
public import SymPlGH.Core.SplitMatrixAlgebraRegularTrace
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Trace in the supported regular representation

The coordinate operator on the support represents
left multiplication on the actual state algebra. Its
ordinary matrix trace is thus the regular trace, with
the size of each matrix block as its multiplicity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

variable {m : Matrix X (X × X) ℂ} (P : Matrix X X ℂ) {η : Matrix X Unit ℂ}
variable (E : Matrix X H ℂ) (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
variable (output : P * m = m)
variable (left_input : m * (P ⊗ₖ (1 : Matrix X X ℂ)) = m)

local notation "A" => frobeniusRegularMatrixAlgebra m E P iso range output left_input

end SymPlGH.CopyPartition
