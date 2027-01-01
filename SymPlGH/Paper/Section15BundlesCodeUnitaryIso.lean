module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

/-!
# Unitary isomorphisms of codes (Section 13)

A unitary isomorphism of codes `K → K'` (`CodeUnitaryIso`): a unitary with algebraic entries from the coordinates of
`K` to those of `K'` carrying the projection, the product and the unit of `K` to those of `K'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

/-- **A unitary isomorphism of codes** `K → K'`: a unitary `V` with algebraic entries from the coordinates of `K` to
those of `K'` carrying the projection, the product and the unit of `K` to those of `K'`. -/
structure CodeUnitaryIso (K K' : SymPlGH.Evaluation.Odd.Codes.FrobCode) where
  /-- The unitary. -/
  V : Matrix K'.H K.H ℂ
  iso : Vᴴ * V = 1
  coiso : V * Vᴴ = 1
  alg : ∀ i j, IsAlgebraic ℚ (V i j)
  P : V * K.P * Vᴴ = K'.P
  m : V * K.m * (Vᴴ ⊗ₖ Vᴴ) = K'.m
  η : V * K.η = K'.η

end SymPlGH.Paper.Section15Steps
