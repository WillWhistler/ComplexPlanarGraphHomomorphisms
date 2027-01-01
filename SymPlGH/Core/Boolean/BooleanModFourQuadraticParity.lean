module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar

/-!
# Parity of a Boolean mod-four quadratic phase

Reducing a mod-four quadratic phase modulo two removes its even polar
term. The resulting parity is additive, including across finite sums.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Reduction modulo two is additive on mod-four values. -/
theorem phaseParity_add (a b : ZMod 4) :
    phaseParity (a + b) = phaseParity a + phaseParity b := by
  apply evenLift_injective
  rw [phaseParity_evenLift, evenLift_add,
    phaseParity_evenLift, phaseParity_evenLift]
  ring

/-- An even polar contribution has zero parity. -/
theorem phaseParity_evenLift_zero (bit : ZMod 2) :
    phaseParity (evenLift bit) = 0 := by
  apply evenLift_injective
  rw [phaseParity_evenLift, evenLift_zero]
  fin_cases bit <;> decide

namespace BooleanModFourQuadratic

variable {V : Type*} [AddCommGroup V]
  [Module (ZMod 2) V]
  {C : LinearMap.BilinForm (ZMod 2) V}

/-- The parity of a quadratic phase is additive. -/
theorem phaseParity_add (Q : BooleanModFourQuadratic C) (x y : V) :
    phaseParity (Q (x + y)) =
      phaseParity (Q x) + phaseParity (Q y) := by
  rw [Q.polar, SymPlGH.Core.phaseParity_add,
    SymPlGH.Core.phaseParity_add, phaseParity_evenLift_zero]
  simp

end BooleanModFourQuadratic
end SymPlGH.Core
