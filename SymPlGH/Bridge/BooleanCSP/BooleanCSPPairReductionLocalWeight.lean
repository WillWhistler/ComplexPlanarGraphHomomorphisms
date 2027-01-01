module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyNumericDegreeCorrect
public import Mathlib.Algebra.BigOperators.Ring.Nat
/-!
# The local weight calculation in the planar pair reduction

The construction uses the pair `[1,w] ⊗ [1,w]`.  At a variable of
original degree `k`, let `e` pair edges connect it to another variable.
The remaining `(k-e)/2` pair vertices each attach twice to this
variable.  When `e ≤ k` and `k+e` is even, exactly `k` pair endpoints
meet the variable, so its common Boolean state receives weight `w^k`
at state one and weight one at state zero.

This is the local algebraic identity.  Its use as a reduction needs the
attachment counts and the complete incidence code of a planar face
pairing.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {K : Type*} [CommSemiring K]

/-- The unary `[1,w]` used by the rank-one pair. -/
def pairReductionUnary (w : K) (state : Fin 2) : K :=
  if state = 0 then 1 else w

/-- The pair reduction unary is one at `0`. -/
@[simp] theorem pairReductionUnary_zero (w : K) :
    pairReductionUnary w 0 = 1 := by
  simp [pairReductionUnary]

/-- The pair reduction unary is `w` at `1`. -/
@[simp] theorem pairReductionUnary_one (w : K) :
    pairReductionUnary w 1 = w := by
  simp [pairReductionUnary]

end SymPlGH.Bridge
