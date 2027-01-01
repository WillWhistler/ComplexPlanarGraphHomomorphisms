module

public import SymPlGH.Problem.Four.FourPortTernarySew

/-!
# Phase ratios on a live ternary parity

A square root of one ratio of four entries suffices for three
one-port phases. This formulation records the root used in the
field of the placed phase edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators

variable {K : Type} [Field K]

/-- Number the two halves of a ternary parity by the first
two bits, with the third bit forced. -/
def ternaryParityWord (p a b : Bool) : Cube 3 := ![a,b,(b.xor a).xor p]

/-- The parity word with parity `p` has parity `p`. -/
@[simp] theorem ternaryOdd_ternaryParityWord (p a b : Bool) :
    ternaryOdd (ternaryParityWord p a b) = p := by
  cases p <;> cases a <;> cases b <;> rfl

end SymPlGH.SheetSelector
