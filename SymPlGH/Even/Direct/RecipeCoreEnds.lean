module

public import SymPlGH.Even.Direct.CapsOutCores

/-!
# The ends of the island cores of a recipe

Lemma 14.37 (an island is treated as one node; inside it the enlarged recursion and the closure on the input lines
of `N`), Lemma 14.22 (the island owner fed
by the vacuum) and Section 14 (the currents are old).

The island cores of a recipe have their ends in a set of letters `good` (`Expr.CoreEnds`) when, at every composite
whose first arm is a coupon of a closure label (`Expr.coreHead`) outside the other cores, the source word of the coupon
and the target word of the composite consist of letters with `good`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-- **The ends of the island cores of a recipe are in `good`** (Lemmas 14.22 and 14.37): at every
composite whose first arm is a coupon of a closure label, outside the other cores, the source word of the coupon and
the target word of the composite consist of letters with `good`. -/
def CoreEnds (core : ℕ → Bool) (ws : WordProgram) (good : Letter → Prop) : SymPlGH.Record.Direct.Expr → Prop
  | .comp f g => if f.coreHead core = true then (∀ a ∈ f.src ws, good a) ∧ ∀ a ∈ g.tgt ws, good a
      else CoreEnds core ws good f ∧ CoreEnds core ws good g
  | .tensor f g => CoreEnds core ws good f ∧ CoreEnds core ws good g
  | _ => True

end Expr

end SymPlGH.Record.Direct
