module

public import SymPlGH.Even.Direct.CapsOutCores

/-!
# The ports of a recipe outside its island cores

Lemma 14.23 (every owner is an old-only disk), Theorem 14.1 (everything but the strands, their COPY maps, the chart and
the host is old) and Lemma 14.37 (the enlarged leaf of a decoder closes the dual strand between the two rails, inside
the island core).

A recipe reads good letters at its ports outside its island cores (`Expr.PortsIn`) when every coupon, identity, cup and
cap outside the composites whose first arm is a coupon of a closure label (`Expr.coreHead`) reads words of good
letters, a coupon at its source and at its target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-- **The ports of a recipe outside its island cores read good letters** (Lemmas 14.23 and 14.37): the
source and the target word of every coupon, and the word of every identity, cup and cap, outside the composites whose
first arm is a coupon of a closure label, consist of letters with `good`. -/
def PortsIn (core : ℕ → Bool) (ws : WordProgram) (good : Letter → Prop) : SymPlGH.Record.Direct.Expr → Prop
  | .coupon _ s t => (∀ a ∈ ws.word s, good a) ∧ (∀ a ∈ ws.word t, good a)
  | .identity w | .cup w | .cap w => ∀ a ∈ ws.word w, good a
  | .comp f g => f.coreHead core = true ∨ (PortsIn core ws good f ∧ PortsIn core ws good g)
  | .tensor f g => PortsIn core ws good f ∧ PortsIn core ws good g

end Expr

end SymPlGH.Record.Direct
