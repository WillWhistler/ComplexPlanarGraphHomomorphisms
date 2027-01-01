module

public import SymPlGH.Paper.Section14CompositeBodies

/-! The colour cap of a detached readout pairs the first two legs of the local tensor.
All other pairings use auxiliary wires. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) (Q : W → Prop)

/-- The cap consumes the leading two legs of the local tensor. The length equation
lets us push later internal cup insertions through the cap. -/
def ReadCapShape (d : Disc W A) (L Y R : List W) : Prop :=
  L = [] ∧ Y.length = 1 ∧ (Disc.front K d).length = R.length + 2 ∧
  ∃ p t a b w r, d = .local p (some t) (.leg (a :: b :: w) r)

mutual
/-- Every pairing is on old wires or closes a colour cap directly over a local tensor. -/
def Disc.SafePairs : Disc W A → Prop
  | .local _ _ b => Body.SafePairs b
  | .wrap _ _ _ d => Disc.SafePairs d
  | .bend _ => True
  | .pairing d L Y R _ => Disc.SafePairs d ∧ ((∀ a ∈ Y, Q a) ∨ ReadCapShape K d L Y R)
  | .bendFront _ d _ => Disc.SafePairs d

/-- The invariant through juxtaposition of discs. -/
def Body.SafePairs : Body W A → Prop
  | .nil => True
  | .disc d r => Disc.SafePairs d ∧ Body.SafePairs r
  | .leg _ r => Body.SafePairs r
end

end SymPlGH.Paper.Section14Composite
