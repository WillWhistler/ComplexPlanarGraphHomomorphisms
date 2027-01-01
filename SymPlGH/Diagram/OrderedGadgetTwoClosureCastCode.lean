module

public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.OrderedGadgetPairGlue
public import SymPlGH.Diagram.OrderedGadgetHorizontal

/-!
# Two closures commute with proof-level boundary casts

The complete labelled code depends on the numeric shape and vertex
labels, not the choice of equal natural-number expressions used to
type intermediate boundary widths. This lemma is used by dynamic
printers whose numeric widths are read from input codes.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

variable {R : Type} {d : ℕ}

/-- A boundary-width cast is absent from the complete labelled code. -/
theorem toLabelledCode_castPortCount
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget R d m) :
    (gadget.castPortCount h).toLabelledCode =
      gadget.toLabelledCode := by
  cases h
  rfl

end SymPlGH.Diagram.OrderedGadget
