module

public import SymPlGH.Diagram.OrderedGadgetHorizontal

/-! # Casting a gadget's type-level port count preserves its numeric shape -/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

/-- Casting the port count of a gadget does not change its shape. -/
theorem castPortCount_shape {R : Type*} {d m n : ℕ}
    (hcount : m = n) (gadget : OrderedGadget R d m) :
    (gadget.castPortCount hcount).shape = gadget.shape := by
  cases hcount
  rfl

end SymPlGH.Diagram.OrderedGadget
