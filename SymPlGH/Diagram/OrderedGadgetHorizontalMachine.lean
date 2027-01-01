module

public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Diagram.OrderedGadgetRotationIterateMachine
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-machine horizontal juxtaposition of operator gadgets

The semantic operation is already a fixed half-turn, disjoint union, final
fixed rotation, and type-level reassociation of the boundary count. This
module composes the corresponding standard TM2 programs under the same
raw-backed encoding. Both operator widths are fixed program parameters.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Casting only the proof-level boundary width changes no encoded bit. -/
noncomputable def castPortCountProgramRawBacked
    {m n : ℕ} (hcount : m = n)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (OrderedGadget R d m) (OrderedGadget R d n)
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) := by
  cases hcount
  exact (Program.identity
    (rawBackedBitEncoding signatureEncoding)).transport
      (castPortCount rfl)
      (by intro gadget; rfl)

/-- The cast program sends the raw-backed word of a gadget to that of its cast, which is the same
    word. -/
@[simp]
theorem castPortCountProgramRawBacked_run
    {m n : ℕ} (hcount : m = n)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d m) :
    (castPortCountProgramRawBacked hcount signatureEncoding).run gadget =
      gadget.castPortCount hcount := by
  cases hcount
  rfl

end SymPlGH.Diagram.OrderedGadget
