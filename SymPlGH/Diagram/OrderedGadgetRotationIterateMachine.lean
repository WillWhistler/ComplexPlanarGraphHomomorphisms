module

public import SymPlGH.Diagram.OrderedGadgetRotationMachine
public import SymPlGH.Complexity.Structured.Basic

/-!
# Fixed-count cyclic rotation of typed gadget boundaries

For each fixed number of steps, compose the one-step standard TM2 that
rotates a typed gadget's external boundary. The resulting program has the
exact recursive semantics of `rotateExternalN` and retains a polynomial
encoded-output bound. The step count is a parameter of the finite machine,
not an unbounded binary input to this program.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d n : ℕ}

/-- A standard polynomial-time TM2 for any fixed number of external
boundary rotations. -/
noncomputable def rotateExternalNProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    (steps : ℕ) →
      Program (OrderedGadget R d n) (OrderedGadget R d n)
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding)
  | 0 => Program.identity (rawBackedBitEncoding signatureEncoding)
  | steps + 1 =>
    (rotateExternalNProgramRawBacked signatureEncoding steps).comp
      (rotateExternalProgramRawBacked signatureEncoding)

/-- The raw-backed iterated rotation program rotates the external ports. -/
@[simp]
theorem rotateExternalNProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (steps : ℕ) (gadget : OrderedGadget R d n) :
    (rotateExternalNProgramRawBacked signatureEncoding steps).run gadget =
      rotateExternalN steps gadget := by
  induction steps generalizing gadget with
  | zero =>
      rfl
  | succ steps induction =>
      change
        (rotateExternalNProgramRawBacked signatureEncoding steps).run
            gadget.rotateExternal =
          rotateExternalN steps gadget.rotateExternal
      exact induction gadget.rotateExternal

end SymPlGH.Diagram.OrderedGadget
