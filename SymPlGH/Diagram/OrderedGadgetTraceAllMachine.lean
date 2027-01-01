module

public import SymPlGH.Diagram.OrderedGadgetTraceAll
public import SymPlGH.Diagram.OrderedGadgetPartialTraceMachine

/-!
# Standard-machine complete trace at fixed width

Repeatedly compose the certified last-wire closure machine. At each fixed
operator width, this is a standard polynomial-time TM2 with a polynomial
bound on the complete encoded output.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A fixed-width standard machine for closing every operator wire. -/
noncomputable def traceAllProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    (width : ℕ) →
      Program
        (OrderedGadget R d (width + width))
        (OrderedGadget R d 0)
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding)
  | 0 =>
      castPortCountProgramRawBacked
        (R := R) (d := d)
        (show 0 + 0 = 0 by omega) signatureEncoding
  | width + 1 =>
      (traceAllProgramRawBacked signatureEncoding width).comp
        (partialTraceLastProgramRawBacked signatureEncoding width)

/-- The raw-backed trace program traces all pairs. -/
@[simp]
theorem traceAllProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ)
    (gadget : OrderedGadget R d (width + width)) :
    (traceAllProgramRawBacked signatureEncoding width).run gadget =
      traceAll width gadget := by
  induction width with
  | zero =>
      simp only [traceAllProgramRawBacked,
        castPortCountProgramRawBacked_run, traceAll]
  | succ width induction =>
      simp only [traceAllProgramRawBacked, Program.comp_run,
        partialTraceLastProgramRawBacked_run, traceAll]
      exact induction gadget.partialTraceLast

end SymPlGH.Diagram.OrderedGadget
