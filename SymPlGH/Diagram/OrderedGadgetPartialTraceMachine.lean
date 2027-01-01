module

public import SymPlGH.Diagram.OrderedGadgetPartialTrace
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine

/-!
# Standard-machine last-wire partial trace

For each fixed operator width, closing the adjacent middle ports is a
standard polynomial-time TM2 on raw-backed gadget encodings. The composed
program inherits a polynomial bound on its complete encoded output.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Compute one typed outer-wire partial trace on the standard machine. -/
noncomputable def partialTraceLastProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    Program
      (OrderedGadget R d ((width + 1) + (width + 1)))
      (OrderedGadget R d (width + width))
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  (castPortCountProgramRawBacked
    (R := R) (d := d)
    (show ((width + 1) + (width + 1)) - 2 = width + width
      by omega)
    signatureEncoding).comp
      (closePairProgramRawBacked signatureEncoding
        (traceLastColumnPort width) (traceLastRowPort width)
        (traceLastColumnPort_ne_rowPort width))

/-- The raw-backed partial trace program traces the last pair. -/
@[simp]
theorem partialTraceLastProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ)
    (gadget : OrderedGadget R d ((width + 1) + (width + 1))) :
    (partialTraceLastProgramRawBacked signatureEncoding width).run
        gadget = gadget.partialTraceLast := by
  simp only [partialTraceLastProgramRawBacked, Program.comp_run,
    castPortCountProgramRawBacked_run, closePairProgramRawBacked_run]
  rfl

end SymPlGH.Diagram.OrderedGadget
