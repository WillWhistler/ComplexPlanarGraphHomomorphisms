module

public import SymPlGH.Diagram.OrderedGadgetVertical
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine

/-!
# Standard-machine vertical composition of operator gadgets

For each fixed operator width, the nested vertical gluing is a
finite composition of typed adjacent-pair closure machines. Type-level
boundary-count casts change no encoded bytes. The resulting standard TM2
computes the exact vertical product, including width zero, and has a
polynomial bound on its complete encoded output.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- One standard-machine closure of the adjacent middle ports. -/
noncomputable def verticalStepProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outerWidth remaining : ℕ) :
    Program
      (OrderedGadget R d
        (outerWidth + (remaining + 1) +
          (remaining + 1) + outerWidth))
      (OrderedGadget R d
        (outerWidth + remaining + remaining + outerWidth))
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  (castPortCountProgramRawBacked
    (R := R) (d := d)
    (show
      (outerWidth + (remaining + 1) +
          (remaining + 1) + outerWidth) - 2 =
        outerWidth + remaining + remaining + outerWidth by omega)
    signatureEncoding).comp
      (closePairProgramRawBacked signatureEncoding
        (verticalLeftIndex outerWidth remaining)
        (verticalRightIndex outerWidth remaining)
        (verticalLeftIndex_ne_rightIndex outerWidth remaining))

/-- `verticalStepProgramRawBacked` computes `verticalStep`. -/
@[simp] theorem verticalStepProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R d
      (outerWidth + (remaining + 1) +
        (remaining + 1) + outerWidth)) :
    (verticalStepProgramRawBacked signatureEncoding
      outerWidth remaining).run gadget =
        verticalStep outerWidth remaining gadget := by
  simp only [verticalStepProgramRawBacked, Program.comp_run,
    castPortCountProgramRawBacked_run,
    closePairProgramRawBacked_run]
  rfl

/-- A fixed number of middle-pair closures is a finite standard TM2. -/
noncomputable def verticalFoldProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outerWidth : ℕ) :
    (remaining : ℕ) →
      Program
        (OrderedGadget R d
          (outerWidth + remaining + remaining + outerWidth))
        (OrderedGadget R d (outerWidth + outerWidth))
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding)
  | 0 =>
    castPortCountProgramRawBacked
      (R := R) (d := d)
      (show outerWidth + 0 + 0 + outerWidth =
        outerWidth + outerWidth by omega)
      signatureEncoding
  | remaining + 1 =>
    (verticalFoldProgramRawBacked signatureEncoding
      outerWidth remaining).comp
        (verticalStepProgramRawBacked signatureEncoding
          outerWidth remaining)

/-- `verticalFoldProgramRawBacked` computes `verticalFold`. -/
@[simp] theorem verticalFoldProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R d
      (outerWidth + remaining + remaining + outerWidth)) :
    (verticalFoldProgramRawBacked signatureEncoding
      outerWidth remaining).run gadget =
        verticalFold outerWidth remaining gadget := by
  induction remaining with
  | zero =>
      simp only [verticalFoldProgramRawBacked,
        castPortCountProgramRawBacked_run, verticalFold]
  | succ remaining induction =>
      simp only [verticalFoldProgramRawBacked, Program.comp_run,
        verticalStepProgramRawBacked_run, verticalFold]
      exact induction (verticalStep outerWidth remaining gadget)

end SymPlGH.Diagram.OrderedGadget
