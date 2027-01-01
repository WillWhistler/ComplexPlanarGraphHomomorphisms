module

public import SymPlGH.Diagram.OrderedGadgetRectangularVertical
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine

/-!
# Standard machines for fixed-width rectangular composition

At fixed input, interface and output widths, the middle fold is a finite
composition of certified adjacent-pair closure machines. The final
standard two-tape program computes rectangular vertical composition on
complete typed gadget encodings and bounds its encoded output size.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- One fixed-width middle-pair closure as a standard TM2 program. -/
noncomputable def middleStepProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right remaining : ℕ) :
    Program
      (OrderedGadget R d
        (left + (remaining + 1) + (remaining + 1) + right))
      (OrderedGadget R d
        (left + remaining + remaining + right))
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  (castPortCountProgramRawBacked
    (R := R) (d := d)
    (show
      (left + (remaining + 1) + (remaining + 1) + right) - 2 =
        left + remaining + remaining + right by omega)
    signatureEncoding).comp
      (closePairProgramRawBacked signatureEncoding
        (middleLeftIndex left right remaining)
        (middleRightIndex left right remaining)
        (middleLeftIndex_ne_rightIndex left right remaining))

/-- `middleStepProgramRawBacked` computes `middleStep`. -/
@[simp] theorem middleStepProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right)) :
    (middleStepProgramRawBacked signatureEncoding
      left right remaining).run gadget =
        middleStep left right remaining gadget := by
  simp only [middleStepProgramRawBacked, Program.comp_run,
    castPortCountProgramRawBacked_run,
    closePairProgramRawBacked_run]
  rfl

/-- A fixed number of unequal-outer-width middle closures is a finite
standard TM2 program. -/
noncomputable def middleFoldProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right : ℕ) :
    (remaining : ℕ) →
      Program
        (OrderedGadget R d
          (left + remaining + remaining + right))
        (OrderedGadget R d (left + right))
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding)
  | 0 =>
    castPortCountProgramRawBacked
      (R := R) (d := d)
      (show left + 0 + 0 + right = left + right by omega)
      signatureEncoding
  | remaining + 1 =>
    (middleFoldProgramRawBacked signatureEncoding
      left right remaining).comp
        (middleStepProgramRawBacked signatureEncoding
          left right remaining)

/-- `middleFoldProgramRawBacked` computes `middleFold`. -/
@[simp] theorem middleFoldProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right)) :
    (middleFoldProgramRawBacked signatureEncoding
      left right remaining).run gadget =
        middleFold left right remaining gadget := by
  induction remaining with
  | zero =>
      simp only [middleFoldProgramRawBacked,
        castPortCountProgramRawBacked_run, middleFold]
  | succ remaining induction =>
      simp only [middleFoldProgramRawBacked, Program.comp_run,
        middleStepProgramRawBacked_run, middleFold]
      exact induction (middleStep left right remaining gadget)

/-- Standard polynomial-time TM2 for rectangular vertical composition
at each fixed triple of widths, with a complete output-size certificate. -/
noncomputable def rectangularVerticalComposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (a b c : ℕ) :
    Program
      (OrderedGadget R d (a + b) × OrderedGadget R d (b + c))
      (OrderedGadget R d (a + c))
      (prodBitEncoding
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding))
      (rawBackedBitEncoding signatureEncoding) := by
  let joined :=
    juxtaposeProgramRawBacked
      (m := a + b) (n := b + c)
      signatureEncoding
  let reassociate :=
    castPortCountProgramRawBacked
      (R := R) (d := d)
      (show (a + b) + (b + c) = a + b + b + c by omega)
      signatureEncoding
  let folded :=
    middleFoldProgramRawBacked signatureEncoding a c b
  exact
    ((folded.comp reassociate).comp joined).transport
      (fun input => input.1.rectangularVerticalCompose input.2)
      (by
        rintro ⟨first, second⟩
        simp only [folded, reassociate, joined,
          Program.comp_run, middleFoldProgramRawBacked_run,
          castPortCountProgramRawBacked_run]
        rfl)

end SymPlGH.Diagram.OrderedGadget
