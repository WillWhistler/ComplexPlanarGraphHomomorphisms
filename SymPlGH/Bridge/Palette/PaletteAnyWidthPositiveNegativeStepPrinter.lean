module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveJoinStepPrinter
public import SymPlGH.Bridge.Palette.PaletteAnyWidthLastFirstJoinPrinter
public import SymPlGH.Diagram.OrderedGadgetTwoClosureCastCode

/-!
# Uniform middle-pair closure for a fixed operator block

The host prefix may have any positive width.  The fixed negative-input
and positive-output block widths determine the middle-pair position
from the total boundary width.  The machine reads that width from the
complete raw-backed code and prints one actual pair closure.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] {d : ℕ}

/-- Subtract a fixed number from a unary boundary width. -/
noncomputable def subtractFixedUnary : (offset : ℕ) →
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding
  | 0 => Program.identity unaryNatBitEncoding
  | offset+1 => predecessorUnary.comp (subtractFixedUnary offset)

/-- The program subtracts a fixed offset. -/
@[simp] theorem subtractFixedUnary_run (offset width : ℕ) :
    (subtractFixedUnary offset).run width = width - offset := by
  induction offset with
  | zero => rfl
  | succ offset ih =>
      change (subtractFixedUnary offset).run width - 1 =
        width - (offset+1)
      rw [ih]
      omega

/-- A complete gadget wide enough to contain a nonempty host prefix,
two opposing blocks of width `m+1`, and `b` output ports. -/
abbrev PositiveNegativeStepInput (F : Type) (d m b : ℕ) :=
  {gadget : AnyWidthGadget F d // 2*m+3+b ≤ gadget.1}

/-- The bit encoding of `PositiveNegativeStepInput F d m b`. -/
noncomputable def positiveNegativeStepInputBitEncoding
    (m b : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveNegativeStepInput F d m b) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => 2*m+3+b ≤ gadget.1)

/-- The offset is the last port of the host-side positive block. -/
def positiveNegativeStepRequest (m b : ℕ)
    (input : PositiveNegativeStepInput F d m b) :
    AnyWidthOffsetClosureRequest F d := by
  let width := input.val.1
  let offset := width - (m+b+2)
  have hbound : offset+1 < width := by
    dsimp [offset]
    have hwide := input.property
    omega
  exact ⟨(input.val, offset), hbound⟩

/-- A single standard TM2 closes the selected middle pair for every
positive host-prefix width, preserving the whole signature payload. -/
noncomputable def positiveNegativeStepPrinter (m b : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveNegativeStepInput F d m b) (AnyWidthGadget F d)
      (positiveNegativeStepInputBitEncoding m b signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let erased := Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => 2*m+3+b ≤ gadget.1)
  let width := (anyWidthGadgetWidthProgram signatureEncoding).comp erased
  let offset := (subtractFixedUnary (m+b+2)).comp width
  let raw := erased.fanout offset
  have hbound : ∀ input : PositiveNegativeStepInput F d m b,
      (raw.run input).2 + 1 < (raw.run input).1.1 := by
    intro input
    simp only [raw, Program.fanout_run, offset, Program.comp_run,
      subtractFixedUnary_run, width, anyWidthGadgetWidthProgram_run,
      erased, Program.eraseSubtype_run]
    have hwide := input.property
    omega
  let request := raw.certifyOutput
    (predicate := fun output : AnyWidthGadget F d × ℕ =>
      output.2 + 1 < output.1.1) hbound
  let program := (anyWidthOffsetClosureProgramRawBacked
    signatureEncoding).comp request
  refine program.transport
    (fun input => (positiveNegativeStepRequest m b input).close) ?_
  intro input
  have hrequest : request.run input =
      positiveNegativeStepRequest m b input := by
    apply Subtype.ext
    change raw.run input =
      (input.val, input.val.1 - (m+b+2))
    simp only [raw, Program.fanout_run, offset,
      Program.comp_run, subtractFixedUnary_run,
      width, anyWidthGadgetWidthProgram_run,
      erased, Program.eraseSubtype_run]
  change (anyWidthOffsetClosureProgramRawBacked signatureEncoding).run
      (request.run input) =
        (positiveNegativeStepRequest m b input).close
  rw [hrequest]
  rfl

/-- The machine selects the same numeric adjacent pair as the
source-level middle-pair request. -/
theorem positiveNegativeStepPrinter_run (m b : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : PositiveNegativeStepInput F d m b) :
    (positiveNegativeStepPrinter m b signatureEncoding).run input =
      (positiveNegativeStepRequest m b input).close := by
  rfl

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

private theorem toLabelledCode_closePair_cast
    {n n' : ℕ} (h : n = n')
    (gadget : OrderedGadget F d n)
    (first second : Fin n) (hdistinct : first ≠ second)
    (first' second' : Fin n') (hdistinct' : first' ≠ second')
    (hfirst : first'.val = first.val)
    (hsecond : second'.val = second.val) :
    ((gadget.castPortCount h).closePair
      first' second' hdistinct').toLabelledCode =
      (gadget.closePair first second hdistinct).toLabelledCode := by
  cases h
  have hf : first' = first := Fin.ext hfirst
  have hs : second' = second := Fin.ext hsecond
  subst first'
  subst second'
  rfl

end SymPlGH.Bridge
