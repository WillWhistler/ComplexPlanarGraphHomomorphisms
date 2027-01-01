module

public import SymPlGH.Bridge.Palette.PaletteAnyWidthRotateLastPortPrinter
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
/-!
# Uniform actual charged-passage step

The fixed named mirror gate is appended to an input-width positive
host.  Its entire negative input block is closed, and the final
physical port is rotated through the cut.  Every operation is a
source-paid standard-TM2 program on complete raw-backed gadget codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- One physical mirror charged passage for every positive host-prefix
width, using the actual gate supplied by the fixed palette resources. -/
noncomputable def anyWidthCyclicLeftPassageStepPrinter
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveBlockHostInput F d ((k+1)+1))
      (AnyWidthGadget F d)
      (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  (anyWidthRotateProgramRawBacked signatureEncoding).comp
    (anyWidthBlockOperatorPrinter ((k+1)+1) ((k+1)+1)
      resources.leftGate signatureEncoding)

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

/-- Each named cyclic passage preserves the encoded boundary width,
including on raw-backed inputs lacking a palette witness. -/
theorem anyWidthCyclicLeftPassageStepPrinter_run_width
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : PositiveBlockHostInput F d ((k+1)+1)) :
    ((anyWidthCyclicLeftPassageStepPrinter k R resources
      signatureEncoding).run input).1 = input.val.1 := by
  change ((anyWidthBlockOperatorPrinter ((k+1)+1) ((k+1)+1)
      resources.leftGate signatureEncoding).run input).1 = _
  rw [anyWidthBlockOperatorPrinter_run_width]
  have hwide := input.property
  omega

end SymPlGH.Bridge
