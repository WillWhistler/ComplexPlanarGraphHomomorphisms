module

public import SymPlGH.Bridge.Palette.PaletteAnyWidthPositiveNegativeBundlePrinter
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle

/-!
# Applying a fixed actual block operator at variable host width

The operator is a fixed palette gadget.  The source-paid machine appends
it to a positive host and closes its entire negative input block.  The
host width varies in the input code; the operator block width is fixed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- A positive host with room for a fixed `m`-port operator input and
one untouched physical prefix port. -/
abbrev PositiveBlockHostInput (F : Type) (d m : ℕ) :=
  {gadget : AnyWidthGadget F d // m+1 ≤ gadget.1}

/-- The bit encoding of `PositiveBlockHostInput F d m`. -/
noncomputable def positiveBlockHostInputBitEncoding
    (m : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveBlockHostInput F d m) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => m+1 ≤ gadget.1)

/-- The complete code after adjoining the fixed operator is the input
to the middle-bundle printer. -/
def blockOperatorBundleRequest
    {palette : Palette F d} (m b : ℕ)
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b))
    (host : PositiveBlockHostInput F d m) :
    PositiveNegativeBundleInput F d m b := by
  let joined := host.val.juxtapose
    (⟨m+b, operator.gadget⟩ : AnyWidthGadget F d)
  have hbound : 2*m+b+1 ≤ joined.1 := by
    change 2*m+b+1 ≤ host.val.1+(m+b)
    have hwide := host.property
    omega
  exact ⟨joined, hbound⟩

/-- Attach and apply a fixed actual block operator, with the host
prefix width read from the encoded input gadget. -/
noncomputable def anyWidthBlockOperatorPrinter
    {palette : Palette F d} (m b : ℕ)
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveBlockHostInput F d m) (AnyWidthGadget F d)
      (positiveBlockHostInputBitEncoding m signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let erased := Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => m+1 ≤ gadget.1)
  let fixed := constant (positiveBlockHostInputBitEncoding m signatureEncoding)
    gadgetEncoding (⟨m+b, operator.gadget⟩ : AnyWidthGadget F d)
  let joined := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (erased.fanout fixed)
  have hbundle : ∀ input : PositiveBlockHostInput F d m,
      2*m+b+1 ≤ (joined.run input).1 := by
    intro input
    change 2*m+b+1 ≤ input.val.1 + (m+b)
    have hwide := input.property
    omega
  let typed := joined.certifyOutput
    (predicate := fun gadget : AnyWidthGadget F d =>
      2*m+b+1 ≤ gadget.1) hbundle
  let program := (positiveNegativeBundlePrinter b m signatureEncoding).comp typed
  refine program.transport
    (fun input => (positiveNegativeBundlePrinter b m signatureEncoding).run
      (blockOperatorBundleRequest m b operator input)) ?_
  intro input
  have hrequest : typed.run input =
      blockOperatorBundleRequest m b operator input := by
    apply Subtype.ext
    change joined.run input =
      input.val.juxtapose
        (⟨m+b, operator.gadget⟩ : AnyWidthGadget F d)
    rfl
  change (positiveNegativeBundlePrinter b m signatureEncoding).run
      (typed.run input) = _
  rw [hrequest]

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

/-- Applying an `m`-input, `b`-output fixed operator removes `m`
host ports and creates `b` output ports, at every encoded host width. -/
theorem anyWidthBlockOperatorPrinter_run_width
    {palette : Palette F d} (m b : ℕ)
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : PositiveBlockHostInput F d m) :
    ((anyWidthBlockOperatorPrinter m b operator
      signatureEncoding).run input).1 = input.val.1 - m + b := by
  change ((positiveNegativeBundlePrinter b m signatureEncoding).run
    (blockOperatorBundleRequest m b operator input)).1 = _
  rw [positiveNegativeBundlePrinter_run_width]
  change (input.val.1 + (m+b)) - 2*m = input.val.1 - m + b
  have hwide := input.property
  omega

end SymPlGH.Bridge
