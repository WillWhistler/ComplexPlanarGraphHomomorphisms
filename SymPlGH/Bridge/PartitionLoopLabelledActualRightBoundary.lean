module

public import SymPlGH.Bridge.PartitionLoopMixedSquareCapTurnProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawBackedSize
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed labelled actual right boundaries

A raw actual gadget does not determine its palette labels when the palette
contains repeated signatures. This input carries both the raw right-boundary
gadget and a physically encoded labelled code. An erased witness checks that
the chosen labels describe that very gadget. The standard machine copies the
chosen labelled code from the input product.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable (palette : Palette F d)

/-- A right-shore actual gadget together with one explicitly chosen palette
labelling. The existence witness is erased; the full labelled code is bytes. -/
def LabelledActualRightBinaryInput :=
  {entry : ActualRightBinaryBoundaryCode palette ×
      LabelledCode (fun _ => Bool × ℕ) //
    ∃ cert : PaletteFlagGadget palette entry.1.val,
      cert.typedColour = (fun _ : Fin 2 => false) ∧
        cert.labelledCode = entry.2}

/-- The chosen palette labels are physically encoded as a complete labelled
code. Both matching and right-shore certificates have zero bit cost. -/
noncomputable def labelledActualRightBinaryInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (LabelledActualRightBinaryInput palette) :=
  BitEncoding.restrict
    (prodBitEncoding
      (actualRightBinaryBoundaryBitEncoding palette signatureEncoding)
      closedLabelledRawBackedBitEncoding) _

/-- The chosen labels and the raw gadget form an actual formal boundary. -/
noncomputable def LabelledActualRightBinaryInput.toFormalBoundary
    (input : LabelledActualRightBinaryInput palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) := by
  classical
  let cert := Classical.choose input.property
  have hcert := Classical.choose_spec input.property
  exact ⟨input.val.1.val, input.val.1.property.1, cert, hcert.1⟩

/-- A standard two-tape machine projects the exact chosen base-palette
labelled gadget code from the physically encoded input product. -/
noncomputable def labelledActualRightBinaryProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (LabelledActualRightBinaryInput palette)
      (LabelledCode (fun _ => Bool × ℕ))
      (labelledActualRightBinaryInputBitEncoding palette signatureEncoding)
      closedLabelledRawBackedBitEncoding :=
  (projectSecond
    (actualRightBinaryBoundaryBitEncoding palette signatureEncoding)
    closedLabelledRawBackedBitEncoding).restrictInput

/-- The right binary program returns the boundary of the input. -/
@[simp] theorem labelledActualRightBinaryProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : LabelledActualRightBinaryInput palette) :
    (labelledActualRightBinaryProgram palette signatureEncoding).run input =
      input.val.2 := by
  change (projectSecond
      (actualRightBinaryBoundaryBitEncoding palette signatureEncoding)
      closedLabelledRawBackedBitEncoding).run input.val = input.val.2
  exact projectSecond_run _ _ input.val

end SymPlGH.Bridge
