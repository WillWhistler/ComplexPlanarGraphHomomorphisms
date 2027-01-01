module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthVerticalMachine
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Reading the boundary width from a complete gadget word

The raw shape contains one boundary-flag entry per external port. A
standard machine reads that physical row and replaces each entry with a
unit marker, obtaining the unary width required by width-paid gadgets.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Copy the physical boundary-row length to a unary natural word. -/
noncomputable def rawBoundaryWidthProgram :
    Program RawShapeCode ℕ
      RawShapeCode.bitEncoding unaryNatBitEncoding := by
  let row := RawShapeCode.fixedNaturalRowProgram 7
  let markers := mapFramedList
    (constant natBitEncoding unitBitEncoding ())
  let raw := markers.comp row
  have hrun (code : RawShapeCode) :
      raw.run code = code.boundaryFlag.map (fun _ => ()) := by
    have hconstant :
        (constant natBitEncoding unitBitEncoding ()).run =
          (fun _ : ℕ => ()) := by
      funext _
      rfl
    simp [raw, row, markers, RawShapeCode.serialise,
      hconstant]
  exact {
    run := fun code => code.boundaryFlag.length
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := fun code : RawShapeCode =>
          code.boundaryFlag.length)
        (raw := raw.outputSize)
      · intro _; rfl
      · intro code
        rw [hrun]
        simp [unaryNatBitEncoding]
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := fun code : RawShapeCode =>
          code.boundaryFlag.length)
        (raw := raw.polytime)
      · intro _; rfl
      · intro code
        rw [hrun]
        simp [unaryNatBitEncoding] }

/-- The boundary width program returns the number of boundary flags. -/
@[simp] theorem rawBoundaryWidthProgram_run
    (code : RawShapeCode) :
    rawBoundaryWidthProgram.run code =
      code.boundaryFlag.length := rfl

/-- Extract the width already present in any complete gadget encoding,
without adding a separate width field to its input word. -/
noncomputable def anyWidthGadgetWidthProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d) ℕ
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding := by
  let rawWords := anyWidthGadgetRawWordsProgram
    signatureEncoding
  let code := (projectFirst RawShapeCode.bitEncoding
    (listBitEncoding bitstringEncoding)).comp rawWords
  let raw := rawBoundaryWidthProgram.comp code
  exact raw.transport Sigma.fst (by
    intro gadget
    change (RawShapeCode.ofShapeCode
      gadget.2.shape).boundaryFlag.length = gadget.1
    rw [RawShapeCode.ofShapeCode_boundaryFlag_length,
      gadget.2.boundaryCount_eq])

/-- The width program reads the boundary width of a gadget. -/
@[simp] theorem anyWidthGadgetWidthProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) :
    (anyWidthGadgetWidthProgram signatureEncoding).run gadget =
      gadget.1 := rfl

end SymPlGH.Diagram.OrderedGadget
