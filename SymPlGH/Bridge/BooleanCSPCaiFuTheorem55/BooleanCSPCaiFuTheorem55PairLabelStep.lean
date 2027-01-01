module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryPair
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary

/-!
# Costed labelled four-port pair step

The physical four-port contraction can be iterated on complete
shore/index palette-label words. The fixed second copy and equality
wires are literal program constants. This program carries the labels,
shape, and ordered external ports; it does not read coefficient tables
from its input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

abbrev BooleanCSPCaiFuTheorem55PairLabelStep.FourCode :=
  PaletteLabelledOpenBoundary palette (fun _ : Fin 4 => false)
open BooleanCSPCaiFuTheorem55PairLabelStep

abbrev fourBits : BitEncoding (FourCode (palette := palette)) :=
  paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 4 => false)

def BooleanCSPCaiFuTheorem55PairLabelStep.pairCode
    (second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (code : FourCode (palette := palette)) : FourCode (palette := palette) :=
  PaletteLabelledOpenBoundary.ofBoundary
    (caiFuLemma46QuaternaryPair code.boundary second wireA wireB)

theorem pairCode_raw_exact
    (second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (code : FourCode (palette := palette)) :
    (caiFuFourPairLabelStepRawProgram second wireA wireB).run code.val =
      paletteLabelRawWords (pairCode second wireA wireB code).val := by
  rw [← code.boundary_labelledCode]
  exact caiFuFourPairLabelStepRawProgram_exact
    code.boundary second wireA wireB

/-- One standard TM2 step on a certified physical four-port code.
The coefficient field is used only to justify the certificate; its
printed bytes are the public shape and chosen palette labels. -/
def caiFuFourPairLabelStepProgram
    (second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    Program (FourCode (palette := palette)) (FourCode (palette := palette))
      (fourBits (palette := palette)) (fourBits (palette := palette)) := by
  let f : FourCode (palette := palette) → FourCode (palette := palette) :=
    pairCode second wireA wireB
  let raw := caiFuFourPairLabelStepRawProgram second wireA wireB
  have hin (code : FourCode (palette := palette)) :
      closedLabelledRawBackedBitEncoding.encode code.val =
        (fourBits (palette := palette)).encode code := rfl
  have hout (code : FourCode (palette := palette)) :
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)).encode (raw.run code.val) =
        (fourBits (palette := palette)).encode (f code) := by
    rw [pairCode_raw_exact]
    exact paletteLabelRawWords_encode _
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val f hin hout raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val f hin hout raw.polytime }

/-- The code step is the exact ordered physical contraction, without
dependence on which erased certificate was selected for the input. -/
theorem caiFuFourPairLabelStepProgram_ofBoundary
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuFourPairLabelStepProgram second wireA wireB).run
        (PaletteLabelledOpenBoundary.ofBoundary first) =
      PaletteLabelledOpenBoundary.ofBoundary
        (caiFuLemma46QuaternaryPair first second wireA wireB) := by
  apply Subtype.ext
  apply closedLabelledRawBackedBitEncoding.encode_injective
  have output := pairCode_raw_exact second wireA wireB
    (PaletteLabelledOpenBoundary.ofBoundary first)
  have expected := caiFuFourPairLabelStepRawProgram_exact
    first second wireA wireB
  have hinput :
      (PaletteLabelledOpenBoundary.ofBoundary first).val =
        first.cert.labelledCode := rfl
  rw [hinput] at output
  have h := output.symm.trans expected
  have bytes := congrArg
    (prodBitEncoding RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).encode h
  rw [paletteLabelRawWords_encode, paletteLabelRawWords_encode] at bytes
  exact bytes

end

end SymPlGH.Bridge
