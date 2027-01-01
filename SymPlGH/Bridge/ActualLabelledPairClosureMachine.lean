module

public import SymPlGH.Bridge.Challenge.ChallengePalettePairGlue
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine
public import SymPlGH.Bridge.Palette.PaletteClosedFrameSemantics

/-!
# Source-paid physical metadata through one boundary closure

The input carries its actual palette label word, including every shore
tag and fixed signature index. A raw pair-closure machine changes the
shape and carries those encoded labels unchanged. This is the metadata
half of one physical closure step; it never searches a signature table
to recover a label and never treats a proof-side label as free input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Raw numeric shape plus the publicly supplied encoded shore/index
word at every vertex. Its bytes equal the closed labelled-code raw-backed
encoding; no signature-valued gadget code is consulted. -/
def paletteLabelRawWords
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    RawShapeCode × List (List Bool) :=
  (RawShapeCode.ofShapeCode code.shape,
    LabelledCode.encodedWords closedVertexLabelEncoding code)

/-- The encoding of the raw palette label words of a labelled code is its closed label encoding. -/
@[simp] theorem paletteLabelRawWords_encode
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (prodBitEncoding RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).encode
        (paletteLabelRawWords code) =
      closedLabelledRawBackedBitEncoding.encode code := rfl

/-- One source-paid standard-TM2 metadata step. The two natural port
indices are explicit public bytes, and the vertex label words are
opaque payloads carried by the machine. -/
noncomputable def paletteLabelPairClosureProgram :
    Program
      ((RawShapeCode × List (List Bool)) × (ℕ × ℕ))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))
        (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) :=
  rawWordPairClosureProgram

/-- The machine prints the exact labelled code after gluing two
distinct boundary flags of a well-formed palette code. The vertex
labels and their order survive unchanged. -/
theorem paletteLabelPairClosureProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second) :
    paletteLabelPairClosureProgram.run
      (paletteLabelRawWords code, (first.val, second.val)) =
    paletteLabelRawWords
      (gluePairPalette code hwell first second hdistinct) := by
  change ((RawShapeCode.ofShapeCode code.shape).gluePair
      first.val second.val,
    LabelledCode.encodedWords closedVertexLabelEncoding code) = _
  apply Prod.ext
  · change (RawShapeCode.ofShapeCode code.shape).gluePair
      first.val second.val =
        RawShapeCode.ofShapeCode
          (code.shape.gluePair hwell first second hdistinct)
    exact (RawShapeCode.ofShapeCode_gluePair
      code.shape hwell first second hdistinct).symm
  · rfl

/-- The pair operation on an actual fixed-palette certificate has exactly
the numeric shape and the physically carried labels used above. The
opposite-colour resource is necessary for the output certificate. -/
theorem PaletteFlagGadget.closePair_labelledCode
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hopposite : cert.boundaryColour (gadget.codePort first) ≠
      cert.boundaryColour (gadget.codePort second)) :
    (cert.closePair first second hdistinct hopposite).labelledCode =
      gluePairPalette cert.labelledCode gadget.wellFormed
        (gadget.codePort first) (gadget.codePort second)
        (gadget.codePort_ne hdistinct) := rfl

end SymPlGH.Bridge
