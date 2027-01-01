module

public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryPairAction
public import SymPlGH.Bridge.PaletteActual.PaletteActualExtensionLift

/-!
# Physical labelled words for actual open boundaries

The code is the serialized half-edge shape and literal palette labels.
The erased certificate connects that code to an ordered planar boundary.
The pair action uses the raw numeric closure machine on those words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] {d : ℕ} {palette : Palette K d} {n : ℕ}

/-- The physical labelled code of an actual planar boundary. -/
abbrev PaletteLabelledOpenBoundary (palette : Palette K d) (word : Fin n → Bool) :=
  { code : LabelledCode (fun _ => Bool × ℕ) //
    ∃ diagram : PaletteFormalBoundary palette word, diagram.cert.labelledCode = code }

/-- The bit encoding of `PaletteLabelledOpenBoundary palette word`. -/
def paletteLabelledOpenBoundaryEncoding (palette : Palette K d) (word : Fin n → Bool) :
    BitEncoding (PaletteLabelledOpenBoundary palette word) :=
  BitEncoding.restrict closedLabelledRawBackedBitEncoding _

/-- Appending labels preserves the literal geometry, old label
indices, and ordered value of an actual open boundary. -/
def PaletteFormalBoundary.extend {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (left right : List (Statement.Signature K d)) :
    PaletteFormalBoundary (palette.extend left right) word where
  gadget := diagram.gadget
  planar := diagram.planar
  cert := diagram.cert.extend palette left right
  word := diagram.word

/-- Extending the palette does not change the value of a diagram. -/
@[simp] theorem PaletteFormalBoundary.extend_sourceValue {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (left right : List (Statement.Signature K d)) :
    (diagram.extend left right).sourceValue = diagram.sourceValue := rfl

namespace PaletteLabelledOpenBoundary

variable {word : Fin n → Bool}

/-- The labelled code of a formal boundary. -/
def ofBoundary (diagram : PaletteFormalBoundary palette word) :
    PaletteLabelledOpenBoundary palette word :=
  ⟨diagram.cert.labelledCode, ⟨diagram, rfl⟩⟩

/-- A chosen formal boundary with a given labelled code. -/
def boundary (code : PaletteLabelledOpenBoundary palette word) :
    PaletteFormalBoundary palette word :=
  Classical.choose code.property

/-- The labelled code of the boundary of a labelled open boundary is its underlying code. -/
@[simp] theorem boundary_labelledCode (code : PaletteLabelledOpenBoundary palette word) :
    code.boundary.cert.labelledCode = code.val :=
  Classical.choose_spec code.property

/-- Reuse the complete labelled boundary word under an appended
palette. The stronger certificate uses only the existing diagram. -/
def extend (code : PaletteLabelledOpenBoundary palette word)
    (left right : List (Statement.Signature K d)) :
    PaletteLabelledOpenBoundary (palette.extend left right) word := by
  refine ⟨code.val, ?_⟩
  obtain ⟨diagram, literal⟩ := code.property
  exact ⟨diagram.extend left right, literal⟩

/-- Palette append is byte-identical on an actual open boundary. -/
def extendProgram (palette : Palette K d) (word : Fin n → Bool)
    (left right : List (Statement.Signature K d)) :
    Program (PaletteLabelledOpenBoundary palette word)
      (PaletteLabelledOpenBoundary (palette.extend left right) word)
      (paletteLabelledOpenBoundaryEncoding palette word)
      (paletteLabelledOpenBoundaryEncoding (palette.extend left right) word) := by
  let f (code : PaletteLabelledOpenBoundary palette word) :
      PaletteLabelledOpenBoundary (palette.extend left right) word := extend code left right
  let raw := Program.identity closedLabelledRawBackedBitEncoding
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding Subtype.val f
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding Subtype.val f
      (fun _ => rfl) (fun _ => rfl) raw.polytime }

/-- The extension program sends the labelled word of a diagram to that of its extension. -/
@[simp] theorem extendProgram_ofBoundary (diagram : PaletteFormalBoundary palette word)
    (left right : List (Statement.Signature K d)) :
    (extendProgram palette word left right).run (ofBoundary diagram) =
      ofBoundary (diagram.extend left right) := Subtype.ext rfl

variable {inputShore outputShore : Bool}

def applyLastPair
    (source : PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => inputShore))
    (block : PaletteLabelledOpenBoundary palette ![outputShore, outputShore, !inputShore, !inputShore]) :
    PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => outputShore) :=
  ofBoundary (block.boundary.applyLastPair source.boundary)

private theorem rawApplyLastPair_exact
    (source : PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => inputShore))
    (block : PaletteLabelledOpenBoundary palette ![outputShore, outputShore, !inputShore, !inputShore]) :
    PaletteFormalBoundary.rawApplyLastPairProgram.run (source.val, block.val) =
      paletteLabelRawWords (applyLastPair source block).val := by
  have exactCode := PaletteFormalBoundary.rawApplyLastPairProgram_exact block.boundary source.boundary
  rw [boundary_labelledCode, boundary_labelledCode] at exactCode
  exact exactCode

theorem rawApplyLastPair_outputEncoding
    (pair : PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => inputShore) ×
      PaletteLabelledOpenBoundary palette ![outputShore, outputShore, !inputShore, !inputShore]) :
    (prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)).encode
      (PaletteFormalBoundary.rawApplyLastPairProgram.run (pair.1.val, pair.2.val)) =
      (paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => outputShore)).encode
        (applyLastPair pair.1 pair.2) := by
  rw [rawApplyLastPair_exact]
  exact paletteLabelRawWords_encode (applyLastPair pair.1 pair.2).val

/-- A standard-TM2 action on two supplied actual labelled code words. -/
def applyLastPairProgram (palette : Palette K d) (inputShore outputShore : Bool) :
    Program (PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => inputShore) ×
        PaletteLabelledOpenBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
      (PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => outputShore))
      (prodBitEncoding (paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => inputShore))
        (paletteLabelledOpenBoundaryEncoding palette ![outputShore, outputShore, !inputShore, !inputShore]))
      (paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => outputShore)) := by
  let sourceWord : Fin 2 → Bool := fun _ => inputShore
  let blockWord : Fin 4 → Bool := ![outputShore, outputShore, !inputShore, !inputShore]
  let targetWord : Fin 2 → Bool := fun _ => outputShore
  let Source := PaletteLabelledOpenBoundary palette sourceWord × PaletteLabelledOpenBoundary palette blockWord
  let Target := PaletteLabelledOpenBoundary palette targetWord
  let f : Source → Target := fun pair => applyLastPair pair.1 pair.2
  let raw := PaletteFormalBoundary.rawApplyLastPairProgram
  let unpack (pair : Source) := (pair.1.val, pair.2.val)
  have hin (pair : Source) :
      (prodBitEncoding closedLabelledRawBackedBitEncoding closedLabelledRawBackedBitEncoding).encode (unpack pair) =
        (prodBitEncoding (paletteLabelledOpenBoundaryEncoding palette sourceWord)
          (paletteLabelledOpenBoundaryEncoding palette blockWord)).encode pair := rfl
  have hout (pair : Source) :
      (prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)).encode
        (raw.run (unpack pair)) = (paletteLabelledOpenBoundaryEncoding palette targetWord).encode (f pair) :=
    rawApplyLastPair_outputEncoding pair
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding unpack f hin hout raw.outputSize
    polytime := PolytimeComputable.transport_encoding unpack f hin hout raw.polytime }


/-- The machine returns the code of the actual geometric pair action,
with no dependence on a choice of proof-erased realization. -/
theorem applyLastPairProgram_ofBoundary
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore]) :
    (applyLastPairProgram palette inputShore outputShore).run (ofBoundary source, ofBoundary block) =
      ofBoundary (block.applyLastPair source) := by
  apply Subtype.ext
  change (applyLastPair (ofBoundary source) (ofBoundary block)).val = (ofBoundary (block.applyLastPair source)).val
  apply closedLabelledRawBackedBitEncoding.encode_injective
  have actual := PaletteFormalBoundary.rawApplyLastPairProgram_exact block source
  have computed := rawApplyLastPair_exact (ofBoundary source) (ofBoundary block)
  have result := congrArg
    (fun words => (prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)).encode words)
    (computed.symm.trans actual)
  rw [paletteLabelRawWords_encode, paletteLabelRawWords_encode] at result
  exact result

end PaletteLabelledOpenBoundary

end

end SymPlGH.Bridge
