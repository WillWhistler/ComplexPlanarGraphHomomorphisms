module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedWordLabelProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter

/-!
# The finite decoder labels of the original root rows

The original mark words are read in their written shore order.
The fixed framed product folds give a decoder label at each root
with the same coefficient and the actual residue of that vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)

abbrev ProblemFramedInitialDecoderLabels.Q := D.presentation
open ProblemFramedInitialDecoderLabels
abbrev ProblemFramedInitialDecoderLabels.Local := D.residuePalette
abbrev Input_framedInitialDecoderLabels := FieldedNonzeroConnectedInput (Local D)
abbrev I_framedInitialDecoderLabels := fieldedNonzeroConnectedInputBits (Local D)
private abbrev old (x : Input_framedInitialDecoderLabels D) := x.val.val.val.val

/-- The initial decoder labels: left and right field indices. -/
abbrev FramedInitialDecoderLabels :=
  List (Fin (Q D).leftFields.length) × List (Fin (Q D).rightFields.length)

/-- The bit encoding of `FramedInitialDecoderLabels D`. -/
abbrev framedInitialDecoderLabelsBits : BitEncoding (FramedInitialDecoderLabels D) :=
  prodBitEncoding (listBitEncoding (finBitEncoding (Q D).leftFields.length))
    (listBitEncoding (finBitEncoding (Q D).rightFields.length))

def originalInput : Program (Input_framedInitialDecoderLabels D) (FieldedInput (Q D)) (I_framedInitialDecoderLabels D) (fieldedInputBits (Q D)) :=
  let word := (Program.identity (fieldedInputBits (Q D))).restrictInput (predicate := FieldedEvenLaw (Local D))
  let edgeful := word.restrictInput (predicate := fun x => 0 < x.val.graph.val.edges.length)
  (edgeful.restrictInput (predicate := FieldedEvenConnectedLaw (Local D))).restrictInput

/-- Run the two fixed finite product tables on the actual original
mark words, with one output for each original root. -/
def framedInitialDecoderLabelsProgram :
    Program (Input_framedInitialDecoderLabels D) (FramedInitialDecoderLabels D) (I_framedInitialDecoderLabels D) (framedInitialDecoderLabelsBits D) := by
  let rows := typedWordRecordProgram (Q D)
  let graphBits := bitizedEncoding encodePlaneInput encodePlaneInput_injective
  let markBits (n : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding n))
  let words := projectSecond graphBits (prodBitEncoding (markBits (Q D).leftFields.length)
    (markBits (Q D).rightFields.length))
  let fold := (mapFramedList D.leftFramedWordLabelProgram).parallel (mapFramedList D.rightFramedWordLabelProgram)
  exact fold.comp (words.comp (rows.comp (originalInput D)))

end SymPlGH.Record
