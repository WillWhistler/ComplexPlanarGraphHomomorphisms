module

public import SymPlGH.Complexity.Structured.RationalNetworkBLPSourceProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid BLP row annotations from compact finite tables

The input has an occurrence marker list, one occurrence index per
allowed tuple, a label marker list, and one record per wire. Each wire
record carries its two endpoint indices and one pair of labels per
allowed tuple. The program expands this table into occurrence rows
and wire/label rows in the order read by the BLP source printer.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPRowAnnotationsProgram.N := natBitEncoding
open RationalNetworkBLPRowAnnotationsProgram
abbrev RationalNetworkBLPRowAnnotationsProgram.NL := listBitEncoding N
abbrev RationalNetworkBLPRowAnnotationsProgram.U := unitBitEncoding
abbrev RationalNetworkBLPRowAnnotationsProgram.UL := listBitEncoding U
abbrev RationalNetworkBLPRowAnnotationsProgram.EndPair := prodBitEncoding N N
abbrev RationalNetworkBLPRowAnnotationsProgram.TripleEncoding := prodBitEncoding EndPair N
abbrev RationalNetworkBLPRowAnnotationsProgram.Triples := listBitEncoding TripleEncoding
abbrev RationalNetworkBLPRowAnnotationsProgram.WireEncoding := prodBitEncoding EndPair Triples
abbrev RationalNetworkBLPRowAnnotationsProgram.Wires := listBitEncoding WireEncoding
abbrev RationalNetworkBLPRowAnnotationsProgram.OccurrencePart := prodBitEncoding UL NL
abbrev RationalNetworkBLPRowAnnotationsProgram.MarginalPart := prodBitEncoding UL Wires
abbrev RationalNetworkBLPRowAnnotationsProgram.Input := prodBitEncoding OccurrencePart MarginalPart
abbrev OccurrenceRow := prodBitEncoding N NL
abbrev MarginalRow := prodBitEncoding TripleEncoding Triples
abbrev RationalNetworkBLPRowAnnotationsProgram.Output := prodBitEncoding
  (listBitEncoding OccurrenceRow) (listBitEncoding MarginalRow)

/-- Expand compact occurrence, wire and label tables into the
row-by-row annotations of the pooled BLP source printer. -/
noncomputable def rationalNetworkBLPRowAnnotationsProgram :
    Program
      ((List Unit × List ℕ) ×
        (List Unit ×
          List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))))
      (List (ℕ × List ℕ) ×
        List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)))
      Input Output := by
  let occurrencePart := projectFirst OccurrencePart MarginalPart
  let marginalPart := projectSecond OccurrencePart MarginalPart
  let occurrenceMarkers := (projectFirst UL NL).comp occurrencePart
  let tupleOccurrences := (projectSecond UL NL).comp occurrencePart
  let labelMarkers := (projectFirst UL Wires).comp marginalPart
  let wires := (projectSecond UL Wires).comp marginalPart
  let occurrenceIndices :=
    ((mapFramedList (projectFirst N U)).comp
      (enumerateFramedList U)).comp occurrenceMarkers
  let occurrenceRows :=
    (retainedWordRow (swapProduct NL N)).comp
      (tupleOccurrences.fanout occurrenceIndices)
  let labelIndices :=
    ((mapFramedList (projectFirst N U)).comp
      (enumerateFramedList U)).comp labelMarkers
  let wireLabelPairs :=
    (cartesianFramedList WireEncoding N).comp
      (wires.fanout labelIndices)
  let wire := projectFirst WireEncoding N
  let label := projectSecond WireEncoding N
  let ends := (projectFirst EndPair Triples).comp wire
  let tuples := (projectSecond EndPair Triples).comp wire
  let marginalAnnotation := (ends.fanout label).fanout tuples
  let marginalRows :=
    (mapFramedList marginalAnnotation).comp wireLabelPairs
  exact occurrenceRows.fanout marginalRows

/-- The program prints one annotation per occurrence and one per wire and label. -/
@[simp] theorem rationalNetworkBLPRowAnnotationsProgram_run
    (occurrenceMarkers : List Unit)
    (tupleOccurrences : List ℕ)
    (labelMarkers : List Unit)
    (wires : List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))) :
    rationalNetworkBLPRowAnnotationsProgram.run
      ((occurrenceMarkers, tupleOccurrences),
        (labelMarkers, wires)) =
      ((List.range occurrenceMarkers.length).map fun vertex =>
        (vertex, tupleOccurrences),
        wires.flatMap fun wire =>
          (List.range labelMarkers.length).map fun label =>
            ((wire.1, label), wire.2)) := by
  simp [rationalNetworkBLPRowAnnotationsProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.map_flatMap, List.map_map, Function.comp_def]

end SymPlGH.Complexity.Structured
