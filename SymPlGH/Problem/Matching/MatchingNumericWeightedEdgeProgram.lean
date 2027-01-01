module

public import SymPlGH.Problem.Matching.MatchingNumericSkewMatrixProgram
public import SymPlGH.Problem.Matching.MatchingGraphNumericPortLookup
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Numeric matching edge from a public row

The retained input contains the ordered left port table, a weight list,
and a Boolean flip list. One indexed right row supplies its two edge
labels. This module resolves both labels to left vertex indices and
prints the exact oriented field weight. Loop rows have zero weight,
matching the proof-side dummy-edge convention.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingNumericWeightedEdgeProgram := natBitEncoding
abbrev MatchingNumericWeightedEdgeProgram.NN := prodBitEncoding N_matchingNumericWeightedEdgeProgram N_matchingNumericWeightedEdgeProgram
open MatchingNumericWeightedEdgeProgram
abbrev MatchingNumericWeightedEdgeProgram.B := boolBitEncoding
abbrev numericRowEncoding := numericRowBitEncoding
abbrev MatchingNumericWeightedEdgeProgram.portRecordEncoding := prodBitEncoding N_matchingNumericWeightedEdgeProgram NN
abbrev MatchingNumericWeightedEdgeProgram.portTableEncoding :=
  listBitEncoding portRecordEncoding
noncomputable abbrev MatchingNumericWeightedEdgeProgram.weightsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev MatchingNumericWeightedEdgeProgram.togglesEncoding := listBitEncoding B
noncomputable abbrev MatchingNumericWeightedEdgeProgram.retainedEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding portTableEncoding
      (weightsEncoding P))
    togglesEncoding
noncomputable abbrev indexedInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (retainedEncoding P)
    (prodBitEncoding N_matchingNumericWeightedEdgeProgram numericRowEncoding)
noncomputable abbrev weightedEdgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding

/-- Total numeric edge extraction, including malformed right rows.
The orientation bit is represented by negating the weight, which has
the same skew adjacency contribution as reversing the edge. -/
def numericMatchingWeightedEdge
    {K : Type} [AddGroup K]
    (leftTable : List NumericPortRecord)
    (weights : List K)
    (toggles : List Bool)
    (indexed : ℕ × NumericRow) : NumericWeightedEdge K :=
  let sourceEdge := indexed.2.2[0]?.getD 0
  let targetEdge := indexed.2.2[1]?.getD 0
  let source := (numericPortLookup sourceEdge leftTable).2.1
  let target := (numericPortLookup targetEdge leftTable).2.1
  let weight := weights[indexed.2.1]?.getD 0
  let signed := if toggles[indexed.1]?.getD false
    then -weight else weight
  ((source, target), if source = target then 0 else signed)

/-- Standard TM2 extraction of one indexed weighted graph edge. -/
noncomputable def numericMatchingWeightedEdgeProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (((List NumericPortRecord × List P.K) × List Bool) ×
        (ℕ × NumericRow))
      (NumericWeightedEdge P.K)
      (indexedInputEncoding P)
      (weightedEdgeEncoding P) := by
  let context : Program _ _ (indexedInputEncoding P)
      (retainedEncoding P) :=
    projectFirst (retainedEncoding P)
      (prodBitEncoding N_matchingNumericWeightedEdgeProgram numericRowEncoding)
  let data : Program _ _ (indexedInputEncoding P)
      (prodBitEncoding portTableEncoding
        (weightsEncoding P)) :=
    (projectFirst
      (prodBitEncoding portTableEncoding (weightsEncoding P))
      togglesEncoding).comp context
  let leftTable : Program _ _ (indexedInputEncoding P)
      portTableEncoding :=
    (projectFirst portTableEncoding
      (weightsEncoding P)).comp data
  let weights : Program _ _ (indexedInputEncoding P)
      (weightsEncoding P) :=
    (projectSecond portTableEncoding
      (weightsEncoding P)).comp data
  let toggles : Program _ _ (indexedInputEncoding P)
      togglesEncoding :=
    (projectSecond
      (prodBitEncoding portTableEncoding (weightsEncoding P))
      togglesEncoding).comp context
  let indexed : Program _ _ (indexedInputEncoding P)
      (prodBitEncoding N_matchingNumericWeightedEdgeProgram numericRowEncoding) :=
    projectSecond (retainedEncoding P)
      (prodBitEncoding N_matchingNumericWeightedEdgeProgram numericRowEncoding)
  let rowIndex : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    (projectFirst N_matchingNumericWeightedEdgeProgram numericRowEncoding).comp indexed
  let rightRow : Program _ _ (indexedInputEncoding P)
      numericRowEncoding :=
    (projectSecond N_matchingNumericWeightedEdgeProgram numericRowEncoding).comp indexed
  let label : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    (projectFirst N_matchingNumericWeightedEdgeProgram (listBitEncoding N_matchingNumericWeightedEdgeProgram)).comp rightRow
  let ports : Program _ _ (indexedInputEncoding P)
      (listBitEncoding N_matchingNumericWeightedEdgeProgram) :=
    (projectSecond N_matchingNumericWeightedEdgeProgram (listBitEncoding N_matchingNumericWeightedEdgeProgram)).comp rightRow
  let sourceIndex : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    constant (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram 0
  let targetIndex : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    constant (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram 1
  let sourceEdge : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    (selectFramedListGetD N_matchingNumericWeightedEdgeProgram 0).comp
      (sourceIndex.fanout ports)
  let targetEdge : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    (selectFramedListGetD N_matchingNumericWeightedEdgeProgram 0).comp
      (targetIndex.fanout ports)
  let sourcePosition : Program _ _ (indexedInputEncoding P)
      portRecordEncoding :=
    numericPortLookupProgram.comp
      (sourceEdge.fanout leftTable)
  let targetPosition : Program _ _ (indexedInputEncoding P)
      portRecordEncoding :=
    numericPortLookupProgram.comp
      (targetEdge.fanout leftTable)
  let source : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    ((projectFirst N_matchingNumericWeightedEdgeProgram N_matchingNumericWeightedEdgeProgram).comp
      (projectSecond N_matchingNumericWeightedEdgeProgram NN)).comp sourcePosition
  let target : Program _ _ (indexedInputEncoding P) N_matchingNumericWeightedEdgeProgram :=
    ((projectFirst N_matchingNumericWeightedEdgeProgram N_matchingNumericWeightedEdgeProgram).comp
      (projectSecond N_matchingNumericWeightedEdgeProgram NN)).comp targetPosition
  let rawWeight : Program _ _ (indexedInputEncoding P)
      P.bitEncoding :=
    (selectFramedListGetD P.bitEncoding 0).comp
      (label.fanout weights)
  let flip : Program _ _ (indexedInputEncoding P) B :=
    (selectFramedListGetD B false).comp
      (rowIndex.fanout toggles)
  let negative : Program _ _ (indexedInputEncoding P)
      P.bitEncoding :=
    P.negationProgram.comp rawWeight
  let signed : Program _ _ (indexedInputEncoding P)
      P.bitEncoding :=
    (selectByBool P.bitEncoding).comp
      (flip.fanout (negative.fanout rawWeight))
  let loop : Program _ _ (indexedInputEncoding P) B :=
    equal.comp (source.fanout target)
  let zero : Program _ _ (indexedInputEncoding P)
      P.bitEncoding :=
    constant (indexedInputEncoding P) P.bitEncoding 0
  let weight : Program _ _ (indexedInputEncoding P)
      P.bitEncoding :=
    (selectByBool P.bitEncoding).comp
      (loop.fanout (zero.fanout signed))
  exact ((source.fanout target).fanout weight).transport
    (fun input =>
      numericMatchingWeightedEdge input.1.1.1
        input.1.1.2 input.1.2 input.2)
    (by
      intro input
      rcases input with ⟨⟨⟨leftTableValue,
        weightsValue⟩, togglesValue⟩,
        ⟨rowNumber, rightRowValue⟩⟩
      simp [context, data, leftTable, weights,
        toggles, indexed, rowIndex, rightRow,
        label, ports, sourceIndex, targetIndex,
        sourceEdge, targetEdge, sourcePosition,
        targetPosition, source, target,
        rawWeight, flip, negative, signed,
        loop, zero, weight,
        numericMatchingWeightedEdge])

/-- Running `numericMatchingWeightedEdgeProgram` on `(((leftTable, weights), toggles), indexed)`
    returns `numericMatchingWeightedEdge leftTable weights toggles indexed`. -/
@[simp] theorem numericMatchingWeightedEdgeProgram_run
    {d : ℕ} (P : Presentation d)
    (leftTable : List NumericPortRecord)
    (weights : List P.K)
    (toggles : List Bool)
    (indexed : ℕ × NumericRow) :
    (numericMatchingWeightedEdgeProgram P).run
      (((leftTable, weights), toggles), indexed) =
    numericMatchingWeightedEdge
      leftTable weights toggles indexed :=
  rfl

end SymPlGH.Problem.Matching
