module

public import SymPlGH.Problem.Matching.MatchingNumericWeightedEdgeProgram
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Numeric matching edge table and vertex range

The numeric RawCode exposes a physically framed left row list and right
row list. Standard framed-list machines enumerate the vertices and map
the indexed right rows through the certified weighted-edge client.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingNumericWeightedEdgesProgram := natBitEncoding
abbrev MatchingNumericWeightedEdgesProgram.NN := prodBitEncoding N_matchingNumericWeightedEdgesProgram N_matchingNumericWeightedEdgesProgram
open MatchingNumericWeightedEdgesProgram
abbrev MatchingNumericWeightedEdgesProgram.B := boolBitEncoding
abbrev MatchingNumericWeightedEdgesProgram.numericRowsEncoding :=
  listBitEncoding numericRowBitEncoding
abbrev MatchingNumericWeightedEdgesProgram.portRecordEncoding :=
  prodBitEncoding N_matchingNumericWeightedEdgesProgram NN
abbrev MatchingNumericWeightedEdgesProgram.portTableEncoding :=
  listBitEncoding portRecordEncoding
noncomputable abbrev MatchingNumericWeightedEdgesProgram.weightsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev MatchingNumericWeightedEdgesProgram.togglesEncoding := listBitEncoding B
noncomputable abbrev codeInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding numericCodeBitEncoding
    (prodBitEncoding (weightsEncoding P)
      togglesEncoding)
noncomputable abbrev MatchingNumericWeightedEdgesProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding

/-- The weighted oriented edges of a numeric matching code. -/
def numericMatchingWeightedEdges
    {K : Type} [AddGroup K]
    (code : NumericCode)
    (weights : List K)
    (toggles : List Bool) :
    List (NumericWeightedEdge K) :=
  ((code.2.2).mapIdx fun index row => (index, row)).map
    (numericMatchingWeightedEdge
      (numericPortTable code.2.1)
      weights toggles)

/-- The number of physical left rows, enumerated as binary naturals. -/
noncomputable def numericMatchingVertexRangeProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding (listBitEncoding N_matchingNumericWeightedEdgesProgram) :=
  ((mapFramedList
      (projectFirst N_matchingNumericWeightedEdgesProgram numericRowBitEncoding)).comp
    (enumerateFramedList numericRowBitEncoding)).comp
      (numericSideProgram false)

/-- Running `numericMatchingVertexRangeProgram` on `code` returns `List.range code.2.1.length`. -/
@[simp] theorem numericMatchingVertexRangeProgram_run
    (code : NumericCode) :
    numericMatchingVertexRangeProgram.run code =
      List.range code.2.1.length := by
  simp [numericMatchingVertexRangeProgram,
    numericSideProgram, projectFirst,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  change (List.finRange code.2.1.length).map
    (fun index => index.val) = List.range code.2.1.length
  exact List.map_coe_finRange_eq_range

/-- One standard TM2 maps all right rows to oriented, weighted,
possibly zeroed numeric graph edge records. -/
noncomputable def numericMatchingWeightedEdgesProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (NumericCode × (List P.K × List Bool))
      (List (NumericWeightedEdge P.K))
      (codeInputEncoding P)
      (listBitEncoding (edgeEncoding P)) := by
  let code : Program _ _ (codeInputEncoding P)
      numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding
      (prodBitEncoding (weightsEncoding P)
        togglesEncoding)
  let data : Program _ _ (codeInputEncoding P)
      (prodBitEncoding (weightsEncoding P)
        togglesEncoding) :=
    projectSecond numericCodeBitEncoding
      (prodBitEncoding (weightsEncoding P)
        togglesEncoding)
  let weights : Program _ _ (codeInputEncoding P)
      (weightsEncoding P) :=
    (projectFirst (weightsEncoding P)
      togglesEncoding).comp data
  let toggles : Program _ _ (codeInputEncoding P)
      togglesEncoding :=
    (projectSecond (weightsEncoding P)
      togglesEncoding).comp data
  let left : Program _ _ (codeInputEncoding P)
      numericRowsEncoding :=
    (numericSideProgram false).comp code
  let right : Program _ _ (codeInputEncoding P)
      numericRowsEncoding :=
    (numericSideProgram true).comp code
  let leftTable : Program _ _ (codeInputEncoding P)
      portTableEncoding :=
    numericPortTableProgram.comp left
  let context : Program _ _ (codeInputEncoding P)
      (prodBitEncoding
        (prodBitEncoding portTableEncoding
          (weightsEncoding P)) togglesEncoding) :=
    (leftTable.fanout weights).fanout toggles
  let indexedRight : Program _ _ (codeInputEncoding P)
      (listBitEncoding
        (prodBitEncoding N_matchingNumericWeightedEdgesProgram numericRowBitEncoding)) :=
    (enumerateFramedList numericRowBitEncoding).comp right
  exact (retainedWordRow
    (numericMatchingWeightedEdgeProgram P)).comp
      (context.fanout indexedRight)

/-- Running `numericMatchingWeightedEdgesProgram` on `(code, (weights, toggles))` returns
    `numericMatchingWeightedEdges code weights toggles`. -/
@[simp] theorem numericMatchingWeightedEdgesProgram_run
    {d : ℕ} (P : Presentation d)
    (code : NumericCode)
    (weights : List P.K)
    (toggles : List Bool) :
    (numericMatchingWeightedEdgesProgram P).run
        (code, (weights, toggles)) =
      numericMatchingWeightedEdges
        code weights toggles := by
  simp [numericMatchingWeightedEdgesProgram,
    numericSideProgram,
    numericMatchingWeightedEdges,
    numericPortTableProgram_run]

end SymPlGH.Problem.Matching
