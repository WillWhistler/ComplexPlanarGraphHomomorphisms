module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid checked hub-query writer

The raw program reads each source edge occurrence, prints `k` lifted
copies and `t` spokes from each endpoint to hub zero, then increases
the unary declared vertex count by one. The copy counts are physically
unary input fields.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixPositiveTwoStateHubQueryProgram := natBitEncoding
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.U := unaryNatBitEncoding
open GraphMatrixPositiveTwoStateHubQueryProgram
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.Pair := prodBitEncoding N_graphMatrixPositiveTwoStateHubQueryProgram N_graphMatrixPositiveTwoStateHubQueryProgram
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.PairList := listBitEncoding Pair
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.Meta := prodBitEncoding U U
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.EdgeInput := prodBitEncoding Meta Pair
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.Fields := prodBitEncoding U CList
abbrev GraphMatrixPositiveTwoStateHubQueryProgram.RawInput := prodBitEncoding RawInstance.complexityBitEncoding Meta

/-- One total raw edge block, also defined on malformed endpoint words. -/
def rawTwoStateHubEdgeBlock (widths : ℕ × ℕ)
    (edge : ℕ × ℕ) : List (ℕ × ℕ) :=
  List.replicate widths.1 (edge.1 + 1, edge.2 + 1) ++
    List.replicate widths.2 (0, edge.1 + 1) ++
    List.replicate widths.2 (0, edge.2 + 1)

/-- Print one original edge and the two incident hub spokes as
numeric endpoint pairs, with each repetition paid by unary input. -/
noncomputable def rawTwoStateHubEdgeBlockProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) (List (ℕ × ℕ))
      EdgeInput PairList := by
  let widths := projectFirst Meta Pair
  let edge := projectSecond Meta Pair
  let copyCount := (projectFirst U U).comp widths
  let spokeCount := (projectSecond U U).comp widths
  let first := (projectFirst N_graphMatrixPositiveTwoStateHubQueryProgram N_graphMatrixPositiveTwoStateHubQueryProgram).comp edge
  let second := (projectSecond N_graphMatrixPositiveTwoStateHubQueryProgram N_graphMatrixPositiveTwoStateHubQueryProgram).comp edge
  let one := constant EdgeInput N_graphMatrixPositiveTwoStateHubQueryProgram 1
  let liftedFirst := add.comp (first.fanout one)
  let liftedSecond := add.comp (second.fanout one)
  let old := liftedFirst.fanout liftedSecond
  let left := (constant EdgeInput N_graphMatrixPositiveTwoStateHubQueryProgram 0).fanout liftedFirst
  let right := (constant EdgeInput N_graphMatrixPositiveTwoStateHubQueryProgram 0).fanout liftedSecond
  let oldCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp old).fanout copyCount)
  let leftCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp left).fanout spokeCount)
  let rightCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp right).fanout spokeCount)
  let firstBlock := (appendFramedList Pair).comp
    (oldCopies.fanout leftCopies)
  exact ((appendFramedList Pair).comp
    (firstBlock.fanout rightCopies)).transport
      (fun input => rawTwoStateHubEdgeBlock input.1 input.2)
      (by
        rintro ⟨⟨k, t⟩, ⟨u, v⟩⟩
        simp [rawTwoStateHubEdgeBlock, oldCopies,
          leftCopies, rightCopies, firstBlock, old,
          left, right, liftedFirst, liftedSecond, one,
          first, second, copyCount, spokeCount,
          edge, widths])

/-- `rawTwoStateHubEdgeBlockProgram` computes `rawTwoStateHubEdgeBlock`. -/
@[simp] theorem rawTwoStateHubEdgeBlockProgram_run
    (widths edge : ℕ × ℕ) :
    rawTwoStateHubEdgeBlockProgram.run (widths, edge) =
      rawTwoStateHubEdgeBlock widths edge := rfl

/-- Total parser for one raw source edge's two numeric endpoints. -/
def rawTwoStateHubSourcePair (edge : RawConstraint) : ℕ × ℕ :=
  (edge.scope[0]?.getD 0, edge.scope[1]?.getD 0)

/-- The polynomial-time program sending `edge` to `rawTwoStateHubSourcePair edge`. -/
noncomputable def rawTwoStateHubSourcePairProgram :
    Program RawConstraint (ℕ × ℕ) C Pair :=
  (rawEndpointProgram 0).fanout (rawEndpointProgram 1)

/-- `rawTwoStateHubSourcePairProgram` computes `rawTwoStateHubSourcePair`. -/
@[simp] theorem rawTwoStateHubSourcePairProgram_run
    (edge : RawConstraint) :
    rawTwoStateHubSourcePairProgram.run edge =
      rawTwoStateHubSourcePair edge := rfl

/-- Print the source edge endpoint list, retaining occurrence order. -/
noncomputable def rawTwoStateHubSourcePairsProgram :
    Program RawInstance (List (ℕ × ℕ))
      RawInstance.complexityBitEncoding PairList :=
  (mapFramedList rawTwoStateHubSourcePairProgram).comp
    rawConstraintsProgram

/-- The program lists the endpoint pair of each constraint. -/
@[simp] theorem rawTwoStateHubSourcePairsProgram_run
    (raw : RawInstance) :
    rawTwoStateHubSourcePairsProgram.run raw =
      raw.constraints.map rawTwoStateHubSourcePair := by
  simp [rawTwoStateHubSourcePairsProgram]

/-- The numeric hub edge list produced on arbitrary raw inputs. -/
def rawTwoStateHubPairs (raw : RawInstance) (k t : ℕ) :
    List (ℕ × ℕ) :=
  (raw.constraints.map rawTwoStateHubSourcePair).flatMap
    (rawTwoStateHubEdgeBlock (k, t))

/-- Apply the unary-paid edge-block printer to every source edge
occurrence, then flatten in source order. -/
noncomputable def rawTwoStateHubPairsProgram :
    Program (RawInstance × (ℕ × ℕ)) (List (ℕ × ℕ))
      RawInput PairList := by
  let source := projectFirst RawInstance.complexityBitEncoding Meta
  let widths := projectSecond RawInstance.complexityBitEncoding Meta
  let edges := rawTwoStateHubSourcePairsProgram.comp source
  let blocks := (retainedWordRow rawTwoStateHubEdgeBlockProgram).comp
    (widths.fanout edges)
  exact (flattenFramedList Pair).comp blocks

/-- `rawTwoStateHubPairsProgram` computes `rawTwoStateHubPairs`. -/
@[simp] theorem rawTwoStateHubPairsProgram_run
    (raw : RawInstance) (k t : ℕ) :
    rawTwoStateHubPairsProgram.run (raw, (k, t)) =
      rawTwoStateHubPairs raw k t := by
  simp [rawTwoStateHubPairsProgram, rawTwoStateHubPairs,
    List.flatMap_def, List.map_map, Function.comp_def]

/-- Label-zero graph constraints for the numeric hub edge list. -/
noncomputable def rawTwoStateHubConstraintsProgram :
    Program (RawInstance × (ℕ × ℕ)) (List RawConstraint)
      RawInput CList :=
  (mapFramedList rawEqualityEdgeProgram).comp
    rawTwoStateHubPairsProgram

/-- The program turns the hub pairs into constraints. -/
@[simp] theorem rawTwoStateHubConstraintsProgram_run
    (raw : RawInstance) (k t : ℕ) :
    rawTwoStateHubConstraintsProgram.run (raw, (k, t)) =
      (rawTwoStateHubPairs raw k t).map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2] } :
          RawConstraint) := by
  simp [rawTwoStateHubConstraintsProgram]

/-- Physical raw output fields of the checked hub query. -/
noncomputable def rawTwoStateHubFieldsProgram :
    Program (RawInstance × (ℕ × ℕ))
      (ℕ × List RawConstraint) RawInput Fields := by
  let source := projectFirst RawInstance.complexityBitEncoding Meta
  let fields := rawIndependentSetSourceFieldsProgram.comp source
  let vertexCount := (projectFirst U CList).comp fields
  exact (successorUnary.comp vertexCount).fanout
    rawTwoStateHubConstraintsProgram

/-- The fields program adds a hub vertex and the hub constraints. -/
@[simp] theorem rawTwoStateHubFieldsProgram_run
    (raw : RawInstance) (k t : ℕ) :
    rawTwoStateHubFieldsProgram.run (raw, (k, t)) =
      (raw.variableCount + 1,
        (rawTwoStateHubPairs raw k t).map fun edge =>
          ({ label := 0, scope := [edge.1, edge.2] } :
            RawConstraint)) := by
  simp [rawTwoStateHubFieldsProgram]

private theorem twoStateSource_constraints_eq_edge_rows
    (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawTwoStateHubSourcePairs_eq_semantic
    (source : Code) :
    source.val.constraints.map rawTwoStateHubSourcePair =
      (edgesOfCode source).map fun edge =>
        (edge.1.val, edge.2.val) := by
  rw [twoStateSource_constraints_eq_edge_rows]
  simp [rawTwoStateHubSourcePair, List.map_map]

/-- Numeric raw blocks agree with the typed hub graph edge list for
each checked source, including repeated and loop occurrences. -/
theorem rawTwoStateHubPairs_eq_semantic
    (source : Code) (k t : ℕ) :
    rawTwoStateHubPairs source.val k t =
      (twoStateHubEdges (edgesOfCode source) k t).map fun edge =>
        (edge.1.val, edge.2.val) := by
  rw [rawTwoStateHubPairs]
  rw [rawTwoStateHubSourcePairs_eq_semantic]
  simp [twoStateHubEdges, rawTwoStateHubEdgeBlock,
    List.map_flatMap, List.flatMap_map,
    List.map_append, List.map_replicate]

/-- The raw graph writer prints exactly the semantic checked query's
erased source word. -/
theorem rawTwoStateHubFieldsProgram_eq_semantic
    (source : Code) (k t : ℕ) :
    rawTwoStateHubFieldsProgram.run (source.val, (k, t)) =
      (twoStateHubCode source k t).val.serialise := by
  rw [rawTwoStateHubFieldsProgram_run]
  change
    (source.val.variableCount + 1,
      (rawTwoStateHubPairs source.val k t).map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2] } :
          RawConstraint)) =
    (source.val.variableCount + 1,
      (twoStateHubEdges (edgesOfCode source) k t).map
        fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            RawConstraint))
  rw [rawTwoStateHubPairs_eq_semantic]
  simp [List.map_map]

/-- Checked source-paid standard-TM2 writer for one hub query.
Its input carries both copy counts in unary. -/
noncomputable def twoStateHubCodeProgram :
    Program (Code × (ℕ × ℕ)) Code
      (prodBitEncoding bitEncoding Meta) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding Meta) bitEncoding
      (fun input : Code × (ℕ × ℕ) =>
        twoStateHubCode input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × (ℕ × ℕ) =>
        (input.1.val, input.2))
      (function := fun input : Code × (ℕ × ℕ) =>
        twoStateHubCode input.1 input.2.1 input.2.2)
      (raw := rawTwoStateHubFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, ⟨k, t⟩⟩
      change Fields.encode
        (rawTwoStateHubFieldsProgram.run (source.val, (k, t))) =
        Fields.encode (twoStateHubCode source k t).val.serialise
      rw [rawTwoStateHubFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `twoStateHubCodeProgram` computes `twoStateHubCode`. -/
@[simp] theorem twoStateHubCodeProgram_run
    (source : Code) (k t : ℕ) :
    twoStateHubCodeProgram.run (source, (k, t)) =
      twoStateHubCode source k t := rfl

end SymPlGH.Problem.GraphMatrix
