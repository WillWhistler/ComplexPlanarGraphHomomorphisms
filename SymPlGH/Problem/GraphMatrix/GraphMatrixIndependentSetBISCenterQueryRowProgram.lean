module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid row of degree-two-center bipartite queries

For a checked source with `m` edge occurrences, the program prints the
queries with copy counts `0, ..., m`. The count is taken from a physically
framed endpoint row. Each binary range index is converted to a unary copy
count under the source-paid cap `m+1` before calling the single-query writer.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixIndependentSetBISCenterQueryRowProgram.N := natBitEncoding
open GraphMatrixIndependentSetBISCenterQueryRowProgram
abbrev GraphMatrixIndependentSetBISCenterQueryRowProgram.U := unaryNatBitEncoding

/-- Read the checked source's physical edge-occurrence count in unary. -/
noncomputable def independentSetEdgeCountUnaryProgram :
    Program Code ℕ bitEncoding U :=
  (framedListLengthUnary N).comp (endpointRowProgram 0)

/-- The edge count program writes the edge count in unary. -/
@[simp] theorem independentSetEdgeCountUnaryProgram_run
    (source : Code) :
    independentSetEdgeCountUnaryProgram.run source =
      (edgesOfCode source).length := by
  simp [independentSetEdgeCountUnaryProgram,
    edgesOfCode_length]

/-- The physical copy-count schedule, each entry in unary. -/
noncomputable def independentSetBISCenterCopyScheduleProgram :
    Program Code (List ℕ) bitEncoding (listBitEncoding U) := by
  let bound : Program Code ℕ bitEncoding U :=
    successorUnary.comp independentSetEdgeCountUnaryProgram
  let indices : Program Code (List ℕ) bitEncoding
      (listBitEncoding N) := unaryRange.comp bound
  let indexToUnary : Program (ℕ × ℕ) ℕ
      (prodBitEncoding U N) U :=
    boundedBinaryToUnary.comp (swapProduct U N)
  exact (retainedWordRow indexToUnary).comp
    (bound.fanout indices)

/-- The copy schedule program lists the copy counts. -/
@[simp] theorem independentSetBISCenterCopyScheduleProgram_run
    (source : Code) :
    independentSetBISCenterCopyScheduleProgram.run source =
      List.range ((edgesOfCode source).length + 1) := by
  simp only [independentSetBISCenterCopyScheduleProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run, swapProduct_run,
    boundedBinaryToUnary_run, unaryRange_run,
    successorUnary_run, independentSetEdgeCountUnaryProgram_run]
  have hmap :
      List.map (fun entry => min entry ((edgesOfCode source).length + 1))
        (List.range ((edgesOfCode source).length + 1)) =
      List.map id (List.range ((edgesOfCode source).length + 1)) := by
    apply List.map_congr_left
    intro i hi
    exact Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hi))
  simpa only [List.map_id] using hmap

/-- Print the complete source-paid row of checked bipartite queries. -/
noncomputable def independentSetBISCenterQueryRowProgram :
    Program Code (List BipartiteIndependentSet.Code)
      bitEncoding
      (listBitEncoding BipartiteIndependentSet.bitEncoding) :=
  (retainedWordRow independentSetBISCenterQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      independentSetBISCenterCopyScheduleProgram)

/-- The query row program writes all center queries. -/
@[simp] theorem independentSetBISCenterQueryRowProgram_run
    (source : Code) :
    independentSetBISCenterQueryRowProgram.run source =
      List.ofFn (fun i : Fin ((edgesOfCode source).length + 1) =>
        independentSetBISCenterQuery source i.val) := by
  simp only [independentSetBISCenterQueryRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    independentSetBISCenterCopyScheduleProgram_run,
    independentSetBISCenterQueryProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
