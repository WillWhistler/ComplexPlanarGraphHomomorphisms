module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryRowProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid parallel-edge query row

The source's physical edge-occurrence row pays for the unary copy
schedule `0, ..., m`. Each printed checked query preserves the declared
vertex count and repeats source edges in edge-major order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print every checked parallel-edge query through copy count `m`. -/
noncomputable def parallelEdgeQueryRowProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow parallelEdgeQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      independentSetBISCenterCopyScheduleProgram)

/-- The query row lists the parallel edge codes for every copy count up to the number of edges. -/
@[simp] theorem parallelEdgeQueryRowProgram_run
    (source : Code) :
    parallelEdgeQueryRowProgram.run source =
      List.ofFn (fun index : Fin ((edgesOfCode source).length + 1) =>
        fullSupportParallelEdgeCode source index.val) := by
  simp only [parallelEdgeQueryRowProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run, retainedWordRow_run,
    independentSetBISCenterCopyScheduleProgram_run,
    parallelEdgeQueryProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
