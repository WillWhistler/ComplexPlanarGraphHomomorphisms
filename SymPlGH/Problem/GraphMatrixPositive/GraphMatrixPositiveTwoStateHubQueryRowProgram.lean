module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubQueryProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridScheduleProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid hub-query grid

The outer coordinate repeats source edges; the inner coordinate
repeats hub spokes. Both are printed in unary before any checked query
is assembled. The row is ordered with outer `k` major and inner `t`
minor.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The full source-only standard-TM2 grid of checked hub queries. -/
noncomputable def twoStateHubCodeRowProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow twoStateHubCodeProgram).comp
    ((Program.identity bitEncoding).fanout
      positiveTwoStateGridScheduleProgram)

/-- The hub code row program writes the hub codes. -/
@[simp] theorem twoStateHubCodeRowProgram_run
    (source : Code) :
    twoStateHubCodeRowProgram.run source =
      (List.range ((edgesOfCode source).length + 1)).flatMap
        fun k =>
          (List.range (2 * (edgesOfCode source).length + 1)).map
            fun t => twoStateHubCode source k t := by
  simp [twoStateHubCodeRowProgram,
    positiveTwoStateGridScheduleProgram_run,
    List.flatMap_def, List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
