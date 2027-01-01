module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafQueryProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridScheduleProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-only degree-leaf query grid

The source edge row pays for unary indices `k=0..m` and `t=0..2m`.
The physical row is outer-`k`, inner-`t`, matching the two-stage
interpolation order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print the complete checked degree-leaf query grid. -/
noncomputable def twoStateDegreeLeafQueryRowProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow twoStateDegreeLeafQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      positiveTwoStateGridScheduleProgram)

/-- The degree leaf query row program writes the queries. -/
@[simp] theorem twoStateDegreeLeafQueryRowProgram_run
    (source : Code) :
    twoStateDegreeLeafQueryRowProgram.run source =
      (List.range ((edgesOfCode source).length + 1)).flatMap
        fun k =>
          (List.range (2 * (edgesOfCode source).length + 1)).map
            fun t => twoStateDegreeLeafCode source k t := by
  simp [twoStateDegreeLeafQueryRowProgram,
    List.flatMap_def, List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
