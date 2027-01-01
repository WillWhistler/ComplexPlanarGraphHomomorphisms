module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateNodeRows
public import SymPlGH.Complexity.Structured.FramedUnaryIndices
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid two-state query grid schedule

The checked source's edge-occurrence row pays for the outer copy
indices `0..m` and inner leaf or hub indices `0..2m`. The physical
output contains each pair in outer-major order, with both indices in
unary for subsequent query writers.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPositiveTwoStateGridScheduleProgram.U := unaryNatBitEncoding
open GraphMatrixPositiveTwoStateGridScheduleProgram
abbrev UR := listBitEncoding U

/-- Every index from zero through a unary bound, printed in unary. -/
noncomputable def unaryClosedRangeProgram :
    Program ℕ (List ℕ) U UR :=
  (framedUnaryIndices unitBitEncoding).comp
    (unaryMarkers.comp successorUnary)

/-- `unaryClosedRangeProgram` lists the numbers from zero to the bound. -/
@[simp] theorem unaryClosedRangeProgram_run (bound : ℕ) :
    unaryClosedRangeProgram.run bound =
      List.range (bound + 1) := by
  simp [unaryClosedRangeProgram, unaryMarkers]

/-- The complete rectangular source-only schedule in `(k,t)` order. -/
noncomputable def positiveTwoStateGridScheduleProgram :
    Program Code (List (ℕ × ℕ)) bitEncoding
      (listBitEncoding (prodBitEncoding U U)) := by
  let dimensions := positiveTwoStateGridDimensionsProgram
  let outer := unaryClosedRangeProgram.comp
    ((projectFirst U U).comp dimensions)
  let inner := unaryClosedRangeProgram.comp
    ((projectSecond U U).comp dimensions)
  exact (cartesianFramedList U U).comp (outer.fanout inner)

/-- The grid schedule program lists the grid points. -/
@[simp] theorem positiveTwoStateGridScheduleProgram_run
    (source : Code) :
    positiveTwoStateGridScheduleProgram.run source =
      (List.range ((edgesOfCode source).length + 1)).flatMap
        fun k =>
          (List.range (2 * (edgesOfCode source).length + 1)).map
            fun t => (k, t) := by
  simp [positiveTwoStateGridScheduleProgram]

end SymPlGH.Problem.GraphMatrix
