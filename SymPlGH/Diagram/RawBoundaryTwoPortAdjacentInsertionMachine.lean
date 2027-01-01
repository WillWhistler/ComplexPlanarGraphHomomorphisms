module

public import SymPlGH.Diagram.RawBoundaryRotateBackMachine
public import SymPlGH.Diagram.RawBoundaryReverseCorrectness
public import SymPlGH.Source.BoundaryRotationInverse
public import SymPlGH.Diagram.RawBoundaryRotateMachine
public import SymPlGH.Diagram.RawDisjointComplexity
public import SymPlGH.Diagram.RawGlueMachine
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed raw insertion of a two-port box at the first boundary

The input is a pair of unchecked raw records. The host's declared boundary
count selects adjacent boundary positions after backward rotation and
disjoint union. Every step is a standard two-tape program, including
extraction and subtraction of the declared count.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity.Structured

/-- Total raw insertion, including malformed shape records. -/
def adjacentInsertTwoPortAtFirstBoundary
    (host box : RawShapeCode) : RawShapeCode :=
  (((host.rotateBoundaryBack.disjointUnion box).gluePair
    (host.boundaryCount - 1) host.boundaryCount).rotateBoundary)

noncomputable def disjointUnionProgram :
    Program (RawShapeCode × RawShapeCode) RawShapeCode
      disjointUnionInputBitEncoding bitEncoding where
  run := disjointUnionFromInput
  outputSize := disjointUnion_polynomialOutputSize
  polytime := disjointUnion_polytime

/-- Extract the declared host boundary count from its complete raw record. -/
noncomputable def hostBoundaryCountProgram :
    Program (RawShapeCode × RawShapeCode) ℕ
      (prodBitEncoding bitEncoding bitEncoding)
      natBitEncoding :=
  (scalarNaturalProgram 2).comp
    (projectFirst bitEncoding bitEncoding)

/-- The host boundary count program returns the boundary count of the host. -/
@[simp] theorem hostBoundaryCountProgram_run
    (host box : RawShapeCode) :
    hostBoundaryCountProgram.run (host, box) =
      host.boundaryCount := by
  simp [hostBoundaryCountProgram, serialise]

/-- Complete polynomial-time standard-machine insertion program. -/
noncomputable def adjacentInsertTwoPortProgram :
    Program (RawShapeCode × RawShapeCode) RawShapeCode
      (prodBitEncoding bitEncoding bitEncoding) bitEncoding := by
  let count := hostBoundaryCountProgram
  let first := subtractSucc.comp
    (count.fanout
      (constant (prodBitEncoding bitEncoding bitEncoding)
        natBitEncoding 0))
  let positions := first.fanout count
  let rotated := rotateBoundaryBackProgram.parallel
    (Program.identity bitEncoding)
  let union := disjointUnionProgram.comp rotated
  let request := union.fanout positions
  exact rotateBoundaryProgram.comp
    (gluePairProgram.comp request)

/-- The adjacent insertion program inserts a two-port box into a host. -/
@[simp] theorem adjacentInsertTwoPortProgram_run
    (host box : RawShapeCode) :
    adjacentInsertTwoPortProgram.run (host, box) =
      adjacentInsertTwoPortAtFirstBoundary host box := by
  rfl

end SymPlGH.Diagram.RawShapeCode
