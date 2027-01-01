module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPOccurrenceEnumeration
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Numeric view of a binary planar CSP graph

The physical CSP compiler works with ordinary numeric constraint records.
This file identifies their filtered binary rows with the canonical public
graph's edge list. The source order and repeated occurrences are preserved.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

/-- The numeric form of a constraint occurrence. -/
def ConstraintOccurrence.toNumeric {n : ℕ}
    (occurrence : ConstraintOccurrence n) :
    SymPlGH.Problem.CSP.RawConstraint where
  label := occurrence.label
  scope := occurrence.args.map Fin.val

/-- The numeric form of a code. -/
def RawCode.toNumeric (code : RawCode) :
    SymPlGH.Problem.CSP.RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints.map ConstraintOccurrence.toNumeric

end BinaryPlanarCSP.Statement

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity.Structured

abbrev N_planarBinaryCSPNumericGraph := natBitEncoding
private abbrev L := listBitEncoding N_planarBinaryCSPNumericGraph
abbrev PlanarBinaryCSPNumericGraph.C := RawConstraint.bitEncoding
open PlanarBinaryCSPNumericGraph
abbrev E_planarBinaryCSPNumericGraph := prodBitEncoding N_planarBinaryCSPNumericGraph N_planarBinaryCSPNumericGraph

/-- The numeric compiler's binary-row test reads the framed scope
length and compares it with the fixed arity two. -/
noncomputable def RawConstraint.binaryArityProgram :
    Program RawConstraint Bool C boolBitEncoding :=
  equal.comp
    (((lengthFramedList N_planarBinaryCSPNumericGraph).comp RawConstraint.scopeProgram).fanout
      (constant C N_planarBinaryCSPNumericGraph 2))

/-- Running `RawConstraint.binaryArityProgram` on `record` returns `decide (record.scope.length =
    2)`. -/
@[simp] theorem RawConstraint.binaryArityProgram_run
    (record : RawConstraint) :
    RawConstraint.binaryArityProgram.run record =
      decide (record.scope.length = 2) := by
  simp [RawConstraint.binaryArityProgram]

/-- Read the two ordered endpoints. Its default values are irrelevant
after the binary-row filter, but make the machine total on raw records. -/
noncomputable def RawConstraint.binaryEndpointsProgram :
    Program RawConstraint (ℕ × ℕ) C E_planarBinaryCSPNumericGraph := by
  let first := (selectFramedListGetD N_planarBinaryCSPNumericGraph 0).comp
    ((constant C N_planarBinaryCSPNumericGraph 0).fanout RawConstraint.scopeProgram)
  let second := (selectFramedListGetD N_planarBinaryCSPNumericGraph 0).comp
    ((constant C N_planarBinaryCSPNumericGraph 1).fanout RawConstraint.scopeProgram)
  exact first.fanout second

/-- Running `RawConstraint.binaryEndpointsProgram` on `record` returns `(record.scope.getD 0 0,
    record.scope.getD 1 0)`. -/
@[simp] theorem RawConstraint.binaryEndpointsProgram_run
    (record : RawConstraint) :
    RawConstraint.binaryEndpointsProgram.run record =
      (record.scope.getD 0 0, record.scope.getD 1 0) := rfl

/-- The edges of the binary constraints of a numeric instance. -/
def RawInstance.numericBinaryEdges (code : RawInstance) :
    List (ℕ × ℕ) :=
  (code.constraints.filter fun record =>
    decide (record.scope.length = 2)).map fun record =>
      (record.scope.getD 0 0, record.scope.getD 1 0)

/-- A source-paid framed scan emits the ordinary numeric edge row.
Unary occurrences are dropped; binary occurrences keep their order. -/
noncomputable def RawInstance.numericBinaryEdgesProgram :
    Program RawInstance (List (ℕ × ℕ))
      RawInstance.complexityBitEncoding (listBitEncoding E_planarBinaryCSPNumericGraph) :=
  (mapFramedList RawConstraint.binaryEndpointsProgram).comp
    ((filterFramedList RawConstraint.binaryArityProgram).comp
      RawInstance.constraintsFrameProgram)

/-- Running `RawInstance.numericBinaryEdgesProgram` on `code` returns `code.numericBinaryEdges`. -/
@[simp] theorem RawInstance.numericBinaryEdgesProgram_run
    (code : RawInstance) :
    RawInstance.numericBinaryEdgesProgram.run code =
      code.numericBinaryEdges := by
  have htest : RawConstraint.binaryArityProgram.run =
      (fun record => decide (record.scope.length = 2)) := by
    funext record
    exact RawConstraint.binaryArityProgram_run record
  have hends : RawConstraint.binaryEndpointsProgram.run =
      (fun record =>
        (record.scope.getD 0 0, record.scope.getD 1 0)) := by
    funext record
    exact RawConstraint.binaryEndpointsProgram_run record
  simp [RawInstance.numericBinaryEdgesProgram,
    RawInstance.numericBinaryEdges, htest, hends]

end SymPlGH.Problem.CSP

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

end BinaryPlanarCSP.Statement
