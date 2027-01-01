module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RationalCoboundaryRowsProgram
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical BLP wire-marginal row

A row annotation gives the positive endpoint, negative endpoint and
queried wire label. Each variable annotation gives its occurrence and
the labels seen at those two endpoints. The program prints the signed
difference of the matching positive and negative indicators. The
variable annotations are physically supplied and pay for row length.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPMarginalRowProgram.N := natBitEncoding
open RationalNetworkBLPMarginalRowProgram
abbrev RationalNetworkBLPMarginalRowProgram.Q := ratBitEncoding
abbrev RationalNetworkBLPMarginalRowProgram.Triple := (ℕ × ℕ) × ℕ
abbrev RationalNetworkBLPMarginalRowProgram.TripleEncoding := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalNetworkBLPMarginalRowProgram.Triples := listBitEncoding TripleEncoding
abbrev RationalNetworkBLPMarginalRowProgram.QL := listBitEncoding Q
abbrev RationalNetworkBLPMarginalRowProgram.CellInput := prodBitEncoding TripleEncoding TripleEncoding
abbrev RationalNetworkBLPMarginalRowProgram.RowInput := prodBitEncoding TripleEncoding Triples

/-- Signed coefficient from a row and variable annotation. -/
def rationalNetworkBLPMarginalCoefficient
    (row tuple : Triple) : ℚ :=
  (if tuple.1.1 = row.1.1 ∧ tuple.1.2 = row.2 then 1 else 0) -
    (if tuple.1.1 = row.1.2 ∧ tuple.2 = row.2 then 1 else 0)

/-- Print one rational wire-marginal coefficient from binary index
and label annotations. -/
noncomputable def rationalNetworkBLPMarginalCellProgram :
    Program (Triple × Triple) ℚ CellInput Q := by
  let row := projectFirst TripleEncoding TripleEncoding
  let tuple := projectSecond TripleEncoding TripleEncoding
  let rowEnds := (projectFirst (prodBitEncoding N N) N).comp row
  let rowPos := (projectFirst N N).comp rowEnds
  let rowNeg := (projectSecond N N).comp rowEnds
  let rowLabel := (projectSecond (prodBitEncoding N N) N).comp row
  let tupleFirstTwo :=
    (projectFirst (prodBitEncoding N N) N).comp tuple
  let tupleOcc := (projectFirst N N).comp tupleFirstTwo
  let tuplePos := (projectSecond N N).comp tupleFirstTwo
  let tupleNeg := (projectSecond (prodBitEncoding N N) N).comp tuple
  let indicator
      (left right : Program (Triple × Triple) ℕ CellInput N) :=
    rationalIndicatorProgram.comp (equal.comp (left.fanout right))
  let positive := rationalMultiplication.comp
    ((indicator tupleOcc rowPos).fanout
      (indicator tuplePos rowLabel))
  let negative := rationalMultiplication.comp
    ((indicator tupleOcc rowNeg).fanout
      (indicator tupleNeg rowLabel))
  exact rationalSubtraction.comp (positive.fanout negative)

/-- The cell program computes the marginal coefficient of the tuple for the row. -/
@[simp] theorem rationalNetworkBLPMarginalCellProgram_run
    (row tuple : Triple) :
    rationalNetworkBLPMarginalCellProgram.run (row, tuple) =
      rationalNetworkBLPMarginalCoefficient row tuple := by
  simp [rationalNetworkBLPMarginalCellProgram,
    rationalNetworkBLPMarginalCoefficient, ite_and]
  split_ifs <;> simp_all

/-- Print the complete marginal-difference row over all physically
supplied variable annotations. -/
noncomputable def rationalNetworkBLPMarginalRowProgram :
    Program (Triple × List Triple) (List ℚ) RowInput QL :=
  retainedWordRow rationalNetworkBLPMarginalCellProgram

/-- The program prints the marginal coefficient of every variable tuple for the given row. -/
@[simp] theorem rationalNetworkBLPMarginalRowProgram_run
    (row : Triple) (tuples : List Triple) :
    rationalNetworkBLPMarginalRowProgram.run (row, tuples) =
      tuples.map (rationalNetworkBLPMarginalCoefficient row) := by
  simp [rationalNetworkBLPMarginalRowProgram]

end SymPlGH.Complexity.Structured
