module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixVariableRationalVandermonde
public import SymPlGH.Statement.LagrangeSamplePolynomialCorrect
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed selection of one rational interpolation coefficient

A framed row of distinct rational nodes and a framed row of rational
samples determine the ascending coefficient list of a bounded-degree
polynomial. The program returns the requested coefficient by binary
index, with zero for an out-of-range index. Its time and output-size
certificates are measured in the complete physical input word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev P_graphMatrixRationalLagrangeCoefficientProgram :=
  SymPlGH.Problem.rationalVandermondePresentation
abbrev Q_graphMatrixRationalLagrangeCoefficientProgram := ratBitEncoding
abbrev GraphMatrixRationalLagrangeCoefficientProgram.R := listBitEncoding Q_graphMatrixRationalLagrangeCoefficientProgram
open GraphMatrixRationalLagrangeCoefficientProgram
abbrev I_graphMatrixRationalLagrangeCoefficientProgram := prodBitEncoding natBitEncoding (prodBitEncoding R R)

/-- Select one ascending coefficient of the exact rational Lagrange
interpolant of a physically supplied node/sample row. -/
noncomputable def rationalLagrangeCoefficientProgram :
    Program (ℕ × (List ℚ × List ℚ)) ℚ I_graphMatrixRationalLagrangeCoefficientProgram Q_graphMatrixRationalLagrangeCoefficientProgram := by
  let index := projectFirst natBitEncoding (prodBitEncoding R R)
  let samples := projectSecond natBitEncoding (prodBitEncoding R R)
  let toField : Program (List ℚ) (List P_graphMatrixRationalLagrangeCoefficientProgram.K)
      R (listBitEncoding P_graphMatrixRationalLagrangeCoefficientProgram.bitEncoding) :=
    mapFramedList P_graphMatrixRationalLagrangeCoefficientProgram.rationalScalarProgram
  let inputFields :=
    (toField.mapSecond (listBitEncoding P_graphMatrixRationalLagrangeCoefficientProgram.bitEncoding)).comp
      (toField.mapFirst R)
  let interpolate := P_graphMatrixRationalLagrangeCoefficientProgram.lagrangeSamplePolynomialProgram.comp
    (inputFields.comp samples)
  let coefficients :=
    (mapFramedList P_graphMatrixRationalLagrangeCoefficientProgram.rationalRetractionProgram).comp interpolate
  exact (selectFramedListGetD Q_graphMatrixRationalLagrangeCoefficientProgram 0).comp
    (index.fanout coefficients)

/-- The program returns the coefficient at the given index of the interpolating polynomial. -/
@[simp] theorem rationalLagrangeCoefficientProgram_run
    (index : ℕ) (nodes samples : List ℚ) :
    rationalLagrangeCoefficientProgram.run
        (index, (nodes, samples)) =
      (P_graphMatrixRationalLagrangeCoefficientProgram.lagrangeSamplePolynomialProgram.run
        (nodes, samples))[index]?.getD 0 := by
  simp only [rationalLagrangeCoefficientProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, Program.mapFirst_run,
    Program.mapSecond_run, selectFramedListGetD_run]
  have hscalar (xs : List ℚ) :
      xs.map P_graphMatrixRationalLagrangeCoefficientProgram.rationalScalarProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  have hret (xs : List ℚ) :
      xs.map P_graphMatrixRationalLagrangeCoefficientProgram.rationalRetractionProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hscalar nodes, hscalar samples, hret]

/-- Exact coefficient selection from a full distinct-node sample row.
The selected index is certified to be within the node row. -/
theorem rationalLagrangeCoefficientProgram_correct
    (nodes : List ℚ) (polynomial : Polynomial ℚ)
    (hnodes : nodes.Nodup)
    (hdegree : polynomial.degree < nodes.length)
    (index : Fin nodes.length) :
    rationalLagrangeCoefficientProgram.run
      (index.val,
        (nodes, List.ofFn fun i : Fin nodes.length =>
          polynomial.eval (nodes.get i))) =
      polynomial.coeff index.val := by
  rw [rationalLagrangeCoefficientProgram_run,
    P_graphMatrixRationalLagrangeCoefficientProgram.lagrangeSamplePolynomialProgram_eq_coefficients
      nodes polynomial hnodes hdegree]
  simp

end SymPlGH.Problem.GraphMatrix
