module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixBivariateRationalGridRecoveryProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed coefficient row from rational samples

This exposes the full coefficient row of the rational Lagrange
machine. It is total on arbitrary framed node and sample lists. Exact
recovery requires distinct nodes and a polynomial of degree below the
node-row length.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev P_graphMatrixRationalGridCoefficientsProgram :=
  SymPlGH.Problem.rationalVandermondePresentation
abbrev Q_graphMatrixRationalGridCoefficientsProgram := ratBitEncoding
abbrev GraphMatrixRationalGridCoefficientsProgram.R := listBitEncoding Q_graphMatrixRationalGridCoefficientsProgram
open GraphMatrixRationalGridCoefficientsProgram

/-- Return all ascending coefficients of the rational Lagrange
interpolant of the supplied framed samples. -/
noncomputable def rationalGridCoefficientsProgram :
    Program (List ℚ × List ℚ) (List ℚ)
      (prodBitEncoding R R) R := by
  let toField : Program (List ℚ) (List P_graphMatrixRationalGridCoefficientsProgram.K)
      R (listBitEncoding P_graphMatrixRationalGridCoefficientsProgram.bitEncoding) :=
    mapFramedList P_graphMatrixRationalGridCoefficientsProgram.rationalScalarProgram
  let inputFields :=
    (toField.mapSecond (listBitEncoding P_graphMatrixRationalGridCoefficientsProgram.bitEncoding)).comp
      (toField.mapFirst R)
  exact (mapFramedList P_graphMatrixRationalGridCoefficientsProgram.rationalRetractionProgram).comp
    (P_graphMatrixRationalGridCoefficientsProgram.lagrangeSamplePolynomialProgram.comp inputFields)

/-- The grid coefficients program returns the Lagrange sample polynomial of `samples` on `nodes`. -/
@[simp] theorem rationalGridCoefficientsProgram_run
    (nodes samples : List ℚ) :
    rationalGridCoefficientsProgram.run (nodes, samples) =
      P_graphMatrixRationalGridCoefficientsProgram.lagrangeSamplePolynomialProgram.run (nodes, samples) := by
  simp only [rationalGridCoefficientsProgram, Program.comp_run,
    mapFramedList_run, Program.mapFirst_run, Program.mapSecond_run]
  have hscalar (xs : List ℚ) :
      xs.map P_graphMatrixRationalGridCoefficientsProgram.rationalScalarProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  have hret (xs : List ℚ) :
      xs.map P_graphMatrixRationalGridCoefficientsProgram.rationalRetractionProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hscalar nodes, hscalar samples, hret]

/-- Exact recovery of every coefficient from complete rational
samples at distinct physical nodes. -/
theorem rationalGridCoefficientsProgram_correct
    (nodes : List ℚ) (polynomial : Polynomial ℚ)
    (hnodes : nodes.Nodup)
    (hdegree : polynomial.degree < nodes.length) :
    rationalGridCoefficientsProgram.run
      (nodes, List.ofFn fun i : Fin nodes.length =>
        polynomial.eval (nodes.get i)) =
      List.ofFn fun k : Fin nodes.length =>
        polynomial.coeff k.val := by
  rw [rationalGridCoefficientsProgram_run]
  exact P_graphMatrixRationalGridCoefficientsProgram.lagrangeSamplePolynomialProgram_eq_coefficients
    nodes polynomial hnodes hdegree

end SymPlGH.Problem.GraphMatrix
