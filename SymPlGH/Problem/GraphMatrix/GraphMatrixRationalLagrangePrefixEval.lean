module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Complexity.Structured.FixedIntegerPolynomialEval
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Problem.TutteDiagonalShiftStepCorrect
public import Mathlib.Tactic

/-!
# Costed evaluation of a low-degree coefficient prefix

Distinct rational nodes and exact natural samples determine a
polynomial. This program interpolates its rational coefficient row,
keeps a binary-specified low-degree prefix, and evaluates that prefix
at two. On a natural polynomial whose degree is below the prefix
length, the output is its exact natural value at two.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured
open SymPlGH.Statement
open SymPlGH.Problem
open Polynomial

noncomputable abbrev P_graphMatrixRationalLagrangePrefixEval :=
  SymPlGH.Problem.rationalVandermondePresentation
abbrev N_graphMatrixRationalLagrangePrefixEval := natBitEncoding
abbrev Q_graphMatrixRationalLagrangePrefixEval := ratBitEncoding
abbrev GraphMatrixRationalLagrangePrefixEval.QR := listBitEncoding Q_graphMatrixRationalLagrangePrefixEval
open GraphMatrixRationalLagrangePrefixEval
abbrev I_graphMatrixRationalLagrangePrefixEval := prodBitEncoding N_graphMatrixRationalLagrangePrefixEval (prodBitEncoding QR QR)

/-- Interpolate the complete ascending rational coefficient row from
physical node and sample lists. -/
noncomputable def rationalLagrangePolynomialProgram :
    Program (List ℚ × List ℚ) (List ℚ)
      (prodBitEncoding QR QR) QR := by
  let toField : Program (List ℚ) (List P_graphMatrixRationalLagrangePrefixEval.K)
      QR (listBitEncoding P_graphMatrixRationalLagrangePrefixEval.bitEncoding) :=
    mapFramedList P_graphMatrixRationalLagrangePrefixEval.rationalScalarProgram
  let inputFields :=
    (toField.mapSecond (listBitEncoding P_graphMatrixRationalLagrangePrefixEval.bitEncoding)).comp
      (toField.mapFirst QR)
  exact (mapFramedList P_graphMatrixRationalLagrangePrefixEval.rationalRetractionProgram).comp
    (P_graphMatrixRationalLagrangePrefixEval.lagrangeSamplePolynomialProgram.comp inputFields)

/-- The Lagrange program computes the interpolating polynomial. -/
@[simp] theorem rationalLagrangePolynomialProgram_run
    (nodes samples : List ℚ) :
    rationalLagrangePolynomialProgram.run (nodes, samples) =
      P_graphMatrixRationalLagrangePrefixEval.lagrangeSamplePolynomialProgram.run (nodes, samples) := by
  change
    (P_graphMatrixRationalLagrangePrefixEval.lagrangeSamplePolynomialProgram.run
      (nodes.map P_graphMatrixRationalLagrangePrefixEval.rationalScalarProgram.run,
       samples.map P_graphMatrixRationalLagrangePrefixEval.rationalScalarProgram.run)).map
        P_graphMatrixRationalLagrangePrefixEval.rationalRetractionProgram.run = _
  have hscalar (xs : List ℚ) :
      xs.map P_graphMatrixRationalLagrangePrefixEval.rationalScalarProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  have hret (xs : List ℚ) :
      xs.map P_graphMatrixRationalLagrangePrefixEval.rationalRetractionProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hscalar nodes, hscalar samples]
  exact hret _

/-- The exact sample row of a bounded-degree rational polynomial
recovers its full ascending coefficient row. -/
theorem rationalLagrangePolynomialProgram_correct
    (nodes : List ℚ) (p : Polynomial ℚ)
    (hnodes : nodes.Nodup)
    (hdegree : p.degree < nodes.length) :
    rationalLagrangePolynomialProgram.run
      (nodes, List.ofFn fun i : Fin nodes.length =>
        p.eval (nodes.get i)) =
      List.ofFn fun i : Fin nodes.length => p.coeff i.val := by
  rw [rationalLagrangePolynomialProgram_run]
  exact P_graphMatrixRationalLagrangePrefixEval.lagrangeSamplePolynomialProgram_eq_coefficients
    nodes p hnodes hdegree

/-- Keep the first `count` rational coefficients, cast their natural
numerators to signed integers, and evaluate at the fixed point two. -/
noncomputable def rationalLagrangePrefixEvalProgram :
    Program (ℕ × (List ℚ × List ℚ)) ℕ I_graphMatrixRationalLagrangePrefixEval N_graphMatrixRationalLagrangePrefixEval := by
  let count := projectFirst N_graphMatrixRationalLagrangePrefixEval (prodBitEncoding QR QR)
  let rows := projectSecond N_graphMatrixRationalLagrangePrefixEval (prodBitEncoding QR QR)
  let coefficients := rationalLagrangePolynomialProgram.comp rows
  let selected := (takeFramedList Q_graphMatrixRationalLagrangePrefixEval).comp
    (count.fanout coefficients)
  let naturals := (mapFramedList rationalNumeratorToNatural).comp selected
  let integers := (mapFramedList naturalToInteger).comp naturals
  exact integerToNatural.comp
    ((fixedIntegerPolynomialEvalProgram 2).comp integers)

/-- The program evaluates a prefix of the coefficients of the interpolating polynomial. -/
@[simp] theorem rationalLagrangePrefixEvalProgram_run
    (count : ℕ) (nodes samples : List ℚ) :
    rationalLagrangePrefixEvalProgram.run
      (count, (nodes, samples)) =
      ((fixedIntegerPolynomialEvalProgram 2).run
        (((rationalLagrangePolynomialProgram.run
          (nodes, samples)).take count).map
            (fun value : ℚ => (value.num.toNat : ℤ)))).toNat := by
  simp only [rationalLagrangePrefixEvalProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    takeFramedList_run, mapFramedList_run,
    naturalToInteger_run, rationalNumeratorToNatural_run,
    integerToNatural_run, List.map_map,
    Function.comp_def]

end SymPlGH.Problem.GraphMatrix
