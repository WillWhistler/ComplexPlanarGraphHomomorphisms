module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationResponseSize
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Costed selection of any exponent-graph coefficient

The public source consists of a checked graph and a binary natural
coefficient index. The graph pays for the complete sample row through
its fixed-table degree bound. The same row recovers any requested
coefficient, returning zero beyond the bound. Its complete oracle
answer transcript has a source-only polynomial bit bound.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev GraphMatrixPowerCoefficientReduction.N := natBitEncoding
open GraphMatrixPowerCoefficientReduction
abbrev GraphMatrixPowerCoefficientReduction.NR := listBitEncoding N
abbrev GraphMatrixPowerCoefficientReduction.A := prodBitEncoding bitEncoding N
abbrev I_graphMatrixPowerCoefficientReduction := prodBitEncoding A NR

/-- The query row depends only on the checked graph. -/
noncomputable def exponentGraphCoefficientQueryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (Code × ℕ) (List Code) A
      (listBitEncoding bitEncoding) :=
  (exponentGraphQueryRowProgram E).comp
    (projectFirst bitEncoding N)

/-- The coefficient query program applies the query row program to the source. -/
@[simp] theorem exponentGraphCoefficientQueryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) (degree : ℕ) :
    (exponentGraphCoefficientQueryProgram E).run
      (source, degree) =
      (exponentGraphQueryRowProgram E).run source := by
  simp [exponentGraphCoefficientQueryProgram]

/-- The complete standard-TM2 recovery program reads the binary
coefficient index and the exact natural oracle answer row. -/
noncomputable def exponentGraphCoefficientRecoveryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program ((Code × ℕ) × List ℕ) ℕ I_graphMatrixPowerCoefficientReduction N := by
  let input := projectFirst A NR
  let source := (projectFirst bitEncoding N).comp input
  let degree := (projectSecond bitEncoding N).comp input
  let answers := projectSecond A NR
  let nodes := (exponentGraphNodeRowProgram E).comp source
  let samples := (mapFramedList naturalToRational).comp answers
  exact rationalNumeratorToNatural.comp
    (rationalLagrangeCoefficientProgram.comp
      (degree.fanout (nodes.fanout samples)))

/-- The coefficient recovery program reads the requested Lagrange coefficient from the answers. -/
@[simp] theorem exponentGraphCoefficientRecoveryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) (degree : ℕ) (answers : List ℕ) :
    (exponentGraphCoefficientRecoveryProgram E).run
      ((source, degree), answers) =
        (rationalLagrangeCoefficientProgram.run
          (degree, ((exponentGraphNodeRowProgram E).run source,
            answers.map naturalToRational.run))).num.toNat := by
  simp [exponentGraphCoefficientRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
