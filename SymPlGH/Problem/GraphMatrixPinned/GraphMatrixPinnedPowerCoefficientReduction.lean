module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPowerQueryRowProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationPrograms
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Costed selection of a pinned exponent-graph coefficient

The source is a checked graph with singleton pins and a binary
coefficient index. The physical graph pays for the sample count.
Every query retains the complete pin row, and rational interpolation
recovers the requested natural coefficient, including zero above the
degree bound.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev GraphMatrixPinnedPowerCoefficientReduction.N := natBitEncoding
open GraphMatrixPinnedPowerCoefficientReduction
abbrev GraphMatrixPinnedPowerCoefficientReduction.NR := listBitEncoding N
noncomputable abbrev GraphMatrixPinnedPowerCoefficientReduction.A (d : ℕ) :=
  prodBitEncoding (pinnedGraphCodeBitEncoding d) N
noncomputable abbrev I_graphMatrixPinnedPowerCoefficientReduction (d : ℕ) :=
  prodBitEncoding (A d) NR

/-- The pinned query row depends only on the checked graph and pins. -/
noncomputable def pinnedExponentCoefficientQueryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d × ℕ) (List (PinnedGraphCode d))
      (A d) (listBitEncoding (pinnedGraphCodeBitEncoding d)) :=
  (pinnedExponentQueryRowProgram E).comp
    (projectFirst (pinnedGraphCodeBitEncoding d) N)

/-- The coefficient query program applies the query row program to the source. -/
@[simp] theorem pinnedExponentCoefficientQueryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) (degree : ℕ) :
    (pinnedExponentCoefficientQueryProgram E).run
      (source, degree) =
        (pinnedExponentQueryRowProgram E).run source := by
  simp [pinnedExponentCoefficientQueryProgram]

/-- Read the binary index, graph-derived nodes and natural answer row. -/
noncomputable def pinnedExponentCoefficientRecoveryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program ((PinnedGraphCode d × ℕ) × List ℕ) ℕ (I_graphMatrixPinnedPowerCoefficientReduction d) N := by
  let input := projectFirst (A d) NR
  let source := (projectFirst (pinnedGraphCodeBitEncoding d) N).comp input
  let graph := (pinnedGraphProjectGraphProgram d).comp source
  let degree := (projectSecond (pinnedGraphCodeBitEncoding d) N).comp input
  let answers := projectSecond (A d) NR
  let nodes := (exponentGraphNodeRowProgram E).comp graph
  let samples := (mapFramedList naturalToRational).comp answers
  exact rationalNumeratorToNatural.comp
    (rationalLagrangeCoefficientProgram.comp
      (degree.fanout (nodes.fanout samples)))

/-- The coefficient recovery program reads the requested Lagrange coefficient from the answers. -/
@[simp] theorem pinnedExponentCoefficientRecoveryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) (degree : ℕ)
    (answers : List ℕ) :
    (pinnedExponentCoefficientRecoveryProgram E).run
      ((source, degree), answers) =
        (rationalLagrangeCoefficientProgram.run
          (degree, ((exponentGraphNodeRowProgram E).run
            source.val.1, answers.map naturalToRational.run))).num.toNat := by
  simp [pinnedExponentCoefficientRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
