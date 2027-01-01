module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareQueryProgram
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Exact-field series-square reduction

The checked one-center-per-edge graph operation replaces a fixed
matrix by its ordinary matrix square. Its singleton query and answer
programs work for every supplied exact presentation. The fixed graph
answer bound permits the same substitution inside an adaptive source.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

/-- Read one exact oracle answer from its framed singleton row. -/
noncomputable def seriesSquareExactRecoveryProgram
    {d : ℕ} (P : Presentation d) :
    Program (Code × List P.K) P.K
      (prodBitEncoding bitEncoding (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let inputEncoding :=
    prodBitEncoding bitEncoding (listBitEncoding P.bitEncoding)
  let answers := projectSecond bitEncoding (listBitEncoding P.bitEncoding)
  let index := constant inputEncoding natBitEncoding 0
  exact (selectFramedListGetD P.bitEncoding 0).comp
    (index.fanout answers)

/-- The series square recovery program returns the first answer, or zero when there is none. -/
@[simp] theorem seriesSquareExactRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (source : Code) (answers : List P.K) :
    (seriesSquareExactRecoveryProgram P).run (source, answers) =
      answers[0]?.getD 0 := by
  simp [seriesSquareExactRecoveryProgram]

/-- One graph query exactly evaluates the ordinary matrix square
over the same exact presentation, including loops and isolates. -/
noncomputable def seriesSquareExactFiniteQuery
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (value (M * M)) (value M) where
  queries source := [seriesSquareCode source]
  recover _ answers := answers[0]?.getD 0
  correct source := by
    have hmatrix : (seriesSquareMatrix M : Matrix (Fin d) (Fin d) P.K) =
        M * M := by
      ext i j
      rfl
    simpa only [hmatrix, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, Option.getD_some] using
      seriesSquareCode_value M source
  queryProgram := (singletonFramedList bitEncoding).comp
    seriesSquareQueryProgram
  recoveryProgram := seriesSquareExactRecoveryProgram P
  queryProgram_run source := by simp
  recoveryProgram_run input := by
    rcases input with ⟨source, answers⟩
    exact seriesSquareExactRecoveryProgram_run P source answers

/-- Adaptive graph-matrix hardness survives a fixed exact
series-square substitution. -/
theorem graphMatrixStructuredTuringHard_of_square
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (hsource : GraphMatrixStructuredTuringHard P (M * M)) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize
    (seriesSquareExactFiniteQuery P M) []
    (graphMatrixValue_polynomialOutputSize P M)⟩

/-- Any fixed number of exact series-square substitutions transfers
adaptive hardness from the corresponding power-of-two matrix. -/
theorem graphMatrixStructuredTuringHard_of_two_power
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (t : ℕ) :
    GraphMatrixStructuredTuringHard P
      (M ^ (2 ^ t) : Matrix (Fin d) (Fin d) P.K) →
      GraphMatrixStructuredTuringHard P M := by
  induction t with
  | zero => simp
  | succ t ih =>
      intro hsource
      have hpower : M ^ (2 ^ (t + 1)) =
          (M ^ (2 ^ t)) * (M ^ (2 ^ t)) := by
        rw [pow_succ, pow_mul, pow_two]
      rw [hpower] at hsource
      exact ih (graphMatrixStructuredTuringHard_of_square
        P (M ^ (2 ^ t)) hsource)

end SymPlGH.Problem.GraphMatrix
