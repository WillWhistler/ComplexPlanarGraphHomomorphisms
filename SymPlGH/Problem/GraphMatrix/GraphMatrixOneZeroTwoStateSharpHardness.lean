module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateSharpHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareResponseSize
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Sharp hardness for a symmetric two-state table with one zero diagonal

One center per edge turns the target table into its positive rank-two
square. The source-only singleton query writer, exact value identity,
and natural response bound make this a costed nonadaptive reduction.
Composition with the proved positive rank-two chart supplies sharp
hardness under the checked graph and natural answer encodings.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

abbrev N_graphMatrixOneZeroTwoStateSharpHardness := natBitEncoding
abbrev GraphMatrixOneZeroTwoStateSharpHardness.NR := listBitEncoding N_graphMatrixOneZeroTwoStateSharpHardness
open GraphMatrixOneZeroTwoStateSharpHardness

/-- Print the unique checked series-square query as a framed list. -/
noncomputable def seriesSquareSingletonQueryProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (singletonFramedList bitEncoding).comp seriesSquareQueryProgram

/-- The query program asks only for the series square code. -/
@[simp] theorem seriesSquareSingletonQueryProgram_run
    (source : Code) :
    seriesSquareSingletonQueryProgram.run source =
      [seriesSquareCode source] := by
  simp [seriesSquareSingletonQueryProgram]

/-- Read the sole natural oracle answer, with zero on a short row. -/
noncomputable def seriesSquareSingletonRecoveryProgram :
    Program (Code × List ℕ) ℕ
      (prodBitEncoding bitEncoding NR) N_graphMatrixOneZeroTwoStateSharpHardness := by
  let inputEncoding := prodBitEncoding bitEncoding NR
  let answers := projectSecond bitEncoding NR
  let zero := constant inputEncoding N_graphMatrixOneZeroTwoStateSharpHardness 0
  exact (selectFramedListGetD N_graphMatrixOneZeroTwoStateSharpHardness 0).comp
    (zero.fanout answers)

/-- The recovery program returns the first answer, or zero when there is none. -/
@[simp] theorem seriesSquareSingletonRecoveryProgram_run
    (source : Code) (answers : List ℕ) :
    seriesSquareSingletonRecoveryProgram.run
        (source, answers) = answers[0]?.getD 0 := by
  simp [seriesSquareSingletonRecoveryProgram]

/-- Exact standard-TM2 singleton reduction from the positive matrix
square to the original symmetric matrix. No nonzero-entry hypothesis
is needed for this value-preserving construction. -/
noncomputable def positiveSquareToOriginalStructuredFiniteQuery
    (a b c : ℕ) :
    StructuredFiniteQuery bitEncoding bitEncoding N_graphMatrixOneZeroTwoStateSharpHardness N_graphMatrixOneZeroTwoStateSharpHardness
      (value (positiveTwoStateMatrix
        (a * a + b * b) (b * (a + c)) (b * b + c * c)))
      (value (positiveTwoStateMatrix a b c)) where
  queries source := [seriesSquareCode source]
  recover _ answers := answers[0]?.getD 0
  correct source := by
    simpa using seriesSquareCode_value_positiveTwoState a b c source
  queryProgram := seriesSquareSingletonQueryProgram
  recoveryProgram := seriesSquareSingletonRecoveryProgram
  queryProgram_run source :=
    seriesSquareSingletonQueryProgram_run source
  recoveryProgram_run input := by
    rcases input with ⟨source, answers⟩
    exact seriesSquareSingletonRecoveryProgram_run source answers

/-- Sharp hardness in the standard-TM2 nonadaptive finite-query
model for this fixed symmetric natural two-state matrix. -/
def OneZeroTwoStateStructuredSharpPHard
    (a b c : ℕ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery
      bitstringEncoding bitEncoding N_graphMatrixOneZeroTwoStateSharpHardness N_graphMatrixOneZeroTwoStateSharpHardness
      problem.count (value (positiveTwoStateMatrix a b c)))

/-- One zero diagonal and positive off-diagonal entry suffice for
sharp hardness, regardless of which diagonal vanishes. -/
theorem one_zero_two_state_structured_sharp_p_hard
    (a b c : ℕ) (hb : 0 < b)
    (hzero : (a = 0 ∧ 0 < c) ∨ (c = 0 ∧ 0 < a)) :
    OneZeroTwoStateStructuredSharpPHard a b c := by
  obtain ⟨ha', hb', hc', hrank'⟩ :=
    oneZeroTwoStateSquare_rankData a b c hb hzero
  intro problem
  obtain ⟨initial⟩ := positive_two_state_structured_sharp_p_hard
    (a * a + b * b) (b * (a + c)) (b * b + c * c)
    ha' hb' hc' hrank' problem
  exact ⟨(positiveSquareToOriginalStructuredFiniteQuery
    a b c).comp initial⟩

end SymPlGH.Problem.GraphMatrix
