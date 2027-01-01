module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangePrefixEval
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPowerCoefficientReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationResponseSize
public import SymPlGH.Encoding.ListSizeMonotone
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Costed pinned row-filter weighted-value reduction

The repeated-leaf graph is sampled through pinned parallel-edge
queries. The recovery machine interpolates its full polynomial, keeps
the coefficients paid for by the original graph's edge row, and
evaluates that prefix at two. The resulting value is exactly the
pinned graph value with one zero-neighbor count on each old vertex.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev N_graphMatrixExponentLeafPinnedWeightedFiniteQuery := natBitEncoding
abbrev GraphMatrixExponentLeafPinnedWeightedFiniteQuery.NR := listBitEncoding N_graphMatrixExponentLeafPinnedWeightedFiniteQuery
open GraphMatrixExponentLeafPinnedWeightedFiniteQuery
abbrev GraphMatrixExponentLeafPinnedWeightedFiniteQuery.U := unaryNatBitEncoding
noncomputable abbrev Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery (d : ℕ) :=
  pinnedGraphCodeBitEncoding d
noncomputable abbrev I_graphMatrixExponentLeafPinnedWeightedFiniteQuery (d : ℕ) :=
  prodBitEncoding (Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery d) NR

/-- Print the augmented graph's complete pinned interpolation row. -/
noncomputable def pinnedExponentLeafWeightedQueryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d) (List (PinnedGraphCode d))
      (Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery d) (listBitEncoding (Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery d)) :=
  (pinnedExponentQueryRowProgram E).comp
    (exponentLeafPinnedFilterCodeProgram E)

/-- The weighted query program writes the pinned exponent leaf query. -/
@[simp] theorem pinnedExponentLeafWeightedQueryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) :
    (pinnedExponentLeafWeightedQueryProgram E).run source =
      (pinnedExponentQueryRowProgram E).run
        (exponentLeafPinnedFilterCode E source) := by
  simp [pinnedExponentLeafWeightedQueryProgram]

/-- Interpolate and evaluate only the source-paid low-degree prefix. -/
noncomputable def pinnedExponentLeafWeightedRecoveryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d × List ℕ) ℕ (I_graphMatrixExponentLeafPinnedWeightedFiniteQuery d) N_graphMatrixExponentLeafPinnedWeightedFiniteQuery := by
  let source := projectFirst (Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery d) NR
  let answers := projectSecond (Q_graphMatrixExponentLeafPinnedWeightedFiniteQuery d) NR
  let filtered := (exponentLeafPinnedFilterCodeProgram E).comp source
  let graph := (pinnedGraphProjectGraphProgram d).comp filtered
  let nodes := (exponentGraphNodeRowProgram E).comp graph
  let samples := (mapFramedList naturalToRational).comp answers
  let count := (lengthFramedList U).comp
    ((pinnedExponentCopyScheduleProgram E).comp source)
  exact rationalLagrangePrefixEvalProgram.comp
    (count.fanout (nodes.fanout samples))

/-- The weighted recovery program interpolates the answers and evaluates the prefix. -/
@[simp] theorem pinnedExponentLeafWeightedRecoveryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) (answers : List ℕ) :
    (pinnedExponentLeafWeightedRecoveryProgram E).run
      (source, answers) =
      rationalLagrangePrefixEvalProgram.run
        ((edgesOfCode source.val.1).length * exponentTableMax E + 1,
          ((exponentGraphNodeRowProgram E).run
            (exponentLeafPinnedFilterCode E source).val.1,
           answers.map naturalToRational.run)) := by
  simp [pinnedExponentLeafWeightedRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
