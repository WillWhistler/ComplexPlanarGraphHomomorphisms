module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedFilterProgram
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPowerCoefficientReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationResponseSize
public import SymPlGH.Encoding.ListSizeMonotone
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose

/-!
# Costed pinned coefficient oracle for the repeated-leaf row filter

The source-paid writer adds one repeated-edge leaf per graph vertex
and retains every singleton pin on an old vertex. Pinned parallel-edge
queries recover each coefficient of the resulting polynomial. In the
old degree range, this is exactly the pinned zero-neighbor weighted
coefficient. The oracle remains a pinned graph-matrix oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev GraphMatrixExponentLeafPinnedFiniteQuery.N := natBitEncoding
open GraphMatrixExponentLeafPinnedFiniteQuery
private abbrev NR := listBitEncoding N
noncomputable abbrev GraphMatrixExponentLeafPinnedFiniteQuery.A (d : ℕ) :=
  prodBitEncoding (pinnedGraphCodeBitEncoding d) N

/-- Transform the pinned graph and retain the requested binary
coefficient index. -/
noncomputable def pinnedExponentLeafCoefficientInputProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d × ℕ) (PinnedGraphCode d × ℕ)
      (A d) (A d) :=
  ((exponentLeafPinnedFilterCodeProgram E).comp
    (projectFirst (pinnedGraphCodeBitEncoding d) N)).fanout
      (projectSecond (pinnedGraphCodeBitEncoding d) N)

/-- The coefficient input program pairs the filtered pinned code with the degree. -/
@[simp] theorem pinnedExponentLeafCoefficientInputProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) (degree : ℕ) :
    (pinnedExponentLeafCoefficientInputProgram E).run
      (source, degree) =
        (exponentLeafPinnedFilterCode E source, degree) := by
  simp [pinnedExponentLeafCoefficientInputProgram]

end SymPlGH.Problem.GraphMatrix
