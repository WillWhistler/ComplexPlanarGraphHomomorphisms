module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixScalarWeight
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetSourceNodesProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed graph-matrix answer scaling

A fixed exact-field scalar raised to the source graph's physical edge
count converts one matrix answer to the answer for the uniformly
scaled matrix. The framed row program retains query order and uses a
zero default when an answer is missing.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ} (P : Presentation d)

/-- Scale one exact graph-matrix answer by a fixed scalar for every
edge occurrence in the corresponding checked public query. -/
noncomputable def scaleGraphMatrixAnswerProgram (scalar : P.K) :
    Program (Code × P.K) P.K
      (prodBitEncoding bitEncoding P.bitEncoding)
      P.bitEncoding := by
  let I := prodBitEncoding bitEncoding P.bitEncoding
  let query : Program (Code × P.K) Code I bitEncoding :=
    projectFirst bitEncoding P.bitEncoding
  let answer : Program (Code × P.K) P.K I P.bitEncoding :=
    projectSecond bitEncoding P.bitEncoding
  let count := independentSetSourceEdgeCountProgram.comp query
  let markers := unaryMarkers.comp count
  let scalarValue : Program (Code × P.K) P.K I P.bitEncoding :=
    constant I P.bitEncoding scalar
  let power := P.fieldPowerMarkersProgram.comp
    (scalarValue.fanout markers)
  exact P.multiplicationProgram.comp (power.fanout answer)

/-- The scaling program multiplies the answer by the scalar raised to the number of constraints. -/
@[simp] theorem scaleGraphMatrixAnswerProgram_run
    (scalar : P.K) (query : Code) (answer : P.K) :
    (scaleGraphMatrixAnswerProgram P scalar).run (query, answer) =
      scalar ^ query.val.constraints.length * answer := by
  simp [scaleGraphMatrixAnswerProgram, unaryMarkers]

/-- The program computes the uniformly scaled matrix value from
the original matrix oracle response on the same public query. -/
theorem scaleGraphMatrixAnswerProgram_correct
    (M : Fin d → Fin d → P.K)
    (scalar : P.K) (query : Code) :
    (scaleGraphMatrixAnswerProgram P scalar).run
      (query, value M query) =
        value (fun i j => scalar * M i j) query := by
  rw [scaleGraphMatrixAnswerProgram_run]
  exact (value_matrix_scalar_mul M scalar query).symm

/-- A single unchanged public graph query, followed by the costed
edge-count power correction, reduces the scaled matrix to the
original matrix. -/
noncomputable def scaledGraphMatrixStructuredFiniteQuery
    (M : Fin d → Fin d → P.K) (scalar : P.K) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (value (fun i j => scalar * M i j)) (value M) :=
  ({ transformProgram := Program.identity bitEncoding
     recoverProgram := scaleGraphMatrixAnswerProgram P scalar
     correct := by
       intro query
       simpa using scaleGraphMatrixAnswerProgram_correct
         P M scalar query } :
    ProgramRecovery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (value (fun i j => scalar * M i j)) (value M))
    |>.toStructuredFiniteQuery 0

/-- Sharp hardness transfers from a uniformly scaled matrix to its
unscaled matrix, with exact field powers paid for by source edges. -/
theorem graphMatrixStructuredSharpPComplete_of_scaled
    (M : Fin d → Fin d → P.K) (scalar : P.K)
    (hscaled : GraphMatrixStructuredSharpPComplete P
      (fun i j => scalar * M i j)) :
    GraphMatrixStructuredSharpPComplete P M := by
  intro problem
  obtain ⟨initial⟩ := hscaled problem
  exact ⟨(scaledGraphMatrixStructuredFiniteQuery P M scalar).comp initial⟩

end SymPlGH.Problem.GraphMatrix
