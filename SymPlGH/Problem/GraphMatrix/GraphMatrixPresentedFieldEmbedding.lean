module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomFieldMap
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed graph-matrix coefficient embedding

The same public graph word evaluates a matrix over a smaller presented
number field and its entrywise image in a larger presented field. A
fixed rational-linear left inverse recovers every answer in the smaller
field from the larger answer with a standard polynomial-time TM2.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- One unchanged graph query followed by the fixed-field linear
retraction reduces evaluation over the source presentation to
evaluation of its mapped matrix over the target presentation. -/
noncomputable def presentedFieldEmbeddingStructuredFiniteQuery
    {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (M : Fin d → Fin d → P.K) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding Q.bitEncoding
      (value M)
      (value (fun i j => embedding (M i j))) :=
  ({ transformProgram := Program.identity bitEncoding
     recoverProgram :=
       (rationalLinearProgram Q P
         (fieldEmbeddingRetraction P Q embedding)).comp
           (projectSecond bitEncoding Q.bitEncoding)
     correct := by
       intro code
       change fieldEmbeddingRetraction P Q embedding
         (value (fun i j => embedding (M i j)) code) = value M code
       have hmap : value (fun i j => embedding (M i j)) code =
           embedding (value M code) := by
         simpa using
           value_map embedding.toRingHom M code
       rw [hmap]
       exact fieldEmbeddingRetraction_apply P Q embedding (value M code) } :
    ProgramRecovery bitEncoding bitEncoding
      P.bitEncoding Q.bitEncoding
      (value M) (value (fun i j => embedding (M i j))))
    |>.toStructuredFiniteQuery 0

/-- The same graph over the larger field can query the original
presented matrix and map its exact answer forward by the fixed
rational-linear embedding program. -/
noncomputable def presentedFieldEmbeddingReverseStructuredFiniteQuery
    {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (M : Fin d → Fin d → P.K) :
    StructuredFiniteQuery bitEncoding bitEncoding
      Q.bitEncoding P.bitEncoding
      (value (fun i j => embedding (M i j)))
      (value M) :=
  ({ transformProgram := Program.identity bitEncoding
     recoverProgram :=
       (rationalLinearProgram P Q embedding.toLinearMap).comp
           (projectSecond bitEncoding P.bitEncoding)
     correct := by
       intro code
       change embedding (value M code) =
         value (fun i j => embedding (M i j)) code
       simpa using (value_map embedding.toRingHom M code).symm } :
    ProgramRecovery bitEncoding bitEncoding
      Q.bitEncoding P.bitEncoding
      (value (fun i j => embedding (M i j))) (value M))
    |>.toStructuredFiniteQuery 0

/-- The reverse finite query asks only for the code itself. -/
@[simp] theorem presentedFieldEmbeddingReverseStructuredFiniteQuery_queries
    {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (M : Fin d → Fin d → P.K)
    (code : Code) :
    (presentedFieldEmbeddingReverseStructuredFiniteQuery
      P Q embedding M).queries code = [code] :=
  rfl

end SymPlGH.Problem.GraphMatrix
