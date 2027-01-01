module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentedFieldEmbedding
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Adaptive graph hardness across presented field embeddings

The graph word is unchanged when a fixed exact matrix is embedded in
a larger presented number field. Both coefficient conversions have
costed one-query programs, so adaptive hardness transfers in either
direction using the appropriate output-size bound.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Hardness over the smaller field transfers to its embedded matrix
over the larger field. -/
theorem graphMatrixStructuredTuringHard_of_embeddedSource
    {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (M : Matrix (Fin d) (Fin d) P.K)
    (hsource : GraphMatrixStructuredTuringHard P M) :
    GraphMatrixStructuredTuringHard Q
      (fun i j => embedding (M i j)) := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize
    (presentedFieldEmbeddingStructuredFiniteQuery
      P Q embedding M) []
    (graphMatrixValue_polynomialOutputSize Q
      (fun i j => embedding (M i j)))⟩

/-- Hardness of an embedded matrix transfers back to the original
presented matrix; the exact oracle answer is mapped forward by the
fixed rational-linear embedding program. -/
theorem graphMatrixStructuredTuringHard_of_embeddedTarget
    {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (M : Matrix (Fin d) (Fin d) P.K)
    (hsource : GraphMatrixStructuredTuringHard Q
      (fun i j => embedding (M i j))) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize
    (presentedFieldEmbeddingReverseStructuredFiniteQuery
      P Q embedding M) []
    (graphMatrixValue_polynomialOutputSize P M)⟩

end SymPlGH.Problem.GraphMatrix
