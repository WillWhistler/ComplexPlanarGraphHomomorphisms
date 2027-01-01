module

public import SymPlGH.Problem.ConjugateClosedExtension
public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Adaptive hardness and conjugation-closed coefficient extensions

The query graph is unchanged in each direction. The exact answer in the
larger field is the coefficient inclusion of the original answer. A fixed
rational-linear retraction recovers original answers from the larger field.
The guarded adaptive compiler charges the answer conversions on every
oracle transcript.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {q : ℕ} (P : Presentation q)

private noncomputable def forwardAnswerProgram :
    Program P.field.K P.conjugateExtension.field.K
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding
        P.conjugateExtension.field.planarHomBasis).toFinEncoding :=
  Program.ofPolytime _ _ P.field.conjugateExtensionMap (by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding P.field.planarHomBasis).encode
      (numberFieldEncoding
        P.conjugateExtension.field.planarHomBasis).encode
      P.field.conjugateExtensionMap)
    exact P.field.conjugateExtensionMap_fp)

private noncomputable def reverseAnswerProgram
    (ret : P.conjugateExtension.field.K →ₗ[ℚ] P.field.K)
    (hret : FP
      (numberFieldEncoding
        P.conjugateExtension.field.planarHomBasis)
      (numberFieldEncoding P.field.planarHomBasis) ret) :
    Program P.conjugateExtension.field.K P.field.K
      (numberFieldEncoding
        P.conjugateExtension.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding :=
  Program.ofPolytime _ _ ret (by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding
        P.conjugateExtension.field.planarHomBasis).encode
      (numberFieldEncoding P.field.planarHomBasis).encode ret)
    exact hret)

end SymPlGH.GHStatement
