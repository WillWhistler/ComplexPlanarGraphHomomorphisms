module

public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentFactorProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentRealization
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Public query equivalence for a degree-weighted block realization

The two bare query directions retain the original plane graph and
multiply or divide by the computed graph scalar. The public compilers
handle symmetric graph homomorphisms on all plane multigraphs, including
isolates and components that are not bipartite.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.DegreeMomentRealization

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    {D : TwinPhaseCompletionData field l r c d} {L R : Type} [Fintype L] [Fintype R]
    {kernel : L → R → field.K} {left : ℕ → L → field.K} {right : ℕ → R → field.K}
    (C : DegreeMomentRealization D kernel left right)

private abbrev AnswerBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

private abbrev BasisBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

private abbrev GraphBits := SymPlGH.GHStatement.publicInputBits.toFinEncoding

end SymPlGH.TwoSorted.DegreeMomentRealization
