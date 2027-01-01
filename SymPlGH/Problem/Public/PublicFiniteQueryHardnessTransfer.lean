module

public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.Finite.FiniteBatchHardness

/-!
# Public GH hardness transfer through a costed finite query

The outer challenge reduction may be adaptive. Each of its child GH
queries is replaced by the finite batch certified by the supplied
structured reduction. Both public answer fields retain their fixed
rational-coordinate encodings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact

/-- A source public GH problem that reduces by a costed finite query to
a target public GH problem transfers its adaptive hardness branch. -/
theorem isTuringHard_of_publicFiniteQuery
    {sourceColours targetColours : ℕ}
    (source : Presentation sourceColours)
    (target : Presentation targetColours)
    (reduction : StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (value source) (value target))
    (hard : IsTuringHard source) :
    IsTuringHard target := by
  apply (isTuringHard_iff_structuredGHAdaptive target).mpr
  intro problem
  obtain ⟨outer⟩ :=
    ((isTuringHard_iff_structuredGHAdaptive source).mp hard) problem
  exact ⟨outer.compOfOracleOutputSize reduction ([] : List Bool)
    (ghFieldValue_polynomialOutputSize target)⟩

/-- If the target is not hard, no public GH source with a certified
finite-query reduction to it is hard. -/
theorem notTuringHard_of_publicFiniteQuery
    {sourceColours targetColours : ℕ}
    (source : Presentation sourceColours)
    (target : Presentation targetColours)
    (reduction : StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (value source) (value target))
    (notHard : ¬ IsTuringHard target) :
    ¬ IsTuringHard source :=
  fun hard => notHard (isTuringHard_of_publicFiniteQuery source target reduction hard)

end SymPlGH.GHStatement
