module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness

/-! Bare two-sorted evaluation and symmetric-block planar GH share
costed reductions under the fixed rational-coordinate answer encoding. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH SymPlGH.Complexity SymPlGH.Reduction.Exact

variable {l r : ℕ} (P : Presentation l r)

abbrev TwoSortedBareHardness.FieldBits := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
open TwoSortedBareHardness

/-- Exact reductions from a sorted graph to the associated symmetric-block
oracle, with the fixed number-field basis used on both sides. -/
def bareToPublicBlockFieldFiniteQuery :
    StructuredFiniteQuery publicInputBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (FieldBits P) (FieldBits P) (bareValue P)
      (value P.symmetricBlockPresentation) :=
  (publicBlockForwardFiniteQuery P).recodeValues
    (ghPublicAnswerReader P.field)
    (ghFieldAnswerToPublic P.field)
    (ghPublicAnswerReader_run P.field)
    (ghFieldAnswerToPublic_run P.field)

/-- Exact reduction from every public plane multigraph to its sorted
block queries, in the same rational-coordinate answer encoding. -/
def publicBlockToBareFieldFiniteQuery :
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      publicInputBits (FieldBits P) (FieldBits P)
      (value P.symmetricBlockPresentation) (bareValue P) :=
  (publicBlockReverseFiniteQuery P).recodeValues
    (ghPublicAnswerReader P.field)
    (ghFieldAnswerToPublic P.field)
    (ghPublicAnswerReader_run P.field)
    (ghFieldAnswerToPublic_run P.field)

/-- Empty mark rows give the same answer and have polynomial encoded length. -/
theorem bareValue_polynomialOutputSize :
    PolynomialOutputSize publicInputBits (FieldBits P) (bareValue P) := by
  have bound := (fieldedValue_polynomialOutputSize P).comp
    (noFieldsInputProgram P).outputSize
  have same : fieldedValue P ∘ (noFieldsInputProgram P).run = bareValue P := by
    funext input
    rw [Function.comp_apply, noFieldsInputProgram_run, fieldedValue_noFields_eq_bareValue]
  exact same ▸ bound

/-- Adaptive hardness of the bare two-sorted value on its public graph word. -/
def IsBareStructuredHard : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits natBitEncoding (FieldBits P)
      problem.count (bareValue P))

/-- Adaptive hardness transfers in both directions of the block comparison. -/
theorem publicBlock_isTuringHard_iff_bareStructuredHard :
    IsTuringHard P.symmetricBlockPresentation ↔ IsBareStructuredHard P := by
  rw [isTuringHard_iff_structuredGHAdaptive]
  constructor
  · intro hard problem
    obtain ⟨outer⟩ := hard problem
    exact ⟨outer.compOfOracleOutputSize (publicBlockToBareFieldFiniteQuery P)
      ([] : List Bool) (bareValue_polynomialOutputSize P)⟩
  · intro hard problem
    obtain ⟨outer⟩ := hard problem
    exact ⟨outer.compOfOracleOutputSize (bareToPublicBlockFieldFiniteQuery P)
      ([] : List Bool) (ghFieldValue_polynomialOutputSize P.symmetricBlockPresentation)⟩

end SymPlGH.TwoSorted
