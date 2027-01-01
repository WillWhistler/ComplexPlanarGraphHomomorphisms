module

public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Core.GaussianBorderedForcedAuxSupportEquiv
public import SymPlGH.Bridge.Gaussian.GaussianBlockPfaffianEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed auxiliary prefixes of actual bordered vertices

The left-then-right auxiliary suffix uses the sum of the fixed chart
ranks preceding each vertex. Each rank belongs to a physically
framed vertex row; a standard TM2 retains that list and sums only a
prefix for each enumerated vertex. This stage does not print skew
entries or expand a binary auxiliary count.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Prefix sum of a physically framed natural list at a supplied
zero-based vertex index. -/
noncomputable def numericAuxiliaryPrefixProgram :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding (listBitEncoding natBitEncoding)
        natBitEncoding)
      natBitEncoding := by
  let counts := projectFirst
    (listBitEncoding natBitEncoding) natBitEncoding
  let index := projectSecond
    (listBitEncoding natBitEncoding) natBitEncoding
  let cut := (takeFramedList natBitEncoding).comp
    (index.fanout counts)
  exact naturalListSum.comp cut

/-- The prefix program sums the first `index` counts. -/
@[simp] theorem numericAuxiliaryPrefixProgram_run
    (counts : List ℕ) (index : ℕ) :
    numericAuxiliaryPrefixProgram.run (counts, index) =
      (counts.take index).sum := rfl


/-- Enumerate the actual vertex frames to numeric positions. -/
noncomputable def auxiliaryVertexIndicesProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding natBitEncoding)).comp
      (enumerateFramedList natBitEncoding)

/-- The indices program lists the indices of the counts. -/
@[simp] theorem auxiliaryVertexIndicesProgram_run
    (counts : List ℕ) :
    auxiliaryVertexIndicesProgram.run counts =
      List.range counts.length := by
  simp [auxiliaryVertexIndicesProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    Function.comp_def]

/-- All left-then-right vertex auxiliary offsets, including zero for
the first vertex and excluding the current vertex's rank. -/
noncomputable def auxiliaryVertexPrefixRowProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (retainedWordRow numericAuxiliaryPrefixProgram).comp
    ((Program.identity (listBitEncoding natBitEncoding)).fanout
      auxiliaryVertexIndicesProgram)

/-- The prefix row program lists the prefix sums of the counts. -/
@[simp] theorem auxiliaryVertexPrefixRowProgram_run
    (counts : List ℕ) :
    auxiliaryVertexPrefixRowProgram.run counts =
      (List.range counts.length).map fun index =>
        (counts.take index).sum := by
  simp [auxiliaryVertexPrefixRowProgram]

end SymPlGH.Bridge.Gaussian
