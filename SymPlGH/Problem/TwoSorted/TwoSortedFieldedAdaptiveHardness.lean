module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedEmptyFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedOutputSize
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Adaptive hardness for empty-field two-sorted GH

The costed fielded/block queries use the public value codec. Recode
their answers into the fixed rational-coordinate field codec, then
substitute their finite batches into arbitrary structured adaptive
source reductions. The fielded answer-size theorem pays for the
forward substitution; the GH answer-size theorem pays for its inverse.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.GHStatement
open SymPlGH
open SymPlGH.Reduction.Exact

private abbrev FieldBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
