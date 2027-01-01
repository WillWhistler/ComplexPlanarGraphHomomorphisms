module

public import SymPlGH.Problem.TwoSorted.TwoSortedEmptyFieldWriter
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed empty-field two-sorted block comparison

When both fixed unary palettes are empty, the fielded syntax carries
only empty mark rows. Its graph extractor and empty-row writer are
physical standard-TM2 programs. They give one-query reductions in both
directions between the official fielded problem and the bare block
problem, then compose with the checked bare/symmetric-block compilers.
The field, answer encoding, loops, parallel edges and isolates are
preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

private abbrev ValueBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.TwoSorted
