module

public import SymPlGH.Core.ExactPivotSampleInsert
public import SymPlGH.Core.Finite.FiniteLinearWordSpan

/-!
# One effective finite-generator feature-basis round

A round applies each supplied generator to every retained genuine
sample word, then runs the exact pivot insertion on the resulting
candidate words. It keeps only words whose feature vectors enlarge
the span. The source words and coordinate enumeration are explicit
lists; no group inverse or closure point is used by the builder.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq F]

/-- All one-letter extensions of retained positive words. -/
def generatorWordCandidates
    (generatorOrder : List A)
    (samples : List (List A)) : List (List A) :=
  samples.flatMap fun word =>
    generatorOrder.map fun generator => generator :: word

end SymPlGH
