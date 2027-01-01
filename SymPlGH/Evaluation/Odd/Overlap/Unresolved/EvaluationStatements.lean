module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CycleTrace

/-!
# The computation of the terminal case: statements

See Theorem 15.22.

* `OverlapProgramOn`: an overlap program on the valid inputs satisfying a predicate.
* `PairEvaluation`: overlap programs on the inputs whose blocks are pair spinors (two sites).
* `LabelledEvaluation`: overlap programs, for a spinor list in terminal form, on the inputs whose
  blocks lie on labelled sites.
* `TerminalFormEvaluation` (Statements.lean) follows from the two by splitting the word into its
  paired and labelled positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- **An overlap program on the valid inputs satisfying a predicate `P`.** -/
structure OverlapProgramOn (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (P : RawProductPair S spinors.size → Prop) where
  program : Program {raw // OverlapValid spinors raw ∧ P raw} L.K
    ((rawProductPairBits S spinors.size).restrict fun raw => OverlapValid spinors raw ∧ P raw)
    L.toValueCodecPresentation.bitEncoding
  correct : ∀ inst, program.run inst = overlapValue spinors conj inst.val

/-- Every block of the input is a block of a spinor on two sites. -/
def PairBlocks (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) : Prop :=
  ∀ β ∈ raw.2.1 ++ raw.2.2, (spinors.sites β.1).length = 2

/-- **The evaluation of products of pair spinors** (Lemma 10.8, the paired list). -/
def PairEvaluation : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K) (spinors : SpinorList L S)
    (par : Fin spinors.size → ZMod 2), ParityTable spinors par →
    Nonempty (OverlapProgramOn spinors conj (PairBlocks spinors))

/-- Every block of the input lies on labelled sites of a terminal form. -/
def LabelledBlocks {L' : ExactFieldPresentation} {S' : SiteAlphabet} {spinors' : SpinorList L' S'}
    (nf : TerminalForm spinors') (raw : RawProductPair S' spinors'.size) : Prop :=
  ∀ β ∈ raw.2.1 ++ raw.2.2, ∀ f ∈ spinors'.sites β.1, nf.paired f = false

/-- **The evaluation of products of labelled spinors** (Lemma 10.8, the remaining list): the coset
quadratic sum. -/
def LabelledEvaluation : Prop :=
  ∀ {L' : ExactFieldPresentation} {S' : SiteAlphabet} (conj' : L'.K →+* L'.K)
    (spinors' : SpinorList L' S'),
    (∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) →
    ∀ nf : TerminalForm spinors', Nonempty (OverlapProgramOn spinors' conj' (LabelledBlocks nf))

/-- **The split of the terminal computation** into paired and labelled positions. -/
def TerminalSplit : Prop := PairEvaluation → LabelledEvaluation → TerminalFormEvaluation

end SymPlGH.Evaluation.Odd.Overlap
