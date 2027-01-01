module

public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# The phase data of a record

See Section 15.

The entry of the record at a shaped labelled expression vanishes unless the gate `k = 1 ∧ g' g = 1`
holds (`ShapedInput.gate`, `recordOf_shaped`); otherwise it is the coefficient of Lemma 15.24 at the two
trees, computed from the overlap `ψ_Q^* ψ_P` of two block-spinor products by the program
`Phase.PhaseProgram`.

* `ShapedInput`: a tree state without grows, a cap system on the same word, and labels.
* `PhaseRecipe R laws`: the fixed data of that computation: an overfield `L′` of the record field, the
  site alphabet and spinor list of Theorem 15.22 with an actual collection, and the raw product pair
  `overlapInput` of each input, valid for the spinor list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair OverlapValid
  ActualCollection)
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-- **A shaped labelled record input** (Section 15): a tree state without grows and a cap system on
one word, with the root label and the labels of the two parts. -/
structure ShapedInput (R : RecordDatum L) where
  word : List (Fin R.letters)
  tree : Expr R.signature [] word
  caps : Expr R.signature word []
  isTree : Bend.IsFlatTreeState tree
  isCaps : IsCapSystem caps
  rootLabel : R.Perms
  treeLabels : Expr.Labels R.Perms R.readerCount tree
  capLabels : Expr.Labels R.Perms R.readerCount caps

namespace ShapedInput

variable {R : RecordDatum L} (x : ShapedInput R)

/-- The closed expression. -/
def expr : Expr R.signature [] [] := Expr.comp x.tree x.caps

/-- Its labels. -/
def labels : Expr.Labels R.Perms R.readerCount x.expr := (x.rootLabel, x.treeLabels, x.capLabels)

/-- **The gate** (Lemma 13.27 rule 1 at the root): `k = 1` and `g' g = 1`. -/
def gate : Prop :=
  x.rootLabel = 1 ∧ R.topLabel x.caps x.capLabels * R.topLabel x.tree x.treeLabels = 1

/-- The size of an input: the length of its token word. -/
def size : ℕ := x.expr.tokens.length

end ShapedInput

/-- **The phase data of a record** (Section 15): an overfield `L′` with an embedding of the
record field, the fixed site alphabet and spinor list of Theorem 15.22 with an actual collection, the raw
product pair of the two block-spinor products the realization condition of each input, the letter of
the datum under each
site, and a domain of shaped inputs, the word of sites of the pair of each input of the domain lying over
the word of the input. The domain is every input unless it is restricted: at the datum with the wire
letters adjoined (Section 15) it is the image of the inputs of the datum, whose entries (Lemma 15.24)
computes. -/
structure PhaseRecipe (R : RecordDatum L) (laws : R.Laws) where
  L' : ExactFieldPresentation
  ι : L.K →+* L'.K
  conj' : L'.K →+* L'.K
  sites : SiteAlphabet
  spinors : SpinorList L' sites
  collection : ActualCollection L' sites conj'
  spinorsActual : collection.SpinorsActual spinors
  overlapInput : ShapedInput R → RawProductPair sites spinors.size
  overlapValid : ∀ x, OverlapValid spinors (overlapInput x)
  /-- The letter of the datum under each site. -/
  siteLetter : Fin sites.types → Fin R.letters
  /-- The domain: the shaped inputs at which the phase data is read. -/
  dom : ShapedInput R → Prop := fun _ => True
  /-- The word of sites of the pair of an input of the domain lies over the word of the input. -/
  overlap_word : ∀ x, dom x → (overlapInput x).1.map siteLetter = x.word

end SymPlGH.Evaluation.Odd.Record
