module

public import SymPlGH.Even.Direct.RecordDecoReplay
public import SymPlGH.Even.Direct.PassageTable

/-!
# Labels of the words inside owner recipes

Lemmas 14.23 and 14.34 (continuations through junctions, passages, transports and strips) and Lemma 14.34. The
wiring record lists events on ribbons only. A word inside the recipe of an owner (an identity, a cup or
cap of a word, a list-1 coupon between words, a port of a completed leaf) carries letters that continue
letters of the ports of the owner. Its labelled word is therefore given by a source: intervals of
ribbons, each read forwards or as its genuine dual, and fresh letters starting strands inside the
owner (`RecipeSegment`, `RecipeSource`, `sourceWord`). `RecipeLabels`
records, for a source assignment, an extension of the replay's program with an address for every
recipe word whose labelled word is that of its source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- A segment of the source of a recipe word: an interval of a ribbon read forwards (`dual = false`)
or as its genuine dual, or one letter with its label, for a letter starting a strand inside the owner. -/
inductive RecipeSegment where
  | slice (iv : WiringInterval) (dual : Bool)
  | fresh (t : Letter × (ℕ × ℕ))

/-- The source of a recipe word: a list of segments. -/
abbrev RecipeSource := List RecipeSegment

/-- The labelled word of a segment. -/
def segmentWord (L : ℕ → LabelledWord) : RecipeSegment → LabelledWord
  | .slice iv d => if d then (sliceOf L iv).reverse.map dualLabelled else sliceOf L iv
  | .fresh t => [t]

/-- The labelled word of a source. -/
def sourceWord (L : ℕ → LabelledWord) (src : RecipeSource) : LabelledWord :=
  src.flatMap (segmentWord L)

/-- **Labelled recipe words** (Section 14): an extension of the replay's program with an address for every
recipe word, whose labelled word is that of its source in the replay of the record. -/
structure RecipeLabels {entrance p : MacroState} (D : DecoReplay entrance p) (source : ℕ → RecipeSource) where
  program : DecoProgram
  extends_replay : ∃ extra, program = D.program ++ extra
  recipeAddr : ℕ → ℕ
  labels : ∀ w, (program.word (recipeAddr w)).map DecoLetter.erase =
    sourceWord (replayRecord (entranceLabel (entranceWords entrance)) p.wiring) (source w)

end SymPlGH.Record.Direct
