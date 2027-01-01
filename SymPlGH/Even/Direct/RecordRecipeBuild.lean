module

public import SymPlGH.Even.Direct.RecordForwardReplay
public import SymPlGH.Even.Direct.RecordRecipeLabels

/-!
# Recipe words on the replay's program

See Section 2. The labelled word of a recipe word is given by its source:
slices of ribbons, each forwards or dual, and fresh letters. On the replay's program a source is one fresh node per
segment (two for a dual slice) and one concatenation (`sourceD`); a finite list of recipe words gives the labelled recipe
words over the forward replay (`recipeLabels`), every other recipe word with the empty source being
read at the empty node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- Append one segment of a source to the word at an address. -/
def segmentD (st : ReplayState) (acc : DecoProgram × ℕ) : RecipeSegment → DecoProgram × ℕ
  | .slice iv d =>
      let sl := sliceD (acc.1,st.2) iv
      let pc := if d then DecoProgram.push sl.1 (.dual sl.2) else sl
      DecoProgram.push pc.1 (.cat acc.2 pc.2)
  | .fresh t =>
      let lt := DecoProgram.push acc.1 (.letter t)
      DecoProgram.push lt.1 (.cat acc.2 lt.2)

/-- The word of a source appended to the word at an address. -/
def sourceD (st : ReplayState) (acc : DecoProgram × ℕ) (src : RecipeSource) : DecoProgram × ℕ :=
  src.foldl (segmentD st) acc

/-- The invariant of `recipesD`: the words of the listed recipe words are their source words, the others
are empty. -/
structure RecipesInv (st : ReplayState) (source : ℕ → RecipeSource) (done : List ℕ)
    (r : DecoProgram × (ℕ → ℕ)) : Prop where
  ext : Ext st.1 r.1
  lt : ∀ w, r.2 w < r.1.length
  word : ∀ w, (r.1.word (r.2 w)).map DecoLetter.erase = if w ∈ done then sourceWord st.words (source w) else []

end SymPlGH.Record.Direct
