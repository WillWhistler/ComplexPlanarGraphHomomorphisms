module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The strip value of the typed oracle

Lemma 14.37. At a strip node of `k` letters the
typed oracle splits the table at the letter midpoint: its value is the two runs of the node, each followed by the empty
word (`stripVal`); at an empty node it is the empty word, then the two runs and the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L}

/-- **The strip value of the typed oracle at a strip node of `k` letters** (the table split at the letter midpoint): the
two runs of the node, each followed by the empty word; at an empty node the empty word, then the two runs and the empty
word. -/
def stripVal (k j : ℕ) (g : RT.Perms) (bb : Bool) (j' : ℕ) (g' : RT.Perms) (bb' : Bool) : DecoSel RT RT.Perms :=
  if k = 0 then .cat (.lit []) (.cat (.ref j g bb) (.cat (.ref j' g' bb') (.lit [])))
  else .cat (.cat (.ref j g bb) (.lit [])) (.cat (.ref j' g' bb') (.lit []))

end SymPlGH.Record.Direct
