module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafRegroupFace
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups

/-!
# The cups of the removed crossings on the content of a face (proof of Lemma 14.23, `Boxes`)

On a box regrouped along the entries of the contour of a closed tree with its removed crossings taken out (one item
for each entry, the duals read backwards), the cups of the removed crossings, placed as the removed crossings are
peeled off (`Peel`), each fall at the boundary of the items after its far side; placed on the content of a face they
keep the invariants of the expressions and forms, and the content then reads the duals of the strings of the whole
contour, backwards, one entry each (`Record.GState.peelCups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The duals of the strings of the entries of a list of items with entries, read backwards, one word each. -/
def dualWords (ws : WordProgram) (L : List (RItem × (ℕ × Bool))) : List Word :=
  (L.map Prod.snd).reverse.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)

theorem dualWords_append (ws : WordProgram) (A B : List (RItem × (ℕ × Bool))) :
    dualWords ws (A ++ B) = dualWords ws B ++ dualWords ws A := by
  simp [dualWords, List.map_append, List.reverse_append]

theorem dualWords_sum (ws : WordProgram) (nm : Naming) (B : List (RItem × (ℕ × Bool))) (hal : ZAligned B) :
    ((dualWords ws B).map List.length).sum = (readingLegs ws nm (B.map Prod.fst)).length := by
  rw [length_readingLegs_aligned ws nm B hal]
  simp [dualWords, itemsString, List.length_flatMap, List.map_reverse, List.sum_reverse, length_dualWord',
    Function.comp_def]

end SymPlGH.Paper.Section14Record
