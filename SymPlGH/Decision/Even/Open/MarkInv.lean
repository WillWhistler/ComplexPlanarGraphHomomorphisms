module

public import SymPlGH.Decision.Even.Open.StatePieces

/-!
# The marks of the outer region

Theorem 42.1 (a detached marked tree is retained, and at the end only one or two marked trees remain; a marked
tree is read from its first mark), with Section 14 (the outer region has the two readings from the
marks). Two properties of the marks, kept by every move, give the shape of the end:

* `OState.MarksOnce`: the outer reading holds each of the two marks once, and no other name;
* `OState.RootsFirst`: a tree piece rooted at the second mark has no leaves, so a detached tree holding both marks is
  rooted at the first.

A move that keeps the names of the outer reading keeps `MarksOnce` (`OState.MarksOnce.of_rights`); in particular a
move that keeps the outer reading, or inserts or deletes legs in it, does (`OState.MarksOnce.of_eq`,
`OState.MarksOnce.of_legs`). A move that keeps the tree pieces, or only drops some, keeps `RootsFirst`
(`OState.RootsFirst.of_subset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

namespace OState

/-- **The outer reading holds each mark once**, and no other name. -/
def MarksOnce (st : OState D) : Prop := (itemRights st.frame.outerReading).Perm [markOne, markTwo]

/-- **A tree piece rooted at the second mark has no leaves.** -/
def RootsFirst (st : OState D) : Prop := ∀ t : CTree, Piece.tree markTwo t ∈ st.pieces → t.leaves = []

/-- A move keeping the names of the outer reading keeps `MarksOnce`. -/
theorem MarksOnce.of_rights {st : OState D} {st' : OState E} (h : st.MarksOnce)
    (e : itemRights st'.frame.outerReading = itemRights st.frame.outerReading) : st'.MarksOnce := by
  unfold MarksOnce
  rw [e]
  exact h

/-- A move keeping the outer reading keeps `MarksOnce`. -/
theorem MarksOnce.of_eq {st : OState D} {st' : OState E} (h : st.MarksOnce)
    (e : st'.frame.outerReading = st.frame.outerReading) : st'.MarksOnce :=
  h.of_rights (by rw [e])

/-- A move replacing legs of the outer reading by other legs keeps `MarksOnce`. -/
theorem MarksOnce.of_legs {st : OState D} {st' : OState E} (h : st.MarksOnce) {A B : List Item} {x y : List ℕ}
    (e : st.frame.outerReading = A ++ x.map Sum.inl ++ B) (e' : st'.frame.outerReading = A ++ y.map Sum.inl ++ B) :
    st'.MarksOnce :=
  h.of_rights (by simp only [e, e', itemRights_append, itemRights_map_inl])

/-- A move whose tree pieces are tree pieces of the state keeps `RootsFirst`. -/
theorem RootsFirst.of_subset {st : OState D} {st' : OState E} (h : st.RootsFirst)
    (sub : ∀ t : CTree, Piece.tree markTwo t ∈ st'.pieces → Piece.tree markTwo t ∈ st.pieces) : st'.RootsFirst :=
  fun t ht => h t (sub t ht)

/-- A move whose outer region has no tree piece has `RootsFirst`. -/
theorem RootsFirst.of_faces {st : OState D} (h : ∀ P ∈ st.pieces, ∃ ds, P = Piece.face ds) : st.RootsFirst := by
  intro t ht
  obtain ⟨ds, e⟩ := h _ ht
  cases e

end OState

end SymPlGH.Decision.Even.Open
