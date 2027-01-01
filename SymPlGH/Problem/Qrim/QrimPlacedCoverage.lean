module

public import SymPlGH.Problem.Qrim.QrimMeasuredWireValue
public import SymPlGH.Problem.TaggedQrimMixedValue
public import PlanarHom.PottsComponentCode

/-!
# The actual row contours cover the original connected component

The same measured words used by the compiler supply the column list
for the tagged palette. Every row component in a connected input
with a column has an original anchor for its private-width sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PlaneDrawing
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {returns : Finset E} {column : V → Bool}

/-- A row component in a connected graph containing a column has a
literal column contact. This also handles single-site row components. -/
theorem QrimCoverage.exists_contact_in_connected_row [Fintype E] (rim : QrimCoverage G returns column)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (root : V) (atColumn : column root = true) (c : QrimRowComponent G returns column) :
    ∃ p : {v // column v = true}, p ∈ rim.contacts c.val := by
  let contact (v : V) : Bool :=
    if column v then true else !(rim.contacts (Quotient.mk _ v)).isEmpty
  have seen {word : List {v // column v = true}} {p : {v // column v = true}} (has : p ∈ word) :
      !word.isEmpty = true := by
    cases word with
    | nil => simp at has
    | cons head tail => rfl
  have along : G.EdgeConstant Finset.univ contact := by
    intro e _
    by_cases used : e ∈ returns
    · have names : Quotient.mk (G.componentSetoid returns) (G.src e) = Quotient.mk _ (G.dst e) :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,used,rfl,rfl⟩)
      obtain ⟨left,right⟩ := rim.returnRows e used
      simp [contact,left,right,names]
    · rcases rim.crossContacts e used with ⟨right,left,there⟩ | ⟨left,right,there⟩
      · simpa [contact,left,right] using seen there
      · simpa [contact,left,right] using (seen there).symm
  obtain ⟨r,atRow,rName⟩ := c.property
  have exact := G.edgeConstant_respects Finset.univ contact along (connected r root)
  have nonempty : !(rim.contacts c.val).isEmpty = true := by
    simpa [contact,atRow,atColumn,rName] using exact
  cases word : rim.contacts c.val with
  | nil => simp [word] at nonempty
  | cons p tail => exact ⟨p,List.mem_cons_self ..⟩

/-- In a valid mixed code with connected support, any two vertices lie in the same component. -/
theorem connectedMixedCode_componentSetoid (g : MixedCode) {b u : ℕ} (valid : g.Valid b u)
    (connected : (GraphComponentCode.support g).Connected) (v w : Fin g.vertices) :
    (g.toMultiGraph valid).componentSetoid Finset.univ v w :=
  (GraphComponentCode.componentSetoid_univ_iff_reach g valid v w).mpr
    ((GraphComponentCode.support_reachable_iff g valid v w).mp (connected v w))

namespace QrimPlacedRows

variable {D : PlaneDrawing G} {A : ExactRibbonAtlas D} (C : QrimPlacedRows A returns column)

def placedColumnContacts (c : G.Components returns) : List C.Column :=
  if row : ∃ r : V, column r = false ∧ Quotient.mk (G.componentSetoid returns) r = c
  then qrimColumnContacts G column (C.row ⟨c,row⟩).contour.word
  else []

theorem placedColumnContacts_covers (d : Dart E)
    (spoke : d.1 ∉ returns) (row : column (G.dartPair d).1 = false) (atColumn : column (G.dartPair d).2 = true) :
    ⟨(G.dartPair d).2,atColumn⟩ ∈ C.placedColumnContacts (Quotient.mk _ (G.dartPair d).1) := by
  let comp : QrimRowComponent G returns column := ⟨Quotient.mk _ (G.dartPair d).1,_,row,rfl⟩
  let contour := (C.row comp).contour
  have visible : d ∈ contour.word := (contour.wordRead d).mpr
    ⟨(contour.vertexRead _).mpr rfl,fun onTree => spoke (contour.edgeRead _ onTree)⟩
  rw [placedColumnContacts,dite_eq_left comp.property]
  exact List.mem_filterMap.mpr ⟨d,visible,dite_eq_left atColumn⟩

/-- Extract the tagged-language coverage from the very contours
whose caps, gates and flanks are already indexed by the query. -/
def placedCoverage : QrimCoverage G returns column where
  contacts := C.placedColumnContacts
  returnRows := C.rowEdge
  crossContacts e cross := by
    rcases C.crossEdge e cross with ⟨left,right⟩ | ⟨left,right⟩
    · exact Or.inl ⟨right,left,C.placedColumnContacts_covers (e,true) cross left right⟩
    · exact Or.inr ⟨left,right,C.placedColumnContacts_covers (e,false) cross right left⟩

/-- The coverage at a row column reads the row contour contacts. -/
theorem placedCoverage_atRow (c : QrimRowComponent G returns column) :
    (C.placedCoverage).contacts c.val = qrimColumnContacts G column (C.row c).contour.word := by
  exact dite_eq_left c.property

/-- The coverage is empty off the rows. -/
theorem placedCoverage_atOther (c : G.Components returns)
    (absent : ¬ ∃ r : V, column r = false ∧ Quotient.mk (G.componentSetoid returns) r = c) :
    (C.placedCoverage).contacts c = [] :=
  dite_eq_right absent

/-- Every row contour has a column contact. -/
theorem exists_originalColumnContact [Fintype E] (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (root : V) (atColumn : column root = true) (c : QrimRowComponent G returns column) :
    ∃ p : C.Column, p ∈ qrimColumnContacts G column (C.row c).contour.word := by
  rw [← C.placedCoverage_atRow c]
  exact C.placedCoverage.exists_contact_in_connected_row connected root atColumn c

end QrimPlacedRows

end SymPlGH.TwoSorted
