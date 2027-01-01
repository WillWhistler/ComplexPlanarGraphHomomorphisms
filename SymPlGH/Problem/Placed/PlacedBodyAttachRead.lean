module

public import SymPlGH.Problem.Placed.PlacedBodyContraction

/-!
# Read an original one-edge tree attachment

The old selection keeps its original addresses. The attachment
closes one edge, adds one named owner and exposes that owner's
other ports without identifying any of them with an old port.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlacedBodyCoordinates

open Set Kasteleyn
open scoped Classical BigOperators

variable {V E : Type} {B K : Type*} {G : MultiGraph V E}
variable (F : PlacedBodyCoordinates (B := B) (K := K) G)
variable (S : SelectedSubgraph G) (d : Dart E)

/-- The old site is selected after attaching. -/
theorem oldSite_selected {v : V} (live : v ∈ S.vertices) :
    v ∈ (S.attachOccurrence d.1).vertices := Or.inr (Or.inr live)

/-- The head of the attached dart is selected after attaching. -/
theorem head_selected : (G.dartPair d).2 ∈ (S.attachOccurrence d.1).vertices := by
  rcases d with ⟨e,⟨⟩ | ⟨⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem ownedEdge_not_selected {v : V} (outside : v ∉ S.vertices)
    (a : Dart E) (owned : G.bodyPortOwner F.boundaryOwner (.inl a) = v) :
    a.1 ∉ S.edges := by
  intro present
  apply outside
  rw [← owned]
  rcases a with ⟨e,⟨⟩ | ⟨⟩⟩
  · exact S.target_mem e present
  · exact S.source_mem e present

/-- Keep the previously contracted coordinates and add the one
coordinate of the newly contracted original edge. -/
def extendClosed (colour : F.edgeIndex d.1) (old : F.ClosedAssignment S) :
    F.ClosedAssignment (S.attachOccurrence d.1) := fun e =>
  if link : e.val = d.1 then
    cast (congrArg F.edgeIndex link.symm) colour
  else
    old ⟨e.val,(mem_insert_iff.mp e.property).resolve_left link⟩

/-- The extended colouring gives the new edge its colour. -/
@[simp] theorem extendClosed_at_new (colour : F.edgeIndex d.1) (old : F.ClosedAssignment S) :
    F.extendClosed S d colour old ⟨d.1,mem_insert _ _⟩ = colour := by
  simp [extendClosed]

/-- Restrict the new free assignment back to the old contour, with
the connecting port coloured by the selected wire coordinate. -/
def oldPortsAtAttach (pins : F.OpenAssignment (S.attachOccurrence d.1)) (colour : F.edgeIndex d.1) :
    F.OpenAssignment S
  | ⟨.inl a,⟨owned,isOpen⟩⟩ =>
    if same : a.1 = d.1 then
      cast (congrArg F.edgeIndex same.symm) colour
    else
      pins ⟨.inl a,⟨oldSite_selected S d owned,
        fun live => (mem_insert_iff.mp live).elim same isOpen⟩⟩
  | ⟨.inr b,⟨owned,_⟩⟩ => pins ⟨.inr b,⟨oldSite_selected S d owned,trivial⟩⟩

/-- The new owner's local assignment uses the same connecting
coordinate and the original names for all its other ports. -/
def headPortsAtAttach (head : (G.dartPair d).2 ∉ S.vertices)
    (pins : F.OpenAssignment (S.attachOccurrence d.1)) (colour : F.edgeIndex d.1) :
    ∀ p : {p : Dart E ⊕ B // G.bodyPortOwner F.boundaryOwner p = (G.dartPair d).2}, F.portIndex p.val
  | ⟨.inl a,owned⟩ =>
    if same : a.1 = d.1 then
      cast (congrArg F.edgeIndex same.symm) colour
    else
      pins ⟨.inl a,⟨owned.symm ▸ head_selected S d,
        fun live => (mem_insert_iff.mp live).elim same (ownedEdge_not_selected F S head a owned)⟩⟩
  | ⟨.inr b,owned⟩ => pins ⟨.inr b,⟨owned.symm ▸ head_selected S d,trivial⟩⟩

end PlanarHom.MultiGraph.PlacedBodyCoordinates
