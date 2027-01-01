module

public import SymPlGH.Problem.RoundRimRows
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Assemble the literal round rim on all common labelled drawings

A fresh named vertex is added at the base of the common traversal. Every
other rim vertex uses its original name, and the original drawing is
kept on its old occurrences. The selected rim has exactly the frontier
as its image, with the same parametrizations in every placement.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

namespace RoundRimRow

variable {V E S J : Type} {G : MultiGraph V E} {H : Plane ≃ₜ Plane} {point : J → Plane}
variable (row : RoundRimRow H point) (name : J → V)

/-- The basepoint takes the one new vertex name. All other rim sites
read the same named vertices of the unextended graph. -/
def site : Unit ⊕ row.cuts.Cut → V ⊕ Unit
  | .inl () => .inr ()
  | .inr ⟨(),i⟩ => .inl (name (row.label i))

/-- The same occurrence-labelled graph underlies all the extended drawings. -/
def assembledGraph (G : MultiGraph V E) : MultiGraph (V ⊕ Unit) (E ⊕ row.cuts.Piece) :=
  row.cuts.withRimSubdivisionGraph (G := G.withIsolatedSites Unit) (row.site name)

variable (D : S → PlaneDrawing G)
variable (namesRead : ∀ s j, (D s).point (name j) = point j)
variable (intersection : ∀ s, frontier (homeomorphicClosedDisk H) ∩ (D s).support = range point)

include intersection in
theorem fresh_off_support (s : S) : roundRimPoint H row.base ∉ (D s).support := by
  intro hit
  have there : roundRimPoint H row.base ∈ frontier (homeomorphicClosedDisk H) ∩ (D s).support :=
    ⟨roundRimPoint_frontier H row.base,hit⟩
  rw [intersection s] at there
  exact row.fresh there

def withBase (s : S) : PlaneDrawing (G.withIsolatedSites Unit) :=
  (D s).withIsolatedSites (fun _ : Unit => roundRimPoint H row.base)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => row.fresh_off_support D intersection s)

include namesRead in
theorem names_in_baseDrawing (s : S) (v : Unit ⊕ row.cuts.Cut) :
    (row.cuts.drawing row.rim).point v = (row.withBase D intersection s).point (row.site name v) := by
  rcases v with ⟨⟩ | ⟨⟨⟩,j⟩
  · exact row.cutDrawing_base
  · exact (row.cutDrawing_label j).trans (namesRead s (row.label j)).symm

include namesRead in
theorem all_base_drawing_contacts (s : S) :
    range (row.rim.curve ()) ∩ (row.withBase D intersection s).support ⊆
        range ((row.withBase D intersection s).point ∘ row.site name) := by
  intro p hit
  have on : p ∈ frontier (homeomorphicClosedDisk H) := row.rim_range.subset hit.1
  have inDrawing := hit.2
  have reads : (row.withBase D intersection s).support =
      (D s).support ∪ range (fun _ : Unit => roundRimPoint H row.base) :=
    PlaneDrawing.withIsolatedSites_support _ _ _ _
  rw [reads] at inDrawing
  rcases inDrawing with old | base
  · have marked : p ∈ range point := (intersection s).subset ⟨on,old⟩
    obtain ⟨j,read⟩ := marked
    refine ⟨.inr ⟨(),row.label.symm j⟩,?_⟩
    change (D s).point (name (row.label (row.label.symm j))) = p
    rw [Equiv.apply_symm_apply,namesRead s j,read]
  · obtain ⟨⟨⟩,rfl⟩ := base
    exact ⟨.inl (),rfl⟩

/-- Attach the ordered arcs of the literal frontier. The exact common
boundary intersection accounts for every possible rim contact. -/
def withNamedRim (s : S) : PlaneDrawing (row.assembledGraph name G) :=
  row.cuts.withRimSubdivision row.rim (row.withBase D intersection) (row.site name)
    (row.names_in_baseDrawing name D namesRead intersection)
    (row.all_base_drawing_contacts name D namesRead intersection) s

/-- Adding the named rim keeps the points of original vertices. -/
@[simp] theorem withNamedRim_original_point (s : S) (v : V) :
    (row.withNamedRim name D namesRead intersection s).point (.inl v) = (D s).point v := rfl

/-- Adding the named rim keeps the curves of original edges. -/
@[simp] theorem withNamedRim_original_curve (s : S) (e : E) :
    (row.withNamedRim name D namesRead intersection s).curve (.inl e) = (D s).curve e := rfl

/-- The added rim curves retain their exact place and parameter in the
same traversal, independently of the rest of the drawing. -/
@[simp] theorem withNamedRim_rim_curve (s : S) (a : row.cuts.Piece) :
    (row.withNamedRim name D namesRead intersection s).curve (.inr a) = (row.cuts.drawing row.rim).curve a := rfl

/-- The selected rim consists of exactly the named rim vertices and
all the new boundary occurrences. -/
def selectedRim (G : MultiGraph V E) : SelectedSubgraph (row.assembledGraph name G) where
  vertices := range (row.site name)
  edges := range (Sum.inr : row.cuts.Piece → E ⊕ row.cuts.Piece)
  source_mem := by
    rintro _ ⟨a,rfl⟩
    exact ⟨(row.cuts.graph rimLoopGraph).src a,rfl⟩
  target_mem := by
    rintro _ ⟨a,rfl⟩
    exact ⟨(row.cuts.graph rimLoopGraph).dst a,rfl⟩

end RoundRimRow

end PlanarHom.MultiGraph
