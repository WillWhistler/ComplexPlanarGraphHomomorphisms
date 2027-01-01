module

public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Problem.DrawOrderedOldArcs

/-!
# Compare decorated drawings with common ordered contact addresses

The physical edge rows and the old arc rows share their names for
contacts. Each placement gives actual times in those rows. Subdivision
and addition of the old pieces then use the same labelled graph.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- The common address correspondence of physical cuts and old arc hits. -/
structure ArcContactOrder (E A : Type) where
  physicalCount : E → ℕ
  oldCount : A → ℕ
  contact : (Σ a, Fin (oldCount a)) ≃ (Σ e, Fin (physicalCount e))

/-- The same contact order with names for both endpoints of each old arc. -/
structure ArcContactAddresses (V E A : Type) extends ArcContactOrder E A where
  first : A → V
  last : A → V

namespace ArcContactAddresses

variable {V E A : Type} (row : ArcContactAddresses V E A)

/-- The vertices of the decorated drawing: the old vertices and the contact points. -/
abbrev Vertex := V ⊕ (Σ e, Fin (row.physicalCount e))
/-- The pieces of the physical edges between contacts. -/
abbrev PhysicalPiece := Σ e, Fin (row.physicalCount e+1)
/-- The pieces of the old arcs between contacts. -/
abbrev OldPiece := Σ a, Fin (row.oldCount a+1)

/-- The first and last entries are the old endpoints. Interior
entries use the common physical cut address. -/
def site (a : A) (i : Fin (row.oldCount a+2)) : row.Vertex :=
  Fin.cases (.inl (row.first a))
    (Fin.lastCases (.inl (row.last a)) (fun j => .inr (row.contact ⟨a,j⟩))) i

/-- The first contact site of an arc is its first endpoint. -/
@[simp] theorem site_first (a : A) : row.site a 0 = .inl (row.first a) := by
  simp [site]

/-- The last contact site of an arc is its last endpoint. -/
@[simp] theorem site_last (a : A) :
    row.site a (Fin.last (row.oldCount a+1)) = .inl (row.last a) := by
  rw [show Fin.last (row.oldCount a+1) = (Fin.last (row.oldCount a)).succ from Fin.ext rfl]
  simp only [site,Fin.cases_succ,Fin.lastCases_last]

/-- The interior contact sites of an arc are its contacts, in order. -/
@[simp] theorem site_contact (a : A) (i : Fin (row.oldCount a)) :
    row.site a i.castSucc.succ = .inr (row.contact ⟨a,i⟩) := by
  simp [site]

end ArcContactAddresses

/-- Actual times for both contact rows in a chosen physical drawing.
The last condition rules out unlisted old arc contacts. -/
structure ArcContactGeometry {V E A : Type} {G : MultiGraph V E}
    (row : ArcContactOrder E A) (D : PlaneDrawing G) where
  physicalTime : ∀ e, Fin (row.physicalCount e) → I
  physicalOrdered : ∀ e, StrictMono (physicalTime e)
  physicalInside : ∀ e j, Inside (physicalTime e j)
  oldArc : A → C(I,Plane)
  oldSimple : ∀ a, Function.Injective (oldArc a)
  oldApart : Pairwise (fun a b => Disjoint (range (oldArc a)) (range (oldArc b)))
  oldTime : ∀ a, Fin (row.oldCount a) → I
  oldOrdered : ∀ a, StrictMono (oldTime a)
  oldInside : ∀ a j, Inside (oldTime a j)
  contactPoint : ∀ a j,
    let hit := row.contact ⟨a,j⟩
    oldArc a (oldTime a j) = D.curve hit.1 (physicalTime hit.1 hit.2)
  allContacts : ∀ a (t : I), Inside t → oldArc a t ∈ D.support → ∃ j, oldTime a j = t

/-- The old arc endpoints are present as named vertices of the physical drawing. -/
structure ArcContactPlacement {V E A : Type} {G : MultiGraph V E}
    (row : ArcContactAddresses V E A) (D : PlaneDrawing G)
    extends ArcContactGeometry row.toArcContactOrder D where
  firstPoint : ∀ a, oldArc a 0 = D.point (row.first a)
  lastPoint : ∀ a, oldArc a 1 = D.point (row.last a)

namespace ArcContactPlacement

variable {V E A : Type} {G : MultiGraph V E} {row : ArcContactAddresses V E A}
variable {D : PlaneDrawing G} (P : ArcContactPlacement row D)

/-- The cuts of the physical edges at the contacts. -/
def physicalCuts : OrderedEdgeCuts E :=
  OrderedEdgeCuts.ofSortedTimes row.physicalCount P.physicalTime P.physicalOrdered P.physicalInside

/-- The cuts of the old arcs at the contacts. -/
def oldCuts : OrderedEdgeCuts A :=
  OrderedEdgeCuts.ofSortedTimes row.oldCount P.oldTime P.oldOrdered P.oldInside

/-- The graph of split physical occurrences and split old arcs. -/
def decoratedGraph : MultiGraph row.Vertex (row.PhysicalPiece ⊕ row.OldPiece) :=
  P.oldCuts.attachOldPieces (P.physicalCuts.graph G) row.site

private theorem oldTime_cut (a : A) (i : Fin (row.oldCount a)) :
    P.oldCuts.time a (P.oldCuts.cutIndex ⟨a,i⟩) = P.oldTime a i :=
  OrderedEdgeCuts.ofSortedTimes_cutTime _ _ P.oldOrdered P.oldInside a i

private theorem physical_point (e : E) (i : Fin (row.physicalCount e)) :
    (P.physicalCuts.drawing D).point (.inr ⟨e,i⟩) = D.curve e (P.physicalTime e i) :=
  OrderedEdgeCuts.ofSortedTimes_drawing_cutVertex D _ _ P.physicalOrdered P.physicalInside e i

private theorem at_each_site (a : A) (i : Fin (row.oldCount a+2)) :
    P.oldArc a (P.oldCuts.time a i) = (P.physicalCuts.drawing D).point (row.site a i) := by
  refine Fin.cases ?first (fun j => ?_) i
  · change P.oldArc a (P.oldCuts.time a 0) = (P.physicalCuts.drawing D).point (row.site a 0)
    rw [P.oldCuts.start a, row.site_first a]
    exact P.firstPoint a
  · refine Fin.lastCases ?last (fun j => ?_) j
    · rw [show (Fin.last (row.oldCount a)).succ = Fin.last (row.oldCount a+1) from Fin.ext rfl]
      have finish : P.oldCuts.time a (Fin.last (row.oldCount a+1)) = 1 := P.oldCuts.finish a
      rw [finish, row.site_last a]
      exact P.lastPoint a
    · have read : j.castSucc.succ = P.oldCuts.cutIndex ⟨a,j⟩ := Fin.ext rfl
      rw [row.site_contact, read, P.oldTime_cut]
      exact (P.contactPoint a j).trans (P.physical_point _ _).symm

private theorem all_subdivided_contacts (a : A) (t : I) (inside : Inside t)
    (hit : P.oldArc a t ∈ (P.physicalCuts.drawing D).support) :
    ∃ j : Fin (P.oldCuts.count a+2), P.oldCuts.time a j = t := by
  rw [OrderedEdgeCuts.drawing_support] at hit
  obtain ⟨i,read⟩ := P.allContacts a t inside hit
  exact ⟨P.oldCuts.cutIndex ⟨a,i⟩,(P.oldTime_cut a i).trans read⟩

theorem existsDrawing :
    ∃ B : PlaneDrawing P.decoratedGraph,
      (∀ v, B.point v = (P.physicalCuts.drawing D).point v) ∧
      (∀ e : row.PhysicalPiece, B.curve (.inl e) = (P.physicalCuts.drawing D).curve e) ∧
      (∀ a : row.OldPiece, B.curve (.inr a) = (P.oldArc a.1).comp (P.oldCuts.parameter a)) :=
  P.oldCuts.exists_drawing_attachOldPieces (P.physicalCuts.drawing D) row.site P.oldArc P.oldSimple
    P.oldApart P.at_each_site P.all_subdivided_contacts

/-- The actual decorated drawing in its original coordinates. -/
def drawing : PlaneDrawing P.decoratedGraph := Classical.choose P.existsDrawing

/-- The decorated drawing places each vertex where the cut drawing does. -/
theorem drawing_point (v : row.Vertex) : P.drawing.point v = (P.physicalCuts.drawing D).point v :=
  (Classical.choose_spec P.existsDrawing).1 v

/-- Every original physical vertex retains its point. -/
@[simp] theorem drawing_original_vertex (v : V) : P.drawing.point (.inl v) = D.point v :=
  P.drawing_point (.inl v)

/-- An original physical occurrence is split at precisely its numbered times. -/
theorem drawing_physical_piece (e : row.PhysicalPiece) :
    P.drawing.curve (.inl e) = (D.curve e.1).comp (P.physicalCuts.parameter e) :=
  (Classical.choose_spec P.existsDrawing).2.1 e

/-- Each old arc piece keeps its literal enclosing times and direction. -/
theorem drawing_old_piece (a : row.OldPiece) :
    P.drawing.curve (.inr a) = (P.oldArc a.1).comp (P.oldCuts.parameter a) :=
  (Classical.choose_spec P.existsDrawing).2.2 a

/-- Decoration adds precisely the traces of the old arcs to the
physical support. All isolated vertices remain in the support. -/
theorem drawing_support : P.drawing.support = D.support ∪ ⋃ a, range (P.oldArc a) := by
  have paths : (⋃ e, range (P.drawing.curve e)) =
      (⋃ e : row.PhysicalPiece, range ((P.physicalCuts.drawing D).curve e)) ∪
        ⋃ a : row.OldPiece, range ((P.oldArc a.1).comp (P.oldCuts.parameter a)) := by
    ext p
    have physical (e : row.PhysicalPiece) :
        P.drawing.curve (.inl e) = (P.physicalCuts.drawing D).curve e := P.drawing_physical_piece e
    simp only [mem_iUnion,Sum.exists,mem_union,physical,P.drawing_old_piece]
  calc
    P.drawing.support = (P.physicalCuts.drawing D).support ∪
        ⋃ a : row.OldPiece, range ((P.oldArc a.1).comp (P.oldCuts.parameter a)) := by
      unfold PlaneDrawing.support
      rw [funext P.drawing_point, paths, ← union_assoc]
      rfl
    _ = _ := congrArg₂ (· ∪ ·) (P.physicalCuts.drawing_support D)
      (P.oldCuts.iUnion_piece_ranges P.oldArc)

end ArcContactPlacement
end PlanarHom.MultiGraph
