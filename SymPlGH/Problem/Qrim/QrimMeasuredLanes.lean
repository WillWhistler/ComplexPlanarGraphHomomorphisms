module

public import SymPlGH.Problem.Qrim.QrimPlacedVisits

/-!
# Use the same measured lanes at all numbered visits

A lane at a column spoke ends at the unchanged old vertex.
A lane at a return ends at the named transverse port of its
own crossing. Gaps join outgoing to incoming cap tips.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- The tip of a numbered visit on the given side. -/
def tip (i : C.Visit × Bool) : Plane := qrimCapTip A (C.dart i.1,i.2)

/-- The lane tip map is injective. -/
theorem tip_injective : Function.Injective C.tip := by
  intro i j same
  have names := qrimCapTip_injective A same
  exact Prod.ext (C.dart_injective (congrArg Prod.fst names)) (congrArg (fun x : Dart E × Bool => x.2) names)

/-- The target of the flank of a visit: the point of the end vertex in the column, and otherwise
    the return point. -/
def flankTarget (i : C.Visit × Bool) : Plane :=
  if column (G.dartPair (C.dart i.1)).2 = true
  then D.point (G.dartPair (C.dart i.1)).2
  else qrimReturnPort A (C.dart i.1) (qrimReturnColumnPort i.2)

def spoke (u : C.Visit) : QrimSpokeLanes A (C.dart u) :=
  Classical.choice (exists_qrimSpokeLanes A (C.dart u))

/-- This is the actual original spoke lane or return lane, in
both cases directed out from the retained cap to its other end. -/
def flank (i : C.Visit × Bool) : Path (C.tip i) (C.flankTarget i) :=
  if present : column (G.dartPair (C.dart i.1)).2 = true
  then ((C.spoke i.1).path i.2).cast rfl (ite_eq_left present)
  else (qrimReturnFlank A (C.dart i.1) i.2).cast rfl (ite_eq_right present)

/-- When the visited dart ends at a column vertex, the flank has the same range as the
    corresponding spoke path. -/
theorem flank_range_spoke (i : C.Visit × Bool)
    (atColumn : column (G.dartPair (C.dart i.1)).2 = true) :
    range (C.flank i) = range ((C.spoke i.1).path i.2) := by
  rw [flank,dite_eq_left atColumn]
  rfl

/-- A flank traces the return flank of its dart. -/
theorem flank_range_return (i : C.Visit × Bool)
    (atRow : column (G.dartPair (C.dart i.1)).2 = false) :
    range (C.flank i) = range (qrimReturnFlank A (C.dart i.1) i.2) := by
  rw [flank,dite_eq_right (by simp [atRow])]
  rfl

/-- Every lane flank is injective. -/
theorem flank_simple (i : C.Visit × Bool) : Function.Injective (C.flank i) := by
  unfold flank
  split
  · exact (C.spoke i.1).path_simple i.2
  · exact qrimReturnFlank_simple A (C.dart i.1) i.2

/-- The gap path from the tip of a visit to the tip of the next visit. -/
def gap (u : C.Visit) :
    Path (C.tip (u,(C.dart u).2)) (C.tip (C.next u,!(C.dart (C.next u)).2)) :=
  (C.row u.1).caps.gap u.2

/-- Every lane gap is injective. -/
theorem gap_simple (u : C.Visit) : Function.Injective (C.gap u) :=
  (C.row u.1).caps.gap_simple u.2

/-- Every lane gap lies in the closed disk of its row. -/
theorem gap_on_closedRow (u : C.Visit) :
    range (C.gap u) ⊆ homeomorphicClosedDisk (C.row u.1).contour.chart :=
  ((C.row u.1).caps.gap_on_rim u.2).trans
    (frontier_subset_closure.trans (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset)

/-- Every lane tip lies in the closed disk of its row. -/
theorem tip_on_closedRow (i : C.Visit × Bool) :
    C.tip i ∈ homeomorphicClosedDisk (C.row i.1.1).contour.chart := by
  let row := (C.row i.1.1).contour
  have owns := (row.vertexRead _).mpr (C.tail_component i.1)
  change C.tip i ∈ homeomorphicClosedDisk row.chart
  rw [row.diskRead]
  apply vertexDisk_subset_selectedRibbon _ _ row.tree owns
  rw [ExactDrawingVertexDisk.rayAligned_disk]
  exact qrimCapTip_in_tailDisk A _ _

/-- Lane gaps avoid the original drawing. -/
theorem gap_off_oldSupport (u : C.Visit) : Disjoint (range (C.gap u)) D.support :=
  (C.row u.1).caps.gap_off_oldSupport u.2

/-- Lane gaps avoid every active return window. -/
theorem gap_off_returnWindow (u : C.Visit) (d : QrimReturnDart C.activeReturns) :
    Disjoint (range (C.gap u)) (qrimReturnWindow A d.val) := by
  have misses := qrimReturnWindow_off_selectedRibbon A d.val (C.row u.1).contour.tree
    ((Finset.mem_filter.mp d.property).2 u.1)
  rw [← (C.row u.1).contour.diskRead] at misses
  exact misses.symm.mono_left (C.gap_on_closedRow u)

/-- A lane flank meets the original drawing only at its target. -/
theorem flank_off_oldSupport_except_target (i : C.Visit × Bool)
    (p : Plane) (onFlank : p ∈ range (C.flank i)) (old : p ∈ D.support) :
    p = C.flankTarget i := by
  cases side : column (G.dartPair (C.dart i.1)).2
  · rw [C.flank_range_return i side] at onFlank
    exact (disjoint_left.mp (qrimReturnFlank_off_oldSupport A (C.dart i.1) i.2) onFlank old).elim
  · rw [C.flank_range_spoke i side] at onFlank
    simp only [flankTarget,side,↓reduceIte]
    exact mem_singleton_iff.mp (((C.spoke i.1).path_oldSupport i.2).subset ⟨onFlank,old⟩)

/-- A lane flank meets an active return window only at its target. -/
theorem flank_off_returnWindow_except_target (i : C.Visit × Bool) (d : QrimReturnDart C.activeReturns)
    (p : Plane) (onFlank : p ∈ range (C.flank i)) (onWindow : p ∈ qrimReturnWindow A d.val) :
    p = C.flankTarget i := by
  cases side : column (G.dartPair (C.dart i.1)).2
  · rw [C.flank_range_return i side] at onFlank
    rcases eq_or_ne (C.dart i.1) d.val with same | other
    · have hit := (qrimReturnFlank_meets_window A (C.dart i.1) i.2).subset
        ⟨onFlank,same.symm ▸ onWindow⟩
      simpa only [flankTarget,side,Bool.false_eq_true,↓reduceIte] using mem_singleton_iff.mp hit
    · exact (disjoint_left.mp (qrimReturnFlank_off_other_window A _ _ _ other) onFlank onWindow).elim
  · rw [C.flank_range_spoke i side] at onFlank
    have apart : (C.dart i.1).1 ≠ d.val.1 :=
      fun same => (C.head_column_iff i.1).mp side (same.symm ▸ (Finset.mem_filter.mp d.property).1)
    exact (disjoint_left.mp ((C.spoke i.1).path_off_returnWindow d.val i.2 apart) onFlank onWindow).elim

/-- A flank can touch a measured row collar only at its own
source tip, on that row's original component. -/
theorem flank_at_closedRow (i : C.Visit × Bool) (c : QrimRowComponent G returns column)
    (p : Plane) (onFlank : p ∈ range (C.flank i))
    (on_row : p ∈ homeomorphicClosedDisk (C.row c).contour.chart) :
    c = i.1.1 ∧ p = C.tip i := by
  let row := (C.row c).contour
  have omitted := C.tree_omits i.1 c
  have atTree : p ∈ selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip row.tree :=
    row.diskRead ▸ on_row
  have hit : p ∈ if (G.dartPair (C.dart i.1)).1 ∈ row.tree.vertices then {C.tip i} else (∅ : Set Plane) := by
    cases side : column (G.dartPair (C.dart i.1)).2
    · rw [C.flank_range_return i side] at onFlank
      exact (qrimReturnFlank_inter_selectedRibbon A (C.dart i.1) i.2 row.tree omitted).subset ⟨onFlank,atTree⟩
    · rw [C.flank_range_spoke i side] at onFlank
      exact ((C.spoke i.1).path_inter_selectedRibbon row.tree omitted
        (C.column_off_tree c _ side) i.2).subset ⟨onFlank,atTree⟩
  split at hit
  · rename_i owns
    exact ⟨Subtype.ext (((row.vertexRead _).mp owns).symm.trans (C.tail_component i.1)),mem_singleton_iff.mp hit⟩
  · exact hit.elim

/-- Distinct gaps never meet, even where they represent different
parts of one old row with repeated column neighbours. -/
theorem gaps_disjoint (u v : C.Visit) (apart : u ≠ v) :
    Disjoint (range (C.gap u)) (range (C.gap v)) := by
  rcases u with ⟨c,i⟩
  rcases v with ⟨d,j⟩
  rcases eq_or_ne c d with rfl | other
  · exact (C.row c).caps.gaps_disjoint (fun same => apart (congrArg (fun k => (⟨c,k⟩ : C.Visit)) same))
  · exact ((C.row c).contour.disjoint (C.row d).contour (fun same => other (Subtype.ext same))).mono
      (C.gap_on_closedRow ⟨c,i⟩) (C.gap_on_closedRow ⟨d,j⟩)

/-- A lane tip on a gap is one of its two endpoints. -/
theorem gap_at_capTip (u : C.Visit) (i : C.Visit × Bool)
    (hit : C.tip i ∈ range (C.gap u)) :
    C.tip i = C.gap u 0 ∨ C.tip i = C.gap u 1 := by
  have on_row := C.gap_on_closedRow u hit
  rcases u with ⟨c,j⟩
  rcases i with ⟨⟨d,k⟩,b⟩
  have same : c = d := by
    by_contra other
    exact disjoint_left.mp ((C.row c).contour.disjoint (C.row d).contour
      (fun same => other (Subtype.ext same))) on_row (C.tip_on_closedRow (⟨d,k⟩,b))
  subst d
  have result := (C.row c).caps.gap_at_cap j k _ hit ⟨if b then 1 else 0,rfl⟩
  exact result.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)

private theorem spoke_dart_eq_of_edge (u v : C.Visit)
    (uColumn : column (G.dartPair (C.dart u)).2 = true)
    (same : (C.dart u).1 = (C.dart v).1) : C.dart u = C.dart v := by
  have row := C.tail_row v
  rcases du : C.dart u with ⟨e,b⟩
  rcases dv : C.dart v with ⟨f,d⟩
  have eq : e = f := by simpa only [du,dv] using same
  subst f
  rw [du] at uColumn
  rw [dv] at row
  cases b <;> cases d <;> try rfl
  all_goals exact (Bool.false_ne_true (row.symm.trans uColumn)).elim

/-- Two distinct flanks can meet only at their outer endpoints.
If both reach an old column, that endpoint is the same old site. -/
theorem flanks_meet (i j : C.Visit × Bool) (apart : i ≠ j) (p : Plane)
    (hitI : p ∈ range (C.flank i)) (hitJ : p ∈ range (C.flank j)) :
    p = C.flankTarget i := by
  have distinctNames : (C.dart i.1,i.2) ≠ (C.dart j.1,j.2) :=
    fun same => apart (Prod.ext (C.dart_injective (congrArg Prod.fst same))
      (congrArg (fun x : Dart E × Bool => x.2) same))
  cases isCol : column (G.dartPair (C.dart i.1)).2 <;>
    cases jsCol : column (G.dartPair (C.dart j.1)).2
  · rw [C.flank_range_return i isCol] at hitI
    rw [C.flank_range_return j jsCol] at hitJ
    exact (disjoint_left.mp (qrimReturnFlanks_disjoint A distinctNames) hitI hitJ).elim
  · rw [C.flank_range_return i isCol] at hitI
    rw [C.flank_range_spoke j jsCol] at hitJ
    have edgeDifferent : (C.dart j.1).1 ≠ (C.dart i.1).1 := fun same =>
      (C.head_column_iff j.1).mp jsCol (same.symm ▸ (Finset.mem_filter.mp (C.dart_is_active i.1 isCol)).1)
    have other : (G.dartPair (C.dart j.1)).2 ≠ (G.dartPair (C.dart i.1)).1 := fun eq =>
      Bool.false_ne_true ((C.tail_row i.1).symm.trans ((congrArg column eq).symm.trans jsCol))
    exact (disjoint_left.mp ((C.spoke j.1).path_off_returnFlank _ j.2 i.2 edgeDifferent other) hitJ hitI).elim
  · rw [C.flank_range_spoke i isCol] at hitI
    rw [C.flank_range_return j jsCol] at hitJ
    have edgeDifferent : (C.dart i.1).1 ≠ (C.dart j.1).1 := fun same =>
      (C.head_column_iff i.1).mp isCol (same.symm ▸ (Finset.mem_filter.mp (C.dart_is_active j.1 jsCol)).1)
    have other : (G.dartPair (C.dart i.1)).2 ≠ (G.dartPair (C.dart j.1)).1 := fun eq =>
      Bool.false_ne_true ((C.tail_row j.1).symm.trans ((congrArg column eq).symm.trans isCol))
    exact (disjoint_left.mp ((C.spoke i.1).path_off_returnFlank _ i.2 j.2 edgeDifferent other) hitI hitJ).elim
  · rw [C.flank_range_spoke i isCol] at hitI
    rw [C.flank_range_spoke j jsCol] at hitJ
    have rails : ((C.dart i.1).1,i.2) ≠ ((C.dart j.1).1,j.2) := by
      intro same
      obtain ⟨edge,side⟩ := Prod.mk.inj same
      have dart := C.spoke_dart_eq_of_edge i.1 j.1 isCol edge
      exact distinctNames (Prod.ext dart side)
    have hit := ((C.spoke i.1).paths_meet (C.spoke j.1) i.2 j.2 rails ⟨hitI,hitJ⟩).1
    simpa only [flankTarget,isCol,↓reduceIte] using mem_singleton_iff.mp hit

end SymPlGH.TwoSorted.QrimPlacedRows
