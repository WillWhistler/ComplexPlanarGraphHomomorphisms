module

public import SymPlGH.Problem.Body.BodySpanningForest
public import SymPlGH.Problem.Body.BodyResidualEdgeCores
public import SymPlGH.Problem.Ribbon.RibbonCapContacts
public import SymPlGH.Problem.RedexDiskSeamArc
public import SymPlGH.Problem.RedexAttachmentPortRoster

/-!
# Thicken a connected selected forest into one literal disk

Every original branch attaches its terminal plate and its strip
along the named cap, then meets the old ribbon along the opposite
cap. The construction allows any unselected loops in the host.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

private theorem cap_at_one_end {e : E} (s : Bool) (different : G.src e ≠ G.dst e) :
    (S e).closedStrip ∩ (C (G.dartPair (e,s)).1).disk = range ((S e).capArc s) := by
  rw [(S e).closedStrip_inter_vertexDisk]
  ext x
  constructor
  · intro hit
    obtain ⟨⟨b,reads⟩,here⟩ := mem_iUnion.mp hit
    have same : b = s := by
      cases s <;> cases b
      · rfl
      · exact (different reads).elim
      · exact (different reads.symm).elim
      · rfl
    exact same ▸ here
  · intro hit
    exact mem_iUnion.mpr ⟨⟨s,rfl⟩,hit⟩

private theorem glue_at_cap (e : E) (s : Bool) (H K : Plane ≃ₜ Plane)
    (seam : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = range ((S e).capArc s)) :
    ∃ L : Plane ≃ₜ Plane, homeomorphicClosedDisk L = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K := by
  let A := (S e).capArc s
  let path : Path (A 0) (A 1) := ⟨A,rfl,rfl⟩
  have simple : Function.Injective path := (S e).capArc_injective s
  have toRim : range A ⊆ frontier (C (G.dartPair (e,s)).1).disk := by
    rintro _ ⟨t,rfl⟩
    exact (S e).capArc_on_frontier s t
  have closed : IsClosed (C (G.dartPair (e,s)).1).disk :=
    (homeomorphicClosedDisk_isCompact _).isClosed
  have thin : interior (range A) = ∅ :=
    Subset.antisymm ((interior_mono toRim).trans (interior_frontier closed).le) (empty_subset _)
  exact exists_gluedDisk_of_thinArcIntersection H K
    (DirectedSimpleCycle.path_isArcBetween path simple) (simple.ne zero_ne_one) seam thin

private theorem selectedRibbon_attachOccurrence (T : SelectedSubgraph G) (d : Dart E)
    (tail : (G.dartPair d).1 ∈ T.vertices) :
    selectedRibbon C S (T.attachOccurrence d.1) =
      selectedRibbon C S T ∪ ((S d.1).closedStrip ∪ (C (G.dartPair d).2).disk) := by
  have sites := T.attachOccurrence_vertices_at_head d tail
  have edges : (T.attachOccurrence d.1).edges = Insert.insert d.1 T.edges := rfl
  ext p
  simp only [selectedRibbon,mem_union,mem_iUnion,SetCoe.exists,sites,edges,
    mem_singleton_iff,mem_insert_iff]
  constructor
  · rintro (⟨v,hv | hv,atDisk⟩ | ⟨e,he | he,atBand⟩)
    · exact Or.inl (Or.inl ⟨v,hv,atDisk⟩)
    · exact Or.inr (Or.inr (hv ▸ atDisk))
    · exact Or.inr (Or.inl (he ▸ atBand))
    · exact Or.inl (Or.inr ⟨e,he,atBand⟩)
  · rintro ((⟨v,hv,atDisk⟩ | ⟨e,he,atBand⟩) | (atBand | atDisk))
    · exact Or.inl ⟨v,Or.inl hv,atDisk⟩
    · exact Or.inr ⟨e,Or.inr he,atBand⟩
    · exact Or.inr ⟨d.1,Or.inl rfl,atBand⟩
    · exact Or.inl ⟨(G.dartPair d).2,Or.inr rfl,atDisk⟩

/-- The incoming branch is the old strip and terminal vertex disk.
Its intersection with the old region is just the named tail cap. -/
theorem exists_selectedRibbon_branchDisk
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (T : SelectedSubgraph G) (d : Dart E)
    (tail : (G.dartPair d).1 ∈ T.vertices) (head : (G.dartPair d).2 ∉ T.vertices)
    (H : Plane ≃ₜ Plane) (old : homeomorphicClosedDisk H = selectedRibbon C S T) :
    ∃ P : Plane ≃ₜ Plane,
      homeomorphicClosedDisk P = (S d.1).closedStrip ∪ (C (G.dartPair d).2).disk ∧
      homeomorphicClosedDisk H ∩ homeomorphicClosedDisk P = range ((S d.1).capArc d.2) ∧
      selectedRibbon C S (T.attachOccurrence d.1) = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk P := by
  let v := (G.dartPair d).1
  let w := (G.dartPair d).2
  let B := (S d.1).closedStrip
  have wOff : w ∉ T.vertices := head
  have noLoop : G.src d.1 ≠ G.dst d.1 := by
    intro eq
    apply head
    rcases d with ⟨e,⟨⟩ | ⟨⟩⟩
    · change G.src e ∈ T.vertices
      rw [eq]
      exact tail
    · change G.dst e ∈ T.vertices
      rw [← eq]
      exact tail
  have newEdge : d.1 ∉ T.edges := by
    intro live
    apply head
    rcases d with ⟨e,⟨⟩ | ⟨⟩⟩
    · exact T.source_mem e live
    · exact T.target_mem e live
  have mate : (G.dartPair (d.1,!d.2)).1 = w := by
    rcases d with ⟨e,⟨⟩ | ⟨⟩⟩ <;> rfl
  have stripChart : homeomorphicClosedDisk (S d.1).diskChart = B := (S d.1).closedStrip_eq_disk.symm
  have meetHead : homeomorphicClosedDisk (S d.1).diskChart ∩ homeomorphicClosedDisk (C w).chart =
      range ((S d.1).capArc (!d.2)) := by
    rw [stripChart]
    change B ∩ (C w).disk = _
    rw [← mate]
    exact cap_at_one_end C S _ noLoop
  obtain ⟨P,patch⟩ := glue_at_cap C S d.1 (!d.2) _ _ meetHead
  rw [stripChart] at patch
  have oldHead : Disjoint (selectedRibbon C S T) (C w).disk := by
    apply disjoint_left.mpr
    rintro x (atPlate | atBand) atHead
    · obtain ⟨a,here⟩ := mem_iUnion.mp atPlate
      exact disjoint_left.mp (verticesApart (fun same : a.val = w => wOff (same ▸ a.property))) here atHead
    · obtain ⟨a,here⟩ := mem_iUnion.mp atBand
      have seam := ((S a.val).closedStrip_inter_vertexDisk w).subset ⟨here,atHead⟩
      obtain ⟨⟨s,atEnd⟩,_⟩ := mem_iUnion.mp seam
      apply wOff
      cases s
      · change G.dst a.val = w at atEnd
        exact atEnd ▸ T.target_mem a.val a.property
      · change G.src a.val = w at atEnd
        exact atEnd ▸ T.source_mem a.val a.property
  have meetBand : selectedRibbon C S T ∩ B = range ((S d.1).capArc d.2) := by
    apply Subset.antisymm
    · rintro x ⟨atPlate | atBand,onB⟩
      · obtain ⟨a,here⟩ := mem_iUnion.mp atPlate
        have seam := ((S d.1).closedStrip_inter_vertexDisk a.val).subset ⟨onB,here⟩
        obtain ⟨⟨s,atEnd⟩,onCap⟩ := mem_iUnion.mp seam
        have sameSide : s = d.2 := by
          by_contra notSame
          have boolSides : ∀ a b : Bool, a ≠ b → a = !b := by decide
          have sRead : s = !d.2 := boolSides s d.2 notSame
          have namedHead : (G.dartPair (d.1,s)).1 = w := by rw [sRead,mate]
          have sameVertex : a.val = w := atEnd.symm.trans namedHead
          exact wOff (sameVertex ▸ a.property)
        exact sameSide ▸ onCap
      · obtain ⟨a,here⟩ := mem_iUnion.mp atBand
        exact (disjoint_left.mp (stripsApart (fun same : a.val = d.1 => newEdge (same ▸ a.property))) here onB).elim
    · intro x onCap
      have capRead : B ∩ (C v).disk = range ((S d.1).capArc d.2) :=
        cap_at_one_end C S _ noLoop
      have both : x ∈ B ∩ (C v).disk := capRead.symm ▸ onCap
      exact ⟨vertexDisk_subset_selectedRibbon C S T tail both.2,both.1⟩
  have meetPatch : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk P = range ((S d.1).capArc d.2) := by
    rw [old,patch]
    apply Subset.antisymm
    · rintro x ⟨previous,onB | atW⟩
      · exact meetBand ▸ (show x ∈ selectedRibbon C S T ∩ B from ⟨previous,onB⟩)
      · exact (disjoint_left.mp oldHead previous atW).elim
    · intro x onCap
      have both : x ∈ selectedRibbon C S T ∩ B := meetBand.symm ▸ onCap
      exact ⟨both.1,Or.inl both.2⟩
  refine ⟨P,patch,meetPatch,?_⟩
  rw [old,patch,selectedRibbon_attachOccurrence C S T d tail]

end PlanarHom.MultiGraph.PlaneDrawing
