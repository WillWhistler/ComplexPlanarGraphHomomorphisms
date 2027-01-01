module

public import SymPlGH.Problem.RelativeEvacuationPayload

/-!
# The two named closed sides of a proper disk arc

Each side keeps its original boundary arc and meets the other
side exactly along the given crosscut. Their union is the
whole closed disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval

/-- The literal boundary intersection of an embedded proper path. -/
theorem properDiskArc_inter_frontier (H : Plane ≃ₜ Plane) {p q : Plane}
    (path : Path p q)
    (pBoundary : p ∈ frontier (homeomorphicClosedDisk H))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (inside : ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk H)) :
    range path ∩ frontier (homeomorphicClosedDisk H) = ({p,q} : Set Plane) := by
  apply subset_antisymm
  · rintro _ ⟨⟨t,rfl⟩,on⟩
    by_cases start : t = 0
    · rw [start,path.source]
      exact Or.inl rfl
    by_cases finish : t = 1
    · rw [finish,path.target]
      exact Or.inr rfl
    exact (on.2 (inside t (PlaneDrawing.inside_of_ne_endpoints start finish))).elim
  · rintro _ (rfl | rfl)
    · exact ⟨path.source_mem_range,pBoundary⟩
    · exact ⟨path.target_mem_range,qBoundary⟩

/-- The original closed disk has two Jordan pieces labelled by
the two complementary boundary arcs. The same original proper
path is their exact common side. -/
theorem exists_properDiskArc_closedSides (H : Plane ≃ₜ Plane) {p q : Plane} {A B : Set Plane}
    (rim : A ∪ B = frontier (homeomorphicClosedDisk H))
    (a : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q))
    (b : Schoenflies.IsArcBetween (euclideanCoordinates '' B) (euclideanCoordinates p) (euclideanCoordinates q))
    (separate : A ∩ B ⊆ ({p,q} : Set Plane))
    (path : Path p q) (simple : Function.Injective path)
    (pBoundary : p ∈ frontier (homeomorphicClosedDisk H))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (inside : ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk H)) :
    ∃ L R : Plane ≃ₜ Plane,
      homeomorphicClosedDisk L ∪ homeomorphicClosedDisk R = homeomorphicClosedDisk H ∧
      frontier (homeomorphicClosedDisk L) = A ∪ range path ∧
      frontier (homeomorphicClosedDisk R) = B ∪ range path ∧
      homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R = range path := by
  let E := homeomorphicClosedDisk H
  let P := range path
  have pMeet : P ∩ (A ∪ B) = ({p,q} : Set Plane) :=
    (congrArg (P ∩ ·) rim).trans (properDiskArc_inter_frontier H path pBoundary qBoundary inside)
  have strict : P \ {p,q} ⊆ interior E := by
    rintro _ ⟨⟨t,rfl⟩,off⟩
    have first : t ≠ 0 := fun same => off (Or.inl (same ▸ path.source))
    have last : t ≠ 1 := fun same => off (Or.inr (same ▸ path.target))
    exact inside t (PlaneDrawing.inside_of_ne_endpoints first last)
  have cut := DirectedSimpleCycle.path_isArcBetween path simple
  obtain ⟨X,Y,parts,apart,xOpen,yOpen,xLive,yLive,xRim,yRim,xComp,yComp⟩ :=
    exists_JordanCrosscutCells H (rim.trans (homeomorphicClosedDisk_frontier_eq H))
      (Or.inl (homeomorphicClosedDisk_interior_eq H)) a b cut separate pMeet strict
  have Xinside : X ⊆ interior E := by
    intro u there
    have inParts : u ∈ interior E \ P := parts.symm ▸ (show u ∈ X ∪ Y from Or.inl there)
    exact inParts.1
  have Yinside : Y ⊆ interior E := by
    intro u there
    have inParts : u ∈ interior E \ P := parts.symm ▸ (show u ∈ X ∪ Y from Or.inr there)
    exact inParts.1
  have closedOut : IsClosed E := (homeomorphicClosedDisk_isCompact H).isClosed
  have closeX : closure X ⊆ E := closure_minimal (Xinside.trans interior_subset) closedOut
  have closeY : closure Y ⊆ E := closure_minimal (Yinside.trans interior_subset) closedOut
  have meets {J : Set Plane} (onRim : J ⊆ A ∪ B) : J ∩ P ⊆ ({p,q} : Set Plane) :=
    fun v hit => pMeet ▸ (show v ∈ P ∩ (A ∪ B) from ⟨hit.2,onRim hit.1⟩)
  have build {C V : Set Plane} (bound : C ⊆ A ∪ B)
      (i : Schoenflies.IsArcBetween (euclideanCoordinates '' C) (euclideanCoordinates p) (euclideanCoordinates q))
      (cOpen : IsOpen V) (cLive : V.Nonempty) (cRim : frontier V = C ∪ P)
      (inside : closure V ⊆ E) (cComp : ∀ x ∈ V, connectedComponentIn (interior E \ P) x = V) :
      ∃ K : Plane ≃ₜ Plane, homeomorphicClosedDisk K = closure V ∧
        frontier (homeomorphicClosedDisk K) = C ∪ P ∧ interior (homeomorphicClosedDisk K) = V := by
    obtain ⟨K,rimK⟩ := exists_diskChart_of_twoArcs i cut (meets bound)
    obtain ⟨v,hv⟩ := cLive
    have connected : IsPreconnected V := cComp v hv ▸ isPreconnected_connectedComponentIn
    have compact := (homeomorphicClosedDisk_isCompact H).of_isClosed_subset isClosed_closure inside
    have exactDisk := (closedRegion_eq_disk_of_frontier K compact cOpen connected ⟨v,hv⟩ rfl (cRim.trans rimK)).symm
    have onK : frontier (homeomorphicClosedDisk K) = C ∪ P := (homeomorphicClosedDisk_frontier_eq K).trans rimK.symm
    refine ⟨K,exactDisk,onK,?_⟩
    apply subset_antisymm
    · intro u inDisk
      by_contra off
      have inClosure : u ∈ closure V := exactDisk ▸ interior_subset inDisk
      have onFront : u ∈ frontier V := ⟨inClosure,fun within => off (interior_subset within)⟩
      exact (cRim.trans onK.symm ▸ onFront : u ∈ frontier (homeomorphicClosedDisk K)).2 inDisk
    · rw [exactDisk]
      exact cOpen.subset_interior_iff.mpr subset_closure
  obtain ⟨L,leftDisk,leftRim,leftInside⟩ := build subset_union_left a xOpen xLive xRim closeX xComp
  obtain ⟨R,rightDisk,rightRim,rightInside⟩ := build subset_union_right b yOpen yLive yRim closeY yComp
  have sparse := properDiskArc_nowhereDense H path simple pBoundary qBoundary inside
  have closedPath : IsClosed P := (isCompact_range path.continuous).isClosed
  have dense : Dense Pᶜ := interior_eq_empty_iff_dense_compl.mp (closedPath.isNowhereDense_iff.mp sparse)
  have cover : E ⊆ closure (X ∪ Y) := by
    change homeomorphicClosedDisk H ⊆ closure (X ∪ Y)
    rw [← homeomorphicClosedDisk_closure_interior H]
    exact closure_minimal (parts ▸ dense.open_subset_closure_inter isOpen_interior) isClosed_closure
  have exactCover : homeomorphicClosedDisk L ∪ homeomorphicClosedDisk R = E := by
    rw [leftDisk,rightDisk,← closure_union]
    exact subset_antisymm (closure_minimal (union_subset (Xinside.trans interior_subset) (Yinside.trans interior_subset)) closedOut) cover
  have overlapL : homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R ⊆ frontier (homeomorphicClosedDisk L) := by
    rintro u ⟨left,right⟩
    refine ⟨subset_closure left,?_⟩
    have against : closure Y ⊆ Xᶜ := closure_minimal (fun _ yy xx => Set.disjoint_left.mp apart xx yy)
      xOpen.isClosed_compl
    exact fun hit => against (rightDisk ▸ right) (leftInside ▸ hit)
  have overlapR : homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R ⊆ frontier (homeomorphicClosedDisk R) := by
    rintro u ⟨left,right⟩
    refine ⟨subset_closure right,?_⟩
    have against : closure X ⊆ Yᶜ := closure_minimal (fun _ xx yy => Set.disjoint_left.mp apart xx yy)
      yOpen.isClosed_compl
    exact fun hit => against (leftDisk ▸ left) (rightInside ▸ hit)
  refine ⟨L,R,exactCover,leftRim,rightRim,subset_antisymm ?_ ?_⟩
  · intro u inBoth
    rcases (leftRim ▸ overlapL inBoth : u ∈ A ∪ P) with onA | onP
    · rcases (rightRim ▸ overlapR inBoth : u ∈ B ∪ P) with onB | onP
      · rcases separate ⟨onA,onB⟩ with atP | atQ
        · exact atP.symm ▸ path.source_mem_range
        · exact (mem_singleton_iff.mp atQ).symm ▸ path.target_mem_range
      · exact onP
    · exact onP
  · intro u along
    have left := frontier_subset_closure (leftRim.symm ▸ (show u ∈ A ∪ P from Or.inr along))
    have right := frontier_subset_closure (rightRim.symm ▸ (show u ∈ B ∪ P from Or.inr along))
    exact ⟨(homeomorphicClosedDisk_isCompact L).isClosed.closure_subset left,
      (homeomorphicClosedDisk_isCompact R).isClosed.closure_subset right⟩

end PlanarHom.MultiGraph
