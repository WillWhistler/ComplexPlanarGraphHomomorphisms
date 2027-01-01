module

public import SymPlGH.Problem.Selected.SelectedForestRibbonDisk
public import SymPlGH.Problem.Placed.PlacedRibbonCapRows
public import SymPlGH.Problem.BasedRimArc
public import SymPlGH.Problem.Body.BodyRimSplice
public import SymPlGH.Problem.Measured.MeasuredEndSeamComplement

/-!
# Splice the original strip and terminal plate into a body contour

The two caps of the same original edge fix the contacts. The head
plate contributes the other outgoing darts in the order they are
met along the actual exposed arc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn BasedRimWord

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

private theorem mate_tail (d : Dart E) : (G.dartPair (d.1,!d.2)).1 = (G.dartPair d).2 := by
  rcases d with ⟨e,s⟩
  cases s <;> rfl

private theorem originalCut_mem_support (d : Dart E) : originalDartCutPoint C d ∈ D.support := by
  rcases d with ⟨e,s⟩
  cases s
  · exact Or.inr (mem_iUnion_of_mem e ⟨edgeCoreTargetTime C e,rfl⟩)
  · exact Or.inr (mem_iUnion_of_mem e ⟨edgeCoreSourceTime C e,rfl⟩)

private theorem oldCap_hits_support (d : Dart E)
    (stripSupport : D.support ∩ (S d.1).closedStrip = range (edgeCorePath C d.1)) :
    range ((S d.1).capArc d.2) ∩ D.support = {originalDartCutPoint C d} := by
  apply Subset.antisymm
  · rintro x ⟨⟨u,rfl⟩,onSupport⟩
    obtain ⟨t,atCap⟩ := stripSupport.subset
      ⟨onSupport,(S d.1).capArc_mem_closedStrip d.2 u⟩
    have pair : ((t : ℝ),0) = (if d.2 then 0 else 1,(S d.1).width*(2*(u : ℝ)-1)) :=
      (S d.1).chart.injective (((S d.1).axis t).trans atCap)
    have axes : (t : ℝ) = if d.2 then 0 else 1 := congrArg Prod.fst pair
    apply mem_singleton_iff.mpr
    rcases d with ⟨e,s⟩
    cases s
    · have last : t = 1 := Subtype.ext axes
      rw [← atCap,last,Path.target]
      rfl
    · have first : t = 0 := Subtype.ext axes
      rw [← atCap,first,Path.source]
      rfl
  · rintro x hit
    rw [mem_singleton_iff] at hit
    subst x
    exact ⟨⟨half,(S d.1).capArc_half d.2⟩,originalCut_mem_support C d⟩

private theorem freshHead_of_dart {T : SelectedSubgraph G} (d : Dart E)
    (tail : (G.dartPair d).1 ∈ T.vertices) (head : (G.dartPair d).2 ∉ T.vertices) :
    (G.dartPair d).2 ≠ (G.dartPair d).1 := fun h => head (h.symm ▸ tail)

private theorem childCap_exact (d : Dart E) (apart : (G.dartPair d).2 ≠ (G.dartPair d).1) :
    (S d.1).closedStrip ∩ (C (G.dartPair d).2).disk = range ((S d.1).capArc (!d.2)) := by
  rw [(S d.1).closedStrip_inter_vertexDisk]
  apply subset_antisymm
  · intro x hit
    obtain ⟨⟨s,atEnd⟩,onCap⟩ := mem_iUnion.mp hit
    have other : s = !d.2 := by
      rcases d with ⟨e,t⟩
      cases s <;> cases t
      · exact (apart atEnd.symm).elim
      · rfl
      · rfl
      · exact (apart atEnd.symm).elim
    exact other ▸ onCap
  · exact fun _ here => mem_iUnion_of_mem ⟨!d.2,mate_tail (G := G) d⟩ here

private theorem centerInside_child (d : Dart E) (P : Plane ≃ₜ Plane)
    (patch : homeomorphicClosedDisk P = (S d.1).closedStrip ∪ (C (G.dartPair d).2).disk) :
    originalDartCutPoint C (d.1,!d.2) ∈ interior (homeomorphicClosedDisk P) := by
  have inside := (S d.1).capArc_mem_interior_vertex_strip (!d.2) half half_inside
  rw [mate_tail (G := G) d,union_comm] at inside
  have read : (S d.1).capArc (!d.2) half = originalDartCutPoint C (d.1,!d.2) :=
    (S d.1).capArc_half (!d.2)
  rw [patch,← read]
  exact inside

private theorem on_child_arc_of_support (d : Dart E) (P : Plane ≃ₜ Plane)
    (patch : homeomorphicClosedDisk P = (S d.1).closedStrip ∪ (C (G.dartPair d).2).disk)
    (stripSupport : D.support ∩ (S d.1).closedStrip = range (edgeCorePath C d.1))
    (x : Plane) (onRim : x ∈ frontier (homeomorphicClosedDisk P)) (onSupport : x ∈ D.support) :
    x = originalDartCutPoint C d ∨
      ∃ a : Dart E, (G.dartPair a).1 = (G.dartPair d).2 ∧ a ≠ (d.1,!d.2) ∧ originalDartCutPoint C a = x := by
  by_cases onStrip : x ∈ (S d.1).closedStrip
  · obtain ⟨t,atX⟩ := stripSupport.subset ⟨onSupport,onStrip⟩
    have notInterior : ¬ Inside t := by
      intro proper
      apply onRim.2
      rw [← atX,← (S d.1).axis,patch]
      exact interior_mono subset_union_left (((S d.1).chart_mem_interior_strip_iff _ _).mpr
        ⟨proper,neg_lt_zero.mpr (S d.1).width_pos,(S d.1).width_pos⟩)
    have endTime : t = 0 ∨ t = 1 := by
      by_contra! no
      exact notInterior (inside_of_ne_endpoints no.1 no.2)
    have atEnds :
        x = originalDartCutPoint C d ∨ x = originalDartCutPoint C (d.1,!d.2) := by
      rcases d with ⟨e,s⟩
      rcases endTime with rfl | rfl
      · rw [Path.source] at atX
        cases s
        · exact Or.inr atX.symm
        · exact Or.inl atX.symm
      · rw [Path.target] at atX
        cases s
        · exact Or.inl atX.symm
        · exact Or.inr atX.symm
    rcases atEnds with tail | head
    · exact Or.inl tail
    · exact (onRim.2 (head.symm ▸ centerInside_child C S d P patch)).elim
  · have childRim : x ∈ frontier (C (G.dartPair d).2).disk := by
      have rimParts := frontier_union_subset (S d.1).closedStrip (C (G.dartPair d).2).disk
      rcases rimParts ((congrArg frontier patch).subset onRim) with stripRim | vertexRim
      · exact (onStrip ((wholeRibbonCell_isClosed S (.inr d.1)).closure_subset stripRim.1.1)).elim
      · exact vertexRim.2
    obtain ⟨⟨a,same⟩,read⟩ := (C (G.dartPair d).2).frontier_exact.subset ⟨onSupport,childRim⟩
    have cutPoint (v : V) (there : (G.dartPair a).1 = v) :
        D.dartPath a ((C v).cut ⟨a,there⟩) = originalDartCutPoint C a := by
      subst v
      rfl
    have atOriginal := (cutPoint _ same).symm.trans read
    refine Or.inr ⟨a,same,?_,atOriginal⟩
    intro aIsMate
    subst a
    exact onRim.2 (atOriginal ▸ centerInside_child C S d P patch)

private theorem child_port_stays_on_patch (d a : Dart E) (P : Plane ≃ₜ Plane)
    (patch : homeomorphicClosedDisk P = (S d.1).closedStrip ∪ (C (G.dartPair d).2).disk)
    (apart : (G.dartPair d).2 ≠ (G.dartPair d).1)
    (stripSupport : D.support ∩ (S d.1).closedStrip = range (edgeCorePath C d.1))
    (atHead : (G.dartPair a).1 = (G.dartPair d).2) (fresh : a ≠ (d.1,!d.2)) :
    originalDartCutPoint C a ∈ frontier (homeomorphicClosedDisk P) ∧
      originalDartCutPoint C a ∉ (S d.1).closedStrip := by
  let x := originalDartCutPoint C a
  let L := (C (G.dartPair d).2).disk
  let B := (S d.1).closedStrip
  have atRim : x ∈ frontier L := by
    have live := (C (G.dartPair a).1).cut_on_frontier ⟨a,rfl⟩
    change originalDartCutPoint C a ∈ frontier (C (G.dartPair a).1).disk at live
    exact (congrArg (fun v => frontier (C v).disk) atHead).subset live
  have atL : x ∈ L := (homeomorphicClosedDisk_isCompact (C (G.dartPair d).2).chart).isClosed.closure_subset atRim.1
  have xOff : x ∉ B := by
    intro inB
    have onCap : x ∈ range ((S d.1).capArc (!d.2)) := (childCap_exact C S d apart).subset ⟨inB,atL⟩
    have atMate : x = originalDartCutPoint C (d.1,!d.2) := mem_singleton_iff.mp
      ((oldCap_hits_support C S (d.1,!d.2) stripSupport).subset ⟨onCap,originalCut_mem_support C a⟩)
    exact fresh (originalDartCutPoint_injective C atMate)
  refine ⟨⟨subset_closure (patch.symm.subset (Or.inr atL)),?_⟩,xOff⟩
  intro inside
  apply atRim.2
  apply interior_maximal (t := interior (homeomorphicClosedDisk P) ∩ Bᶜ) ?_
    (isOpen_interior.inter ((wholeRibbonCell_isClosed S (.inr d.1)).isOpen_compl)) ⟨inside,xOff⟩
  rintro p ⟨inPatch,offB⟩
  exact (patch.subset (interior_subset inPatch)).resolve_left offB

/-- The measured exposed arc of the original branch strip and
its head plate. The connector follows the same original strip
as the edge whose end is consumed in the parent contour. -/
structure OriginalRibbonBranch (d : Dart E) (child : List (Dart E)) where
  chart : Plane ≃ₜ Plane
  region : homeomorphicClosedDisk chart = (S d.1).closedStrip ∪ (C (G.dartPair d).2).disk
  start : Plane
  finish : Plane
  arc : OrderedRedexBoundaryArc D.support (originalDartCutPoint C ∘ child.get) start finish
  rim : frontier (homeomorphicClosedDisk chart) = range arc.path ∪ range ((S d.1).capArc d.2)
  contacts : range arc.path ∩ range ((S d.1).capArc d.2) = {start,finish}
  ports : ∀ a, a ∈ child ↔ (G.dartPair a).1 = (G.dartPair d).2 ∧ a ≠ (d.1,!d.2)

/-- The sewn contour reads the old cap and the three literal pieces
through their original parameters. -/
theorem exists_selectedRibbon_attachMeasuredWithBranchAndRead [Finite E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (stripSupport : ∀ e, D.support ∩ (S e).closedStrip = range (edgeCorePath C e))
    (T : SelectedSubgraph G) (d : Dart E)
    (tail : (G.dartPair d).1 ∈ T.vertices) (head : (G.dartPair d).2 ∉ T.vertices)
    (H : Plane ≃ₜ Plane) (old : homeomorphicClosedDisk H = selectedRibbon C S T)
    {base : Plane} {front back : List (Dart E)}
    (W : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk H))
      base (front ++ d :: back))
    (offBase : base ∉ range ((S d.1).capArc d.2)) :
    ∃ (L : Plane ≃ₜ Plane) (child : List (Dart E)) (branch : OriginalRibbonBranch C S d child)
      (N : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk L))
        base ((front ++ child) ++ back)),
      homeomorphicClosedDisk L = selectedRibbon C S (T.attachOccurrence d.1) ∧
      ∃ u v : I, (0 : I) < u ∧ u < v ∧ v < 1 ∧
        branch.start = W.path u ∧ branch.finish = W.path v ∧
        range ((S d.1).capArc d.2) = W.path '' Icc u v ∧
        (∀ t : I, Inside t → ∃ s ∈ Ioo u v, W.path s = (S d.1).capArc d.2 t) ∧
        homeomorphicClosedDisk H ∩ homeomorphicClosedDisk branch.chart = W.path '' Icc u v ∧
        (∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter false t)) =
          W.path.subpath 0 u t) ∧
        (∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter true t)) = branch.arc.path t) ∧
        (∀ t : I, N.path (PlaneDrawing.halfParameter true t) = W.path.subpath v 1 t) := by
  classical
  let p := originalDartCutPoint C
  let cap := (S d.1).capArc d.2
  obtain ⟨P,patch,join,joined⟩ := exists_selectedRibbon_branchDisk C S verticesApart stripsApart T d tail head H old
  have thin : interior (range cap) = ∅ := by
    have onPlate : range cap ⊆ frontier (C (G.dartPair d).1).disk :=
      range_subset_iff.mpr ((S d.1).capArc_on_frontier d.2)
    exact Subset.antisymm
      ((interior_mono onPlate).trans (interior_frontier (homeomorphicClosedDisk_isCompact _).isClosed).le)
      (empty_subset _)
  have capOn := thinDiskIntersection_subset_frontiers H P join thin
  obtain ⟨u,v,uPos,uv,vShort,capRead,interiorMeasure⟩ :=
    W.exists_arc_interval cap ((S d.1).capArc_injective d.2) (capOn.trans inter_subset_left) offBase
  obtain ⟨centre,hCentre,readCentre⟩ := interiorMeasure half half_inside
  have atConnector : W.time (cutIndex front back d) ∈ Ioo u v := by
    have reads : W.path centre = p ((front ++ d :: back).get (cutIndex front back d)) :=
      readCentre.trans (((S d.1).capArc_half d.2).trans (congrArg p (cutIndex_get ..).symm))
    rw [← W.eq_time_of_port _ reads]
    exact hCentre
  have onlyConnector : W.path '' Icc u v ∩ D.support ⊆ {p d} :=
    capRead ▸ (oldCap_hits_support C S d (stripSupport d.1)).subset
  have capArc := DirectedSimpleCycle.path_isArcBetween (W.path.subpath u v)
    (W.subpath_injective uv (Or.inl vShort))
  rw [W.path.range_subpath_of_le u v uv.le,← capRead] at capArc
  obtain ⟨arc,simple,boundary,contacts⟩ :=
    exists_diskFrontierComplementPath P capArc (capOn.trans inter_subset_right)
  have tipsOff (t : I) (tip : t = u ∨ t = v) : W.path t ∉ D.support := by
    intro on
    have placed : t ∈ Icc u v := by
      rcases tip with rfl | rfl
      · exact ⟨le_rfl,uv.le⟩
      · exact ⟨uv.le,le_rfl⟩
    have same := mem_singleton_iff.mp (onlyConnector ⟨⟨t,placed,rfl⟩,on⟩)
    have atMark := W.eq_time_of_port (cutIndex front back d)
      (same.trans (congrArg p (cutIndex_get ..).symm))
    rcases tip with first | last
    · exact atConnector.1.ne (first.symm.trans atMark)
    · exact atConnector.2.ne' (last.symm.trans atMark)
  let w := (G.dartPair d).2
  let _ : Fintype (Dart E) := Fintype.ofFinite _
  let names : Finset (Dart E) :=
    Finset.univ.filter (fun a => (G.dartPair a).1 = w ∧ a ≠ (d.1,!d.2))
  have in_names (a : Dart E) : a ∈ names ↔ (G.dartPair a).1 = w ∧ a ≠ (d.1,!d.2) := by simp [names]
  have onArc : range arc ∩ D.support = p '' (names : Set (Dart E)) := by
    apply Subset.antisymm
    · rintro x ⟨hit,support⟩
      have rim : x ∈ frontier (homeomorphicClosedDisk P) := boundary.subset (Or.inl hit)
      rcases on_child_arc_of_support C S d P patch (stripSupport d.1) x rim support with rfl | ⟨a,atW,different,rfl⟩
      · have inCap : p d ∈ range cap := ⟨half,(S d.1).capArc_half d.2⟩
        have endp := contacts.subset ⟨hit,inCap⟩
        rcases mem_insert_iff.mp endp with atU | atV
        · exact (tipsOff u (Or.inl rfl) (atU ▸ support)).elim
        · exact (tipsOff v (Or.inr rfl) ((mem_singleton_iff.mp atV) ▸ support)).elim
      · exact ⟨a,(in_names a).mpr ⟨atW,different⟩,rfl⟩
    · rintro x ⟨a,inA,rfl⟩
      obtain ⟨atW,different⟩ := (in_names a).mp inA
      obtain ⟨onRim,offStrip⟩ := child_port_stays_on_patch C S d a P patch
        (freshHead_of_dart d tail head) (stripSupport d.1) atW different
      have split : p a ∈ range arc ∪ range cap := boundary.symm.subset onRim
      refine ⟨split.resolve_right (fun ⟨t,here⟩ => offStrip ?_),originalCut_mem_support C a⟩
      change p a ∈ (S d.1).closedStrip
      rw [← here]
      exact (S d.1).capArc_mem_closedStrip d.2 t
  obtain ⟨child,branch,_distinct,childNames,branchRead⟩ :=
    OrderedRedexBoundaryArc.exists_of_finite_name_image arc simple names (originalDartCutPoint_injective C).injOn
      onArc (tipsOff u (Or.inl rfl)) (tipsOff v (Or.inr rfl))
  have branchBoundary : frontier (homeomorphicClosedDisk P) = range branch.path ∪ W.path '' Icc u v := by
    rw [branchRead,← capRead,boundary]
  have branchContact : range branch.path ∩ W.path '' Icc u v ⊆ {W.path u,W.path v} := by
    rw [branchRead,← capRead,contacts]
  obtain ⟨L,shape,N,firstRead,branchReadN,lastRead⟩ :=
    W.exists_graft_at_measured_cut uPos uv vShort atConnector onlyConnector branch branchBoundary
      (join.trans capRead) branchContact
  have onPatch : frontier (homeomorphicClosedDisk P) = range branch.path ∪ range cap := by
    rw [branchRead]
    exact boundary.symm
  have patchContacts : range branch.path ∩ range cap = {W.path u,W.path v} := by
    rw [branchRead]
    exact contacts
  let B : OriginalRibbonBranch C S d child :=
    ⟨P,patch,W.path u,W.path v,branch,onPatch,patchContacts,fun a => (childNames a).trans (in_names a)⟩
  exact ⟨L,child,B,N,shape.trans joined.symm,u,v,uPos,uv,vShort,rfl,rfl,capRead,interiorMeasure,
    join.trans capRead,firstRead,branchReadN,lastRead⟩

end PlanarHom.MultiGraph.PlaneDrawing
