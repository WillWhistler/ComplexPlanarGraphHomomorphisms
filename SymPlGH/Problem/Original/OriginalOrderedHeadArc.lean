module

public import SymPlGH.Problem.Original.OriginalStripRailGeometry
public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing

/-!
# The exposed original branch with its actual head order

The two rails follow the literal original strip. Between them the
exposed arc reads the oriented complement of the incoming head cap.
The whole arc and the unused tail cap form the exact branch rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set Metric unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane}

variable (S : ExactDrawingEdgeStrip C e R)

private theorem twoCaps_apart (s : Bool) :
    Disjoint (range (S.capArc s)) (range (S.capArc (!s))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨u,same⟩
  rw [S.capArc_coordinates,S.capArc_coordinates] at same
  have atEnds := congrArg Prod.fst (S.chart.injective same)
  cases s <;> norm_num [capPosition] at atEnds

private theorem cap_middle_ne_tip (s high : Bool) :
    S.capArc s half ≠ S.stripTip s high := by
  intro same
  have clock := S.capArc_injective s same
  cases high
  · exact (show (0 : I) < half from half_inside.1).ne' clock
  · exact (show half < (1 : I) from half_inside.2).ne clock

private alias rail_clock_strict := PlanarHom.Polygonal.Chain.halfParameter_strictMono

/-- The original rail, measured head complement, and return rail
give the complete ordered branch outside the original tail cap. -/
theorem exists_originalOrderedHeadArc {n : ℕ} {ports : Fin n → Plane}
    (s high : Bool) (nonloop : G.src e ≠ G.dst e)
    (A : OrderedRedexBoundaryArc D.support ports
      (S.stripTip (!s) high) (S.stripTip (!s) (!high)))
    (headRim : frontier (C (G.dartPair (e,!s)).1).disk = range A.path ∪ range (S.capArc (!s)))
    (headContacts : range A.path ∩ range (S.capArc (!s)) ⊆ {S.stripTip (!s) high,S.stripTip (!s) (!high)})
    (trace : D.support ∩ S.closedStrip = range (edgeCorePath C e))
    (P : Plane ≃ₜ Plane) (patch : homeomorphicClosedDisk P = S.closedStrip ∪ (C (G.dartPair (e,!s)).1).disk) :
    ∃ B : OrderedRedexBoundaryArc D.support ports (S.stripTip s high) (S.stripTip s (!high)),
      frontier (homeomorphicClosedDisk P) = range B.path ∪ range (S.capArc s) ∧
      range B.path ∩ range (S.capArc s) ⊆ {S.stripTip s high,S.stripTip s (!high)} := by
  let head := (C (G.dartPair (e,!s)).1).chart
  let forth := S.originalRail s high
  let back := (S.originalRail s (!high)).symm
  let capBack := (S.originalCapPath s (!high)).cast rfl (congrArg (S.stripTip s) (Bool.not_not high).symm)
  have forthRange : range forth = range (S.sideArc high) := S.originalRail_range s high
  have backRange : range back = range (S.sideArc (!high)) :=
    (Path.symm_range _).trans (S.originalRail_range s (!high))
  have capBackRange : range capBack = range (S.capArc s) := S.originalCapPath_range s (!high)
  have bothRails : Disjoint (range forth) (range back) := by
    rw [forthRange,backRange]
    exact S.range_sideArc_apart high
  have forthSimple : Function.Injective forth := S.originalRail_simple s high
  have backSimple : Function.Injective back :=
    (S.originalRail_simple s (!high)).comp unitInterval.symm_involutive.injective
  have capSimple : Function.Injective capBack := S.originalCapPath_simple s (!high)
  have onHead : range A.path ⊆ homeomorphicClosedDisk head :=
    fun _ hit => (homeomorphicClosedDisk_isCompact head).isClosed.closure_subset (headRim.symm.subset (Or.inl hit)).1
  have capSeam : S.closedStrip ∩ homeomorphicClosedDisk head = range (S.capArc (!s)) :=
    S.inter_owner_eq_cap (!s) nonloop
  have railHead (b : Bool) {p : Plane} (rail : p ∈ range (S.sideArc b)) (atHead : p ∈ range A.path) :
      p = S.stripTip (!s) b := by
    have onStrip : p ∈ S.closedStrip := by
      obtain ⟨t,rfl⟩ := rail
      exact ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := C) (R := fun _ => R) S b t
    exact mem_singleton_iff.mp ((S.range_sideArc_inter_capArc (!s) b).subset
      ⟨rail,capSeam.subset ⟨onStrip,onHead atHead⟩⟩)
  have headOffTail : Disjoint (range A.path) (range (S.capArc s)) := by
    apply Set.disjoint_left.mpr
    rintro p atHead atTail
    have onStrip : p ∈ S.closedStrip := by
      obtain ⟨t,rfl⟩ := atTail
      exact ExactDrawingEdgeStrip.capArc_mem_closedStrip (C := C) (R := fun _ => R) S s t
    exact Set.disjoint_left.mp (S.twoCaps_apart s) atTail (capSeam.subset ⟨onStrip,onHead atHead⟩)
  let out := (back.trans capBack).trans forth
  have stripOutside : range out = (range back ∪ range capBack) ∪ range forth := by
    simp only [out,Path.trans_range]
  have outSimple : Function.Injective out := by
    apply Polygonal.path_trans_injective
    · apply Polygonal.path_trans_injective back capBack backSimple capSimple
      intro p onB onC
      exact mem_singleton_iff.mp ((S.range_sideArc_inter_capArc s (!high)).subset
        ⟨backRange.subset onB,capBackRange.subset onC⟩)
    · exact forthSimple
    · intro p onBC onF
      rw [Path.trans_range] at onBC
      rcases onBC with onB | onC
      · exact (Set.disjoint_left.mp bothRails onF onB).elim
      · exact mem_singleton_iff.mp ((S.range_sideArc_inter_capArc s high).subset
          ⟨forthRange.subset onF,capBackRange.subset onC⟩)
  have stripRim : frontier (homeomorphicClosedDisk S.diskChart) = range out ∪ range (S.capArc (!s)) := by
    rw [← S.closedStrip_eq_disk,S.frontier_strip_eq_caps_sides,stripOutside,backRange,capBackRange,forthRange]
    ext p
    simp only [mem_union,mem_iUnion]
    cases s <;> cases high <;> simp only [Bool.exists_bool, Bool.not_false,Bool.not_true] <;> tauto
  have outMeet : range A.path ∩ range out ⊆ {S.stripTip (!s) high,S.stripTip (!s) (!high)} := by
    rw [stripOutside]
    rintro p ⟨onA,(onB | onC) | onF⟩
    · exact Or.inr (mem_singleton_iff.mpr (railHead _ (backRange.subset onB) onA))
    · exact (Set.disjoint_left.mp headOffTail onA (capBackRange.subset onC)).elim
    · exact Or.inl (railHead _ (forthRange.subset onF) onA)
  have seamInterior : (range (S.capArc (!s)) \ (range A.path ∪ range out)).Nonempty := by
    let p := S.capArc (!s) half
    have onCap : p ∈ range (S.capArc (!s)) := mem_range_self half
    refine ⟨p,onCap,?_⟩
    rw [stripOutside]
    rintro (onA | (onB | onC) | onF)
    · rcases mem_insert_iff.mp (headContacts ⟨onA,onCap⟩) with first | last
      · exact S.cap_middle_ne_tip _ _ first
      · exact S.cap_middle_ne_tip _ _ (mem_singleton_iff.mp last)
    · exact S.cap_middle_ne_tip _ _ (mem_singleton_iff.mp
        ((S.range_sideArc_inter_capArc (!s) (!high)).subset ⟨backRange.subset onB,onCap⟩))
    · exact Set.disjoint_left.mp (S.twoCaps_apart s) (capBackRange.subset onC) onCap
    · exact S.cap_middle_ne_tip _ _ (mem_singleton_iff.mp
        ((S.range_sideArc_inter_capArc (!s) high).subset ⟨forthRange.subset onF,onCap⟩))
  have outArc : Schoenflies.IsArcBetween (euclideanCoordinates '' range out)
      (euclideanCoordinates (S.stripTip (!s) high)) (euclideanCoordinates (S.stripTip (!s) (!high))) := by
    rw [← Path.symm_range out]
    exact DirectedSimpleCycle.path_isArcBetween out.symm (outSimple.comp unitInterval.symm_involutive.injective)
  obtain ⟨L,placed,rim⟩ := exists_gluedDisk_of_sharedBoundary head S.diskChart
    (DirectedSimpleCycle.path_isArcBetween A.path A.simple) outArc outMeet headRim stripRim
    (by rw [inter_comm,← S.closedStrip_eq_disk]; exact capSeam) seamInterior
  let outside := (forth.trans A.path).trans back
  have outsideSimple : Function.Injective outside := by
    apply Polygonal.path_trans_injective
    · exact Polygonal.path_trans_injective forth A.path forthSimple A.simple
        (fun _ onF onA => railHead _ (forthRange.subset onF) onA)
    · exact backSimple
    · intro p onFA onB
      rw [Path.trans_range] at onFA
      rcases onFA with onF | onA
      · exact (Set.disjoint_left.mp bothRails onF onB).elim
      · exact railHead _ (backRange.subset onB) onA
  have outsideRead : range outside = (range forth ∪ range A.path) ∪ range back := by
    simp only [outside,Path.trans_range]
  have cover : frontier (homeomorphicClosedDisk P) = range outside ∪ range (S.capArc s) := by
    have equal : homeomorphicClosedDisk P = homeomorphicClosedDisk L := by
      rw [patch,placed,← S.closedStrip_eq_disk,union_comm]
    rw [equal,homeomorphicClosedDisk_frontier_eq,rim,outsideRead,stripOutside,capBackRange]
    ext p
    simp only [mem_union]
    tauto
  have noForth : range forth ∩ D.support = ∅ := by
    rw [forthRange,disjoint_iff_inter_eq_empty.mp (S.range_sideArc_off_support high trace)]
  have noBack : range back ∩ D.support = ∅ := by
    rw [backRange,disjoint_iff_inter_eq_empty.mp (S.range_sideArc_off_support (!high) trace)]
  have support : range outside ∩ D.support = range ports := by
    rw [outsideRead,union_inter_distrib_right,union_inter_distrib_right,noForth,noBack,
      empty_union,union_empty,A.exactPorts]
  let time (i : Fin n) := halfParameter false (halfParameter true (A.time i))
  refine ⟨⟨outside,outsideSimple,time,
    fun i => halfParameter_inside false (halfParameter_inside true (A.inside i)),
    (rail_clock_strict false).comp ((rail_clock_strict true).comp A.order),?_,support⟩,cover,?_⟩
  · intro i
    change ((forth.trans A.path).trans back) (halfParameter false (halfParameter true (A.time i))) = _
    rw [Polygonal.trans_left_half,Polygonal.trans_right_half,A.atPort]
  · change range outside ∩ range (S.capArc s) ⊆ _
    rw [outsideRead]
    rintro p ⟨(onF | onA) | onB,onC⟩
    · exact Or.inl (mem_singleton_iff.mp ((S.range_sideArc_inter_capArc s high).subset ⟨forthRange.subset onF,onC⟩))
    · exact (Set.disjoint_left.mp headOffTail onA onC).elim
    · exact Or.inr ((S.range_sideArc_inter_capArc s (!high)).subset ⟨backRange.subset onB,onC⟩)

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
