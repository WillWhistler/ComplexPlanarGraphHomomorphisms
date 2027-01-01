module

public import SymPlGH.Problem.JordanCrosscutCells

/-!
# Sew closed disk patches along a common boundary

The exposed boundary of the union is the pair of outer arcs.
The shared seam has open neighbourhoods covered by the two
opposite disk sides.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric Filter

/-- The open side of an ambient disk chart is its interior. -/
theorem homeomorphicClosedDisk_interior_eq (H : Plane ≃ₜ Plane) :
    interior (homeomorphicClosedDisk H) = H '' ball (0 : Plane) 1 := by
  change interior (H '' closedBall 0 1) = H '' ball 0 1
  rw [← H.image_interior,interior_closedBall']

/-- The disk is the closure of its open chart side. -/
theorem homeomorphicClosedDisk_closure_interior (H : Plane ≃ₜ Plane) :
    closure (interior (homeomorphicClosedDisk H)) = homeomorphicClosedDisk H := by
  rw [homeomorphicClosedDisk_interior_eq,← H.image_closure,closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
  rfl

/-- The entire chart circle is precisely the disk frontier. -/
theorem homeomorphicClosedDisk_frontier_eq (H : Plane ≃ₜ Plane) :
    frontier (homeomorphicClosedDisk H) = H '' sphere (0 : Plane) 1 := by
  change frontier (H '' closedBall 0 1) = H '' sphere 0 1
  rw [← H.image_frontier,frontier, isClosed_closedBall.closure_eq,interior_closedBall',closedBall_sdiff_ball]

/-- A compact closed region with a Jordan boundary and a connected
open interior is the closed disk of the same ambient chart. -/
theorem closedRegion_eq_disk_of_frontier (H : Plane ≃ₜ Plane) {K U : Set Plane}
    (compact : IsCompact K) (openU : IsOpen U) (connU : IsPreconnected U)
    (nonemptyU : U.Nonempty) (closes : closure U = K)
    (boundary : frontier U = H '' sphere (0 : Plane) 1) :
    K = homeomorphicClosedDisk H := by
  let rim := H '' sphere (0 : Plane) 1
  let inner := H '' ball (0 : Plane) 1
  let outer := (homeomorphicClosedDisk H)ᶜ
  obtain ⟨iOpen,oOpen,iConn,oConn,apart,cover,near⟩ := homeomorphicClosedDisk_boundarySides H
  obtain ⟨z,inside⟩ := nonemptyU
  have offRim : U ⊆ rimᶜ := by
    intro p inU boundaryPoint
    have onFrontier : p ∈ frontier U := boundary.symm ▸ boundaryPoint
    rw [frontier,openU.interior_eq] at onFrontier
    exact onFrontier.2 inU
  have same := PlaneDrawing.component_eq_of_retained_frontier openU connU offRim boundary.le inside
  have which : z ∈ inner ∪ outer := cover ▸ offRim inside
  rcases which with inInner | inOuter
  · have read := PlaneDrawing.component_eq_of_retained_frontier iOpen iConn
      (by rw [cover]; exact subset_union_left)
      (DirectedSimpleCycle.frontier_eq_of_openSides iOpen oOpen apart cover (fun _ h => (near h).1)).le inInner
    rw [← closes,← same,read]
    exact (congrArg closure (homeomorphicClosedDisk_interior_eq H).symm).trans
      (homeomorphicClosedDisk_closure_interior H)
  · have swapped : rimᶜ = outer ∪ inner := cover.trans (union_comm _ _)
    have read := PlaneDrawing.component_eq_of_retained_frontier oOpen oConn
      (by rw [swapped]; exact subset_union_left)
      (DirectedSimpleCycle.frontier_eq_of_openSides oOpen iOpen apart.symm swapped (fun _ h => (near h).2)).le inOuter
    have covers : K ∪ homeomorphicClosedDisk H = univ := by
      have all : (homeomorphicClosedDisk H)ᶜ ⊆ K := by
        rw [← read,same,← closes]
        exact subset_closure
      exact Set.Subset.antisymm (subset_univ _) (fun p _ => by
        by_cases h : p ∈ homeomorphicClosedDisk H
        · exact Or.inr h
        · exact Or.inl (all h))
    have compactAll : IsCompact (univ : Set Plane) := covers ▸ compact.union (homeomorphicClosedDisk_isCompact H)
    exact ((not_compactSpace_iff (X := Plane)).mpr inferInstance (isCompact_univ_iff.mp compactAll)).elim

/-- Gluing two closed disk patches along their shared seam
keeps the outer boundary as the same two embedded arcs. -/
theorem exists_gluedDisk_of_sharedBoundary (H₁ H₂ : Plane ≃ₜ Plane)
    {A B S : Set Plane} {p q : Plane}
    (a : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q))
    (b : Schoenflies.IsArcBetween (euclideanCoordinates '' B) (euclideanCoordinates p) (euclideanCoordinates q))
    (meetRims : A ∩ B ⊆ ({p,q} : Set Plane))
    (first : frontier (homeomorphicClosedDisk H₁) = A ∪ S)
    (second : frontier (homeomorphicClosedDisk H₂) = B ∪ S)
    (seam : homeomorphicClosedDisk H₁ ∩ homeomorphicClosedDisk H₂ = S)
    (innerSeam : (S \ (A ∪ B)).Nonempty) :
    ∃ H : Plane ≃ₜ Plane,
      homeomorphicClosedDisk H = homeomorphicClosedDisk H₁ ∪ homeomorphicClosedDisk H₂ ∧
      H '' sphere (0 : Plane) 1 = A ∪ B := by
  let K₁ := homeomorphicClosedDisk H₁
  let K₂ := homeomorphicClosedDisk H₂
  let I₁ := interior K₁
  let I₂ := interior K₂
  let K := K₁ ∪ K₂
  let J := A ∪ B
  let U := K \ J
  obtain ⟨H,circle⟩ := exists_diskChart_of_twoArcs a b meetRims
  have firstClosed : IsClosed K₁ := (homeomorphicClosedDisk_isCompact H₁).isClosed
  have secondClosed : IsClosed K₂ := (homeomorphicClosedDisk_isCompact H₂).isClosed
  have bothClosed : IsClosed K := firstClosed.union secondClosed
  have firstFront : frontier K₁ ⊆ K₁ := by rw [frontier,firstClosed.closure_eq]; exact sdiff_subset
  have secondFront : frontier K₂ ⊆ K₂ := by rw [frontier,secondClosed.closure_eq]; exact sdiff_subset
  have jClosed : IsClosed J := by
    change IsClosed (A ∪ B)
    rw [circle]
    exact H.isClosedMap _ isClosed_sphere
  have jSubset : J ⊆ K := by
    rintro z (onA | onB)
    · have hits : z ∈ frontier K₁ := first.symm ▸ (Or.inl onA : z ∈ A ∪ S)
      exact Or.inl (firstFront hits)
    · have hits : z ∈ frontier K₂ := second.symm ▸ (Or.inl onB : z ∈ B ∪ S)
      exact Or.inr (secondFront hits)
  have seamFirst : S ⊆ frontier K₁ := by rw [first]; exact subset_union_right
  have seamSecond : S ⊆ frontier K₂ := by rw [second]; exact subset_union_right
  have opposite (z : Plane) (r : z ∈ I₂) : z ∉ K₁ :=
    fun q => (seamSecond (seam ▸ ⟨q,interior_subset r⟩)).2 r
  have offA (z : Plane) (r : z ∈ I₁) : z ∉ J := by
    rintro (onA | onB)
    · exact (show z ∈ frontier K₁ from first.symm ▸ (Or.inl onA : z ∈ A ∪ S)).2 r
    · have inK₂ : z ∈ K₂ := secondFront (second.symm ▸ (Or.inl onB : z ∈ B ∪ S))
      exact (seamFirst (seam ▸ ⟨interior_subset r,inK₂⟩)).2 r
  have offB (z : Plane) (r : z ∈ I₂) : z ∉ J := by
    rintro (onA | onB)
    · have hits : z ∈ frontier K₁ := first.symm ▸ (Or.inl onA : z ∈ A ∪ S)
      exact opposite z r (firstFront hits)
    · exact (show z ∈ frontier K₂ from second.symm ▸ (Or.inl onB : z ∈ B ∪ S)).2 r
  have k₁Near : closure I₁ = K₁ := homeomorphicClosedDisk_closure_interior H₁
  have k₂Near : closure I₂ = K₂ := homeomorphicClosedDisk_closure_interior H₂
  have i₁in : I₁ ⊆ U := fun z h => ⟨Or.inl (interior_subset h),offA z h⟩
  have i₂in : I₂ ⊆ U := fun z h => ⟨Or.inr (interior_subset h),offB z h⟩
  have uDecomp : U = (I₁ ∪ (S \ J)) ∪ (I₂ ∪ (S \ J)) := by
    refine Set.Subset.antisymm ?_ (union_subset (union_subset i₁in ?_) (union_subset i₂in ?_))
    · rintro z ⟨inK,off⟩
      rcases inK with inFirst | inSecond
      · by_cases atInner : z ∈ I₁
        · exact Or.inl (Or.inl atInner)
        · have atSeam : z ∈ A ∪ S := first ▸ ⟨subset_closure inFirst,atInner⟩
          exact Or.inl (Or.inr ⟨atSeam.resolve_left (fun h => off (Or.inl h)),off⟩)
      · by_cases atInner : z ∈ I₂
        · exact Or.inr (Or.inl atInner)
        · have atSeam : z ∈ B ∪ S := second ▸ ⟨subset_closure inSecond,atInner⟩
          exact Or.inr (Or.inr ⟨atSeam.resolve_left (fun h => off (Or.inr h)),off⟩)
    all_goals
      rintro z ⟨onS,offJ⟩
      have inBoth : z ∈ K₁ ∩ K₂ := seam.symm ▸ onS
      exact ⟨Or.inl inBoth.1,offJ⟩
  have localAtSeam (z : Plane) (atSeam : z ∈ S \ J) : ∃ N, N ⊆ U ∧ IsOpen N ∧ z ∈ N := by
    obtain ⟨V,vOpen,centre,window,_,conn⟩ := exists_homeomorphicDiskLocalSides H₁ jClosed.isOpen_compl atSeam.2
    have inK₂ : z ∈ K₂ := (show z ∈ K₁ ∩ K₂ from seam.symm ▸ atSeam.1).2
    have nearI₂ : z ∈ closure I₂ := k₂Near.symm ▸ inK₂
    obtain ⟨w,inV,inI₂⟩ := mem_closure_iff.mp nearI₂ V vOpen centre
    have away : V ∩ K₁ᶜ ⊆ (frontier K₂)ᶜ := by
      rintro u ⟨atV,offK⟩ onRim
      have side : u ∈ B ∪ S := second ▸ onRim
      exact side.elim (fun hit => window atV (Or.inr hit))
        (fun atS => offK (show u ∈ K₁ ∩ K₂ from seam.symm ▸ atS).1)
    have on_cell : connectedComponentIn (frontier K₂)ᶜ w = I₂ :=
      PlaneDrawing.component_eq_of_retained_frontier isOpen_interior
        (by rw [homeomorphicClosedDisk_interior_eq]; exact (convex_ball _ _).isPreconnected.image _ H₂.continuous.continuousOn)
        (fun x (h : x ∈ interior K₂) (f : x ∈ frontier K₂) => f.2 h) (by rw [isOpen_interior.frontier_eq,k₂Near,frontier,secondClosed.closure_eq]) inI₂
    have keep : V ∩ K₁ᶜ ⊆ I₂ := on_cell ▸ conn.subset_connectedComponentIn ⟨inV,opposite w inI₂⟩ away
    refine ⟨V,?_,vOpen,centre⟩
    intro u atV
    refine ⟨?_,window atV⟩
    by_cases inFirst : u ∈ K₁
    · exact Or.inl inFirst
    · exact Or.inr (interior_subset (keep ⟨atV,inFirst⟩))
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z atU
    have there : z ∈ (I₁ ∪ (S \ J)) ∪ (I₂ ∪ (S \ J)) := uDecomp ▸ atU
    have atJoin (marked : z ∈ S \ J) : U ∈ nhds z := by
      obtain ⟨N,sub,openN,here⟩ := localAtSeam z marked
      exact mem_of_superset (openN.mem_nhds here) sub
    rcases there with (i | s) | (i | s)
    · exact mem_of_superset (isOpen_interior.mem_nhds i) i₁in
    · exact atJoin s
    · exact mem_of_superset (isOpen_interior.mem_nhds i) i₂in
    · exact atJoin s
  obtain ⟨contact,atContact⟩ := innerSeam
  have conn₁ : IsPreconnected (I₁ ∪ (S \ J)) := by
    have basis : IsPreconnected I₁ := by
      change IsPreconnected (interior (homeomorphicClosedDisk H₁))
      rw [homeomorphicClosedDisk_interior_eq]
      exact (convex_ball _ _).isPreconnected.image _ H₁.continuous.continuousOn
    apply basis.subset_closure subset_union_left
    rw [k₁Near]
    exact union_subset interior_subset (fun z here => (show z ∈ K₁ ∩ K₂ from seam.symm ▸ here.1).1)
  have conn₂ : IsPreconnected (I₂ ∪ (S \ J)) := by
    have basis : IsPreconnected I₂ := by
      change IsPreconnected (interior (homeomorphicClosedDisk H₂))
      rw [homeomorphicClosedDisk_interior_eq]
      exact (convex_ball _ _).isPreconnected.image _ H₂.continuous.continuousOn
    apply basis.subset_closure subset_union_left
    rw [k₂Near]
    exact union_subset interior_subset (fun z here => (show z ∈ K₁ ∩ K₂ from seam.symm ▸ here.1).2)
  have connU : IsPreconnected U := uDecomp.symm ▸ conn₁.union contact (Or.inr atContact) (Or.inr atContact) conn₂
  have nonemptyU : U.Nonempty := ⟨contact,uDecomp.symm ▸ (Or.inl (Or.inr atContact) :
    contact ∈ (I₁ ∪ (S \ J)) ∪ (I₂ ∪ (S \ J)))⟩
  have closes : closure U = K := by
    refine Set.Subset.antisymm (closure_minimal sdiff_subset bothClosed) ?_
    exact union_subset (k₁Near ▸ closure_mono i₁in) (k₂Near ▸ closure_mono i₂in)
  have boundary : frontier U = J := by
    rw [frontier,openU.interior_eq,closes]
    change K \ (K \ J) = J
    rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr jSubset]
  exact ⟨H,(closedRegion_eq_disk_of_frontier H
    ((homeomorphicClosedDisk_isCompact H₁).union (homeomorphicClosedDisk_isCompact H₂))
    openU connU nonemptyU closes (boundary.trans circle)).symm,circle.symm⟩

end PlanarHom.MultiGraph
