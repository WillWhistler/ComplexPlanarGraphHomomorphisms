module

public import SymPlGH.Problem.BasedBodyRim
public import SymPlGH.Problem.Ordered.OrderedRedexArcAppend

/-!
# Graft a measured branch at its original contour cut

The seam contains precisely the connecting port. Its replacement
runs between the same two physical contacts. The original starting
point and the two old parts of the parent perimeter survive the graft.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval

variable {A : Type*} {point : A → Plane} {common : Set Plane} {base : Plane}

private theorem ofFn_addCases {n m : ℕ} (a : Fin n → A) (b : Fin m → A) :
    List.ofFn (Fin.addCases a b) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  simp only [show ∀ (i : Fin n), Fin.castLE (Nat.le_add_right n m) i = Fin.castAdd m i from fun _ => rfl,
    Fin.addCases_left,Fin.addCases_right]

private def ofEuclideanLoop {n : ℕ} (labels : Fin n → A) (rim : Set Plane)
    (loop : ℝ → Schoenflies.Plane) (time : Fin n → ℝ)
    (simple : Schoenflies.IsLoop loop) (atBase : loop 0 = euclideanCoordinates base)
    (boundary : loop '' Icc 0 1 = euclideanCoordinates '' rim) (order : StrictMono time)
    (atPort : ∀ i, time i ∈ Ioo (0 : ℝ) 1 ∧ loop (time i) = euclideanCoordinates (point (labels i)))
    (exactPorts : rim ∩ common = range (point ∘ labels)) :
    BasedRimWord point common rim base (List.ofFn labels) := by
  let path : Path base base :=
    ⟨⟨fun t : I => euclideanCoordinates.symm (loop t),
      euclideanCoordinates.symm.continuous.comp
        (simple.continuousOn.comp_continuous continuous_subtypeVal Subtype.property)⟩,
      by simp [atBase],by simp [← simple.closes,atBase]⟩
  let index (i : Fin (List.ofFn labels).length) := i.cast List.length_ofFn
  let time' (i : Fin (List.ofFn labels).length) : I :=
    ⟨time (index i),(atPort (index i)).1.1.le,(atPort (index i)).1.2.le⟩
  refine ⟨path,?_,?_,time',fun _ _ h => order h,fun i => (atPort (index i)).1,?_,?_⟩
  · intro s hs t ht equal
    apply Subtype.ext
    apply simple.injOn ⟨s.property.1,hs⟩ ⟨t.property.1,ht⟩
    exact euclideanCoordinates.symm.injective equal
  · apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [← boundary]
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,t.property,(euclideanCoordinates.apply_symm_apply _).symm⟩
    · rintro ⟨t,ht,rfl⟩
      let parameter : I := ⟨t,ht⟩
      exact ⟨path parameter,mem_range_self parameter,euclideanCoordinates.apply_symm_apply _⟩
  · intro i
    change euclideanCoordinates.symm (loop (time (index i))) = _
    rw [(atPort (index i)).2,euclideanCoordinates.symm_apply_apply]
    congr 1
    exact (List.getElem_ofFn _).symm
  · rw [exactPorts,Set.range_comp]
    congr 1
    ext a
    simp [List.mem_ofFn]

private def frontIndex (front back : List A) (connector : A)
    (i : Fin front.length) : Fin (front ++ connector :: back).length :=
  ⟨i.val,by simp; omega⟩

/-- The position of the connector in the contour. -/
def cutIndex (front back : List A) (connector : A) :
    Fin (front ++ connector :: back).length :=
  ⟨front.length,by simp⟩

private def backIndex (front back : List A) (connector : A)
    (i : Fin back.length) : Fin (front ++ connector :: back).length :=
  ⟨front.length+1+i.val,by simp; omega⟩

private theorem frontIndex_get (front back : List A) (connector : A) (i : Fin front.length) :
    (front ++ connector :: back).get (frontIndex front back connector i) = front.get i :=
  List.getElem_append_left i.isLt

/-- The entry of `front ++ connector :: back` at the cut index is the connector. -/
theorem cutIndex_get (front back : List A) (connector : A) :
    (front ++ connector :: back).get (cutIndex front back connector) = connector := by
  change (front ++ connector :: back)[front.length] = connector
  rw [List.getElem_append_right le_rfl]
  simp

private theorem backIndex_get (front back : List A) (connector : A) (i : Fin back.length) :
    (front ++ connector :: back).get (backIndex front back connector i) = back.get i := by
  change (front ++ connector :: back)[front.length+1+i.val] = back[i.val]
  rw [List.getElem_append_right (by omega)]
  have sub : front.length + 1 + i.val - front.length = i.val + 1 := by omega
  simp [sub]

private theorem mem_range_frontIndex (front back : List A) (connector : A)
    (i : Fin (front ++ connector :: back).length) :
    i ∈ range (frontIndex front back connector) ↔ i < cutIndex front back connector := by
  constructor
  · rintro ⟨j,rfl⟩
    exact j.isLt
  · intro before
    exact ⟨⟨i.val,before⟩,Fin.ext rfl⟩

private theorem mem_range_backIndex (front back : List A) (connector : A)
    (i : Fin (front ++ connector :: back).length) :
    i ∈ range (backIndex front back connector) ↔ cutIndex front back connector < i := by
  constructor
  · rintro ⟨j,rfl⟩
    change front.length < front.length+1+j.val
    omega
  · intro after
    have later : front.length < i.val := after
    have short := i.isLt
    simp only [List.length_append,List.length_cons] at short
    refine ⟨⟨i.val-(front.length+1),by omega⟩,Fin.ext ?_⟩
    change front.length+1+(i.val-(front.length+1)) = i.val
    omega

/-- The measured prefix, child and suffix give the contour of the
actual sewn disk at the old starting point. The three perimeter
pieces retain their pointwise traversal, up to affine speed. -/
theorem exists_graft_at_measured_cut {H K : Plane ≃ₜ Plane} {front child back : List A} {connector : A}
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base
      (front ++ connector :: back))
    {u v : I} (uInside : 0 < u) (uv : u < v) (vInside : v < 1)
    (atConnector : W.time (cutIndex front back connector) ∈ Ioo u v)
    (onlyConnector : W.path '' Icc u v ∩ common ⊆ {point connector})
    (branch : OrderedRedexBoundaryArc common (point ∘ child.get) (W.path u) (W.path v))
    (branchBoundary : frontier (homeomorphicClosedDisk K) = range branch.path ∪ W.path '' Icc u v)
    (join : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = W.path '' Icc u v)
    (branchContact : range branch.path ∩ W.path '' Icc u v ⊆ {W.path u,W.path v}) :
    ∃ L : Plane ≃ₜ Plane, homeomorphicClosedDisk L = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K ∧
      ∃ N : BasedRimWord point common (frontier (homeomorphicClosedDisk L)) base ((front ++ child) ++ back),
        (∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter false t)) =
          W.path.subpath 0 u t) ∧
        (∀ t : I, N.path (PlaneDrawing.halfParameter false (PlaneDrawing.halfParameter true t)) =
          branch.path t) ∧
        (∀ t : I, N.path (PlaneDrawing.halfParameter true t) = W.path.subpath v 1 t) := by
  let mark := cutIndex front back connector
  have unique {i : Fin (front ++ connector :: back).length} (hit : W.time i ∈ Icc u v) : i = mark := by
    have portOn : point ((front ++ connector :: back).get i) ∈
        frontier (homeomorphicClosedDisk H) ∩ common :=
      W.exactPorts.symm.subset ⟨_,List.get_mem _ i,rfl⟩
    have isPort := portOn.2
    have inSeam : W.path (W.time i) ∈ W.path '' Icc u v ∩ common :=
      ⟨⟨_,hit,rfl⟩,(W.read i).symm ▸ isPort⟩
    have same := mem_singleton_iff.mp (onlyConnector inSeam)
    exact W.order.injective (W.eq_time_of_port mark (same.trans
      (congrArg point (cutIndex_get front back connector).symm)))
  let l := frontIndex front back connector
  let r := backIndex front back connector
  have lOrder : StrictMono l := fun _ _ h => h
  have rOrder : StrictMono r := fun _ _ h => Nat.add_lt_add_left h _
  have frontEarliest (i : Fin front.length) : W.time (l i) < u := by
    have earlier : l i < mark := i.isLt
    have before := W.order earlier
    exact lt_of_not_ge (fun ge => earlier.ne (unique ⟨ge,before.le.trans atConnector.2.le⟩))
  have backLatest (i : Fin back.length) : v < W.time (r i) := by
    have later : mark < r i := by
      change front.length < front.length+1+i.val
      omega
    have after := W.order later
    exact lt_of_not_ge (fun le => later.ne' (unique ⟨atConnector.1.le.trans after.le,le⟩))
  have lLocated (i : Fin front.length) : W.time (l i) ∈ Ioo (0 : I) u :=
    ⟨(W.inside (l i)).1,frontEarliest i⟩
  have rLocated (i : Fin back.length) : W.time (r i) ∈ Ioo v (1 : I) :=
    ⟨backLatest i,(W.inside (r i)).2⟩
  have lComplete (i : Fin (front ++ connector :: back).length) (hit : W.time i ∈ Icc (0 : I) u) :
      i ∈ range l := by
    exact (mem_range_frontIndex front back connector i).mpr <|
      W.order.lt_iff_lt.mp (hit.2.trans_lt atConnector.1)
  have rComplete (i : Fin (front ++ connector :: back).length) (hit : W.time i ∈ Icc v (1 : I)) :
      i ∈ range r := by
    exact (mem_range_backIndex front back connector i).mpr <|
      W.order.lt_iff_lt.mp (atConnector.2.trans_le hit.1)
  let lSub := W.subarc uInside (Or.inl (uv.trans vInside)) l lOrder lLocated lComplete
  let rSub := W.subarc vInside (Or.inr (uInside.trans uv)) r rOrder rLocated rComplete
  let leftArc : OrderedRedexBoundaryArc common (point ∘ front.get) base (W.path u) :=
    ⟨lSub.path.cast W.path.source.symm rfl,lSub.simple,lSub.time,lSub.inside,lSub.order,
      fun i => (lSub.atPort i).trans (congrArg point (frontIndex_get front back connector i)),
      by
        change range lSub.path ∩ common = _
        simpa only [Function.comp_def,frontIndex_get,l] using lSub.exactPorts⟩
  let rightArc : OrderedRedexBoundaryArc common (point ∘ back.get) (W.path v) base :=
    ⟨rSub.path.cast rfl W.path.target.symm,rSub.simple,rSub.time,rSub.inside,rSub.order,
      fun i => (rSub.atPort i).trans (congrArg point (backIndex_get front back connector i)),
      by
        change range rSub.path ∩ common = _
        simpa only [Function.comp_def,backIndex_get,r] using rSub.exactPorts⟩
  have prefixRange : range leftArc.path = W.path '' Icc (0 : I) u :=
    W.path.range_subpath_of_le 0 u uInside.le
  have suffixRange : range rightArc.path = W.path '' Icc v (1 : I) :=
    W.path.range_subpath_of_le v 1 vInside.le
  have areaContains (D : Plane ≃ₜ Plane) : frontier (homeomorphicClosedDisk D) ⊆ homeomorphicClosedDisk D :=
    fun _ h => (homeomorphicClosedDisk_isCompact D).isClosed.closure_subset h.1
  have enterOld : range leftArc.path ⊆ homeomorphicClosedDisk H := by
    rw [prefixRange]
    exact (image_subset_range _ _).trans (W.boundary.subset.trans (areaContains H))
  have leaveOld : range rightArc.path ⊆ homeomorphicClosedDisk H := by
    rw [suffixRange]
    exact (image_subset_range _ _).trans (W.boundary.subset.trans (areaContains H))
  have branchNew : range branch.path ⊆ homeomorphicClosedDisk K :=
    (branchBoundary.symm ▸ subset_union_left).trans (areaContains K)
  have timeInSeam_unique {x y : I} (inY : y ∈ Icc u v) (same : W.path x = W.path y) : x = y := by
    rcases W.time_eq_or_endpoints same with same | ⟨_,top⟩ | ⟨_,bot⟩
    · exact same
    · exact ((inY.2.trans_lt vInside).ne top).elim
    · exact ((uInside.trans_le inY.1).ne' bot).elim
  have contactLeft (z : Plane) (onOld : z ∈ range leftArc.path) (onBranch : z ∈ range branch.path) :
      z = W.path u := by
    obtain ⟨s,hs,readS⟩ := prefixRange ▸ onOld
    obtain ⟨t,ht,readT⟩ := join ▸ (show z ∈ homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K
      from ⟨enterOld onOld,branchNew onBranch⟩)
    have same := timeInSeam_unique ht (readS.trans readT.symm)
    have atU := le_antisymm hs.2 (same ▸ ht.1)
    exact readS.symm.trans (congrArg W.path atU)
  have contactRight (z : Plane) (onOld : z ∈ range rightArc.path) (onBranch : z ∈ range branch.path) :
      z = W.path v := by
    obtain ⟨s,hs,readS⟩ := suffixRange ▸ onOld
    obtain ⟨t,ht,readT⟩ := join ▸ (show z ∈ homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K
      from ⟨leaveOld onOld,branchNew onBranch⟩)
    have same := timeInSeam_unique ht (readS.trans readT.symm)
    have atV := le_antisymm (same ▸ ht.2) hs.1
    exact readS.symm.trans (congrArg W.path atV)
  have oldMeet (z : Plane) (onL : z ∈ range leftArc.path) (onR : z ∈ range rightArc.path) : z = base := by
    obtain ⟨s,hs,readS⟩ := prefixRange ▸ onL
    obtain ⟨t,ht,readT⟩ := suffixRange ▸ onR
    rcases W.time_eq_or_endpoints (readS.trans readT.symm) with same | ⟨atZero,_⟩ | ⟨atOne,_⟩
    · exact ((hs.2.trans_lt uv).not_ge (same ▸ ht.1)).elim
    · exact readS.symm.trans ((congrArg W.path atZero).trans W.path.source)
    · exact ((hs.2.trans_lt (uv.trans vInside)).ne atOne).elim
  let oldOutside := leftArc.path.symm.trans rightArc.path.symm
  have oldOutsideSimple : Function.Injective oldOutside := by
    apply Polygonal.path_trans_injective
    · exact leftArc.simple.comp unitInterval.symm_involutive.injective
    · exact rightArc.simple.comp unitInterval.symm_involutive.injective
    · intro x inL inR
      rw [Path.symm_range] at inL inR
      exact oldMeet x inL inR
  have exposed : range oldOutside = range leftArc.path ∪ range rightArc.path := by
    simp [oldOutside,Path.trans_range,Path.symm_range]
  have oldBoundary : frontier (homeomorphicClosedDisk H) = range oldOutside ∪ W.path '' Icc u v := by
    apply W.boundary.symm.trans
    rw [exposed,prefixRange,suffixRange]
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      by_cases before : t ≤ u
      · exact Or.inl (Or.inl ⟨t,⟨bot_le,before⟩,rfl⟩)
      by_cases after : v ≤ t
      · exact Or.inl (Or.inr ⟨t,⟨after,le_top⟩,rfl⟩)
      exact Or.inr ⟨t,⟨le_of_not_ge before,le_of_not_ge after⟩,rfl⟩
    · exact union_subset (union_subset (image_subset_range _ _) (image_subset_range _ _)) (image_subset_range _ _)
  have meet : range oldOutside ∩ range branch.path ⊆ ({W.path u,W.path v} : Set Plane) := by
    rw [exposed]
    rintro x ⟨onPrefix | onSuffix,onBranch⟩
    · exact Or.inl (contactLeft _ onPrefix onBranch)
    · exact Or.inr (mem_singleton_iff.mpr (contactRight _ onSuffix onBranch))
  have openSeam : (W.path '' Icc u v \ (range oldOutside ∪ range branch.path)).Nonempty := by
    let t := W.time mark
    let z := W.path t
    have ht : t ∈ Icc u v := ⟨atConnector.1.le,atConnector.2.le⟩
    have hz : z ∈ W.path '' Icc u v := ⟨t,ht,rfl⟩
    refine ⟨z,hz,?_⟩
    rintro (onOld | onNew)
    · rw [exposed,prefixRange,suffixRange] at onOld
      rcases onOld with ⟨s,hs,read⟩ | ⟨s,hs,read⟩
      · have equal : s = W.time mark := timeInSeam_unique ht read
        exact atConnector.1.not_ge (by simpa only [equal] using hs.2)
      · have equal : s = W.time mark := timeInSeam_unique ht read
        exact atConnector.2.not_ge (by simpa only [equal] using hs.1)
    · rcases mem_insert_iff.mp (branchContact ⟨onNew,hz⟩) with atU | atV
      · exact atConnector.1.ne' (timeInSeam_unique ht atU.symm).symm
      · exact atConnector.2.ne (timeInSeam_unique ht (mem_singleton_iff.mp atV).symm).symm
  obtain ⟨L,shape,rim⟩ := exists_gluedDisk_of_sharedBoundary H K
    (DirectedSimpleCycle.path_isArcBetween oldOutside oldOutsideSimple)
    (DirectedSimpleCycle.path_isArcBetween branch.path branch.simple)
    meet oldBoundary branchBoundary join openSeam
  let combined := leftArc.append branch contactLeft
  have combinedRange : range combined.path = range leftArc.path ∪ range branch.path :=
    Path.trans_range _ _
  have combinedMeet : range combined.path ∩ range rightArc.path ⊆ ({base,W.path v} : Set Plane) := by
    rw [combinedRange]
    rintro z ⟨onL | onB,onR⟩
    · exact Or.inl (oldMeet _ onL onR)
    · exact Or.inr (mem_singleton_iff.mpr (contactRight _ onR onB))
  have wholeRim : range combined.path ∪ range rightArc.path = frontier (homeomorphicClosedDisk L) := by
    calc
      range combined.path ∪ range rightArc.path = range oldOutside ∪ range branch.path := by
        rw [exposed,combinedRange,union_right_comm]
      _ = frontier (homeomorphicClosedDisk L) := rim.symm.trans (homeomorphicClosedDisk_frontier_eq L).symm
  obtain ⟨loop,time,simple,boundary,order,reads,ports,leftRead,rightRead⟩ :=
    exists_orderedRedexBoundaryLoop_withHalfReads combined rightArc combinedMeet
  let label : Fin (front.length + child.length + back.length) → A :=
    Fin.addCases (Fin.addCases front.get child.get) back.get
  have positions :
      Fin.addCases (Fin.addCases (point ∘ front.get) (point ∘ child.get)) (point ∘ back.get) =
        point ∘ label := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases <;> simp [label]
    | right i => simp [label]
  rw [positions] at reads ports
  rw [wholeRim] at boundary ports
  have atBase : loop 0 = euclideanCoordinates base := by
    have zero := leftRead 0
    simpa using zero
  have exactWord : List.ofFn label = (front ++ child) ++ back := by
    simp [label,ofFn_addCases]
  let N := ofEuclideanLoop label (frontier (homeomorphicClosedDisk L)) loop time simple atBase
    boundary order reads ports
  have read (t : I) : N.path t = euclideanCoordinates.symm (loop t) := rfl
  have leftLeg (t : I) : N.path (PlaneDrawing.halfParameter false t) = combined.path t := by
    rw [read]
    exact euclideanCoordinates.symm_apply_eq.mpr (leftRead t)
  have rightLeg (t : I) : N.path (PlaneDrawing.halfParameter true t) = rightArc.path t := by
    rw [read]
    exact euclideanCoordinates.symm_apply_eq.mpr (rightRead t)
  refine ⟨L,shape,?_⟩
  rw [← exactWord]
  refine ⟨N,?_,?_,?_⟩
  · intro t
    rw [leftLeg]
    exact Polygonal.trans_left_half leftArc.path branch.path t
  · intro t
    rw [leftLeg]
    exact Polygonal.trans_right_half leftArc.path branch.path t
  · intro t
    exact rightLeg t

end PlanarHom.MultiGraph.BasedRimWord
