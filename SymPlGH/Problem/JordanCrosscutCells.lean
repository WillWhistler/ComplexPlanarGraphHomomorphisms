module

public import SymPlGH.Problem.Local.LocalDiskSides
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerFrontier
public import SymPlGH.Problem.Selected.SelectedRedexFaceRetention

/-!
# An actual embedded crosscut divides a Jordan side into two cells

The original arcs may be continuous. Each cell boundary is one
rim arc and the crosscut. Near an interior point of the crosscut
their two boundary curves coincide, and the disk chart gives
connected local sides there.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Filter unitInterval

private theorem arc_closed {A : Set Plane} {p q : Plane}
    (a : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q)) :
    IsClosed A := by
  obtain ⟨f,continuous,_,image,_,_⟩ := a
  have compact : IsCompact (f '' I) := isCompact_Icc.image_of_continuousOn continuous
  have closed : IsClosed (euclideanCoordinates '' A) := by
    rw [← image]
    exact compact.isClosed
  have pre := closed.preimage euclideanCoordinates.continuous
  rwa [Set.preimage_image_eq _ euclideanCoordinates.injective] at pre

/-- Two embedded boundary arcs with only their ends in common
form the boundary of an ambient disk chart. -/
theorem exists_diskChart_of_twoArcs {A P : Set Plane} {p q : Plane}
    (a : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q))
    (cut : Schoenflies.IsArcBetween (euclideanCoordinates '' P) (euclideanCoordinates p) (euclideanCoordinates q))
    (meet : A ∩ P ⊆ ({p,q} : Set Plane)) :
    ∃ H : Plane ≃ₜ Plane, A ∪ P = H '' Metric.sphere (0 : Plane) 1 := by
  have loop : Schoenflies.IsJordanCurve (euclideanCoordinates '' (A ∪ P)) := by
    rw [Set.image_union]
    apply Schoenflies.IsJordanCurve.of_two_arcs a cut.reverse_ends
    rintro z ⟨x,onA,rfl⟩ ⟨w,onCut,same⟩
    have identical : w = x := euclideanCoordinates.injective same
    have endAt := meet ⟨onA,identical ▸ onCut⟩
    rcases (Set.mem_insert_iff.mp endAt).imp id Set.mem_singleton_iff.mp with first | second
    · exact Or.inl (congrArg euclideanCoordinates first)
    · exact Or.inr (congrArg euclideanCoordinates second)
  obtain ⟨H,read⟩ := exists_ambientDiskChart_of_euclideanJordan loop
  exact ⟨H,read.symm⟩

private theorem diskSide_local (H : Plane ≃ₜ Plane) {side : Set Plane}
    (shape : side = H '' Metric.ball (0 : Plane) 1 ∨ side = (homeomorphicClosedDisk H)ᶜ)
    (N : Set Plane) (p : Plane) (openN : IsOpen N) (inN : p ∈ N) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ N ∧ IsPreconnected (V ∩ side) := by
  obtain ⟨V,openV,inV,sub,inner,outer⟩ := exists_homeomorphicDiskLocalSides H openN inN
  exact ⟨V,openV,inV,sub,shape.elim (fun atInner => atInner ▸ inner) (fun atOuter => atOuter ▸ outer)⟩

private theorem choose_disk_side {J W : Set Plane} (H : Plane ≃ₜ Plane)
    (read : J = H '' Metric.sphere (0 : Plane) 1)
    (wConn : IsPreconnected W) (avoids : W ⊆ Jᶜ) :
    ∃ far near : Set Plane,
      IsOpen far ∧ IsPreconnected far ∧ IsOpen near ∧ Disjoint far near ∧
      Jᶜ = far ∪ near ∧ frontier far = J ∧ W ⊆ near ∧
      ∀ (N : Set Plane) (p : Plane), IsOpen N → p ∈ N →
        ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ N ∧ IsPreconnected (V ∩ near) := by
  let U := H '' Metric.ball (0 : Plane) 1
  let V := (homeomorphicClosedDisk H)ᶜ
  obtain ⟨uOpen,vOpen,uConn,vConn,apart,cover,approach⟩ := homeomorphicClosedDisk_boundarySides H
  rw [← read] at cover approach
  have puts : W ⊆ U ∪ V := cover ▸ avoids
  rcases IsPreconnected.subset_or_subset uOpen vOpen apart puts wConn with inU | inV
  · exact ⟨V,U,vOpen,vConn,uOpen,apart.symm,cover.trans (union_comm _ _),
      DirectedSimpleCycle.frontier_eq_of_openSides vOpen uOpen apart.symm (cover.trans (union_comm _ _))
        (fun _ a => (approach a).2),inU,diskSide_local H (Or.inl rfl)⟩
  · exact ⟨U,V,uOpen,uConn,vOpen,apart,cover,
      DirectedSimpleCycle.frontier_eq_of_openSides uOpen vOpen apart cover (fun _ a => (approach a).1),
      inV,diskSide_local H (Or.inr rfl)⟩

private theorem cut_side {A P C U W : Set Plane} (H : Plane ≃ₜ Plane)
    (read : A ∪ P = H '' Metric.sphere (0 : Plane) 1)
    (aOld : A ⊆ C) (cutOnSide : P ⊆ C ∪ U)
    (wConn : IsPreconnected W) (oldSplit : Cᶜ = U ∪ W) (oldApart : Disjoint U W)
    (approaches : C ⊆ closure W) :
    ∃ far near : Set Plane,
      IsOpen far ∧ far.Nonempty ∧ Disjoint far near ∧
      (A ∪ P)ᶜ = far ∪ near ∧ frontier far = A ∪ P ∧ far ⊆ U \ P ∧
      (∀ x ∈ far, connectedComponentIn (U \ P) x = far) ∧
      ∀ (N : Set Plane) (p : Plane), IsOpen N → p ∈ N →
        ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ N ∧ IsPreconnected (V ∩ near) := by
  have opposite : W ⊆ (A ∪ P)ᶜ := by
    intro x xW hx
    have offC : x ∉ C := by
      change x ∈ Cᶜ
      rw [oldSplit]
      exact Or.inr xW
    rcases hx with inA | inProgram
    · exact offC (aOld inA)
    · exact (cutOnSide inProgram).elim offC (fun inU => Set.disjoint_left.mp oldApart inU xW)
  obtain ⟨far,near,farOpen,farConn,nearOpen,apart,covers,frontierRead,wNear,small⟩ :=
    choose_disk_side H read wConn opposite
  have clearance : closure W ⊆ farᶜ :=
    closure_minimal (wNear.trans (fun _ h inFar => Set.disjoint_left.mp apart inFar h)) farOpen.isClosed_compl
  have inU : far ⊆ U \ P := by
    intro x hx
    have offC : x ∉ C := fun hit => clearance (approaches hit) hx
    have inOld : x ∈ U ∪ W := oldSplit ▸ offC
    have offRim : x ∉ A ∪ P := by
      change x ∈ (A ∪ P)ᶜ
      rw [covers]
      exact Or.inl hx
    exact ⟨inOld.resolve_right (fun inW => Set.disjoint_left.mp apart hx (wNear inW)),
      fun hit => offRim (Or.inr hit)⟩
  have existsJ : (A ∪ P).Nonempty := by
    rw [read]
    exact ⟨H (1,0),(1,0),by norm_num [Metric.mem_sphere,dist_zero_right,Prod.norm_def],rfl⟩
  have nonempty : far.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty,frontier_empty] at frontierRead
    exact existsJ.ne_empty frontierRead.symm
  have boundary : frontier far ⊆ (U \ P)ᶜ := by
    rw [frontierRead]
    rintro x (fromA | fromCut) inCell
    · have offC : x ∈ Cᶜ := by rw [oldSplit]; exact Or.inl inCell.1
      exact offC (aOld fromA)
    · exact inCell.2 fromCut
  refine ⟨far,near,farOpen,nonempty,apart,covers,frontierRead,inU,?_,small⟩
  intro x here
  simpa only [compl_compl] using
    (PlaneDrawing.component_eq_of_retained_frontier (carrier := (U \ P)ᶜ) farOpen farConn
      (by rw [compl_compl]; exact inU) boundary here)

/-- A crosscut in either side of an actual Jordan rim has exactly
two cells. The frontiers retain the original crosscut and the
corresponding original boundary arcs. -/
theorem exists_JordanCrosscutCells {A B P U : Set Plane} {p q : Plane}
    (H : Plane ≃ₜ Plane) (rim : A ∪ B = H '' Metric.sphere (0 : Plane) 1)
    (shape : U = H '' Metric.ball (0 : Plane) 1 ∨ U = (homeomorphicClosedDisk H)ᶜ)
    (a : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q))
    (b : Schoenflies.IsArcBetween (euclideanCoordinates '' B) (euclideanCoordinates p) (euclideanCoordinates q))
    (cut : Schoenflies.IsArcBetween (euclideanCoordinates '' P) (euclideanCoordinates p) (euclideanCoordinates q))
    (seams : A ∩ B ⊆ ({p,q} : Set Plane)) (meet : P ∩ (A ∪ B) = {p,q})
    (inside : P \ ({p,q} : Set Plane) ⊆ U) :
    ∃ X Y : Set Plane, U \ P = X ∪ Y ∧ Disjoint X Y ∧
      IsOpen X ∧ IsOpen Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      frontier X = A ∪ P ∧ frontier Y = B ∪ P ∧
      (∀ x ∈ X, connectedComponentIn (U \ P) x = X) ∧
      (∀ y ∈ Y, connectedComponentIn (U \ P) y = Y) := by
  let C := A ∪ B
  have onRim : ({p,q} : Set Plane) ⊆ C := fun _ h => (meet.symm ▸ h : _ ∈ P ∩ C).2
  have cutIn : P ⊆ C ∪ U := by
    intro x xP
    by_cases isEnd : x ∈ ({p,q} : Set Plane)
    · exact Or.inl (onRim isEnd)
    · exact Or.inr (inside ⟨xP,isEnd⟩)
  have justEnds {Q : Set Plane} (boundary : Q ⊆ C) : Q ∩ P ⊆ ({p,q} : Set Plane) := by
    rintro _ ⟨onQ,onP⟩
    rw [← meet]
    exact ⟨onP,boundary onQ⟩
  obtain ⟨HA,rimA⟩ := exists_diskChart_of_twoArcs a cut (justEnds subset_union_left)
  obtain ⟨HB,rimB⟩ := exists_diskChart_of_twoArcs b cut (justEnds subset_union_right)
  obtain ⟨uOpen,wOpen,uConn,wConn,apart,cover,approach⟩ := homeomorphicClosedDisk_boundarySides H
  rw [← rim] at cover approach
  obtain ⟨W,uOpen,uConn,wConn,oldSplit,oldApart,approaches⟩ :
      ∃ W : Set Plane, IsOpen U ∧ IsPreconnected U ∧ IsPreconnected W ∧
        Cᶜ = U ∪ W ∧ Disjoint U W ∧ C ⊆ closure W := by
    rcases shape with inner | outer
    · rw [inner]
      exact ⟨(homeomorphicClosedDisk H)ᶜ,uOpen,uConn,wConn,cover,apart,fun _ hit => (approach hit).2⟩
    · rw [outer]
      exact ⟨H '' Metric.ball (0 : Plane) 1,wOpen,wConn,uConn,cover.trans (union_comm _ _),apart.symm,
        fun _ hit => (approach hit).1⟩
  obtain ⟨X,NX,xOpen,xNonempty,xApart,xCovers,xRim,xIn,xComp,xLocal⟩ :=
    cut_side HA rimA (show A ⊆ C from subset_union_left) cutIn wConn oldSplit oldApart approaches
  obtain ⟨Y,_,yOpen,yNonempty,_,_,yRim,yIn,yComp,_⟩ :=
    cut_side HB rimB (show B ⊆ C from subset_union_right) cutIn wConn oldSplit oldApart approaches
  have distinct : X ≠ Y := by
    intro same
    have rims : A ∪ P = B ∪ P := xRim.symm.trans ((congrArg frontier same).trans yRim)
    obtain ⟨z,onArc,offEnds⟩ := a.nonempty_diff
    obtain ⟨x,xA,atX⟩ := onArc
    have off : x ∉ ({p,q} : Set Plane) := by
      intro onEnds
      rcases (Set.mem_insert_iff.mp onEnds).imp id Set.mem_singleton_iff.mp with first | second
      · exact offEnds (Or.inl (atX.symm.trans (congrArg euclideanCoordinates first)))
      · exact offEnds (Or.inr (atX.symm.trans (congrArg euclideanCoordinates second)))
    have also : x ∈ B ∪ P := rims ▸ Or.inl xA
    exact off (also.elim (fun xB => seams ⟨xA,xB⟩) (fun xP => justEnds subset_union_left ⟨xA,xP⟩))
  have separate : Disjoint X Y := Set.disjoint_left.mpr
    (fun x inX inY => distinct ((xComp x inX).symm.trans (yComp x inY)))
  let K := X ∪ Y ∪ (U ∩ P)
  have closedA := arc_closed a
  have closedP := arc_closed cut
  have nearCut (x : Plane) (atCut : x ∈ U ∩ P) :
      ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ V ⊆ K := by
    let N := U ∩ Aᶜ
    have nOpen : IsOpen N := uOpen.inter closedA.isOpen_compl
    have xOff : x ∈ Cᶜ := by rw [oldSplit]; exact Or.inl atCut.1
    have nAt : x ∈ N := ⟨atCut.1,fun h => xOff (Or.inl h)⟩
    obtain ⟨V,vOpen,inV,vIn,nearConnected⟩ := xLocal N x nOpen nAt
    have adjacent : x ∈ closure Y := by
      apply (show frontier Y ⊆ closure Y from frontier_subset_closure)
      rw [yRim]
      exact Or.inr atCut.2
    obtain ⟨y,yV,yY⟩ := mem_closure_iff.mp adjacent V vOpen inV
    have yOff : y ∉ A ∪ P := fun h => h.elim (vIn yV).2 (yIn yY).2
    have yNear : y ∈ NX := ((xCovers ▸ yOff : y ∈ X ∪ NX)).resolve_left
      (fun yX => Set.disjoint_left.mp separate yX yY)
    have onlyNear : V ∩ NX ⊆ U \ P := by
      intro z hz
      have off : z ∈ (A ∪ P)ᶜ := by rw [xCovers]; exact Or.inr hz.2
      exact ⟨(vIn hz.1).1,fun h => off (Or.inr h)⟩
    have nearIsY : V ∩ NX ⊆ Y := by
      rw [← yComp y yY]
      exact nearConnected.subset_connectedComponentIn ⟨yV,yNear⟩ onlyNear
    exact ⟨V,vOpen,inV,fun z hz => by
      by_cases onCut : z ∈ P
      · exact Or.inr ⟨(vIn hz).1,onCut⟩
      · have off : z ∉ A ∪ P := fun hit => hit.elim (vIn hz).2 onCut
        exact Or.inl ((xCovers ▸ off : z ∈ X ∪ NX).imp id (fun zNear => nearIsY ⟨hz,zNear⟩))⟩
  have kOpen : IsOpen K := isOpen_iff_mem_nhds.mpr (fun x hx => by
    rcases hx with (onX | onY) | onCut
    · exact mem_of_superset (xOpen.mem_nhds onX) (subset_union_left.trans subset_union_left)
    · exact mem_of_superset (yOpen.mem_nhds onY) (subset_union_right.trans subset_union_left)
    · obtain ⟨V,vOpen,near,inside⟩ := nearCut x onCut
      exact mem_of_superset (vOpen.mem_nhds near) inside)
  have limit (Z Q : Set Plane) (zOpen : IsOpen Z) (zRim : frontier Z = Q ∪ P) (qOn : Q ⊆ C)
      {x : Plane} (xU : x ∈ U) (close : x ∈ closure Z) :
      x ∈ Z ∨ x ∈ U ∩ P := by
    by_cases inZ : x ∈ Z
    · exact Or.inl inZ
    · have atRim : x ∈ frontier Z := by rw [frontier,zOpen.interior_eq]; exact ⟨close,inZ⟩
      rw [zRim] at atRim
      have off : x ∈ Cᶜ := by rw [oldSplit]; exact Or.inl xU
      exact Or.inr ⟨xU,atRim.resolve_left (fun h => off (qOn h))⟩
  have noThird : U ⊆ K := by
    obtain ⟨x,onX⟩ := xNonempty
    apply uConn.subset_of_closure_inter_subset kOpen ⟨x,(xIn onX).1,Or.inl (Or.inl onX)⟩
    rintro z ⟨close,zU⟩
    rw [show K = X ∪ Y ∪ (U ∩ P) from rfl,closure_union,closure_union] at close
    rcases close with (closeX | closeY) | closePath
    · exact (limit X A xOpen xRim subset_union_left zU closeX).imp Or.inl id
    · exact (limit Y B yOpen yRim subset_union_right zU closeY).imp Or.inr id
    · exact Or.inr ⟨zU,closure_minimal (inter_subset_right : U ∩ P ⊆ P) closedP closePath⟩
  refine ⟨X,Y,Set.Subset.antisymm (fun x hx => (noThird hx.1).resolve_right (fun h => hx.2 h.2))
    (union_subset xIn yIn),separate,xOpen,yOpen,xNonempty,yNonempty,xRim,yRim,xComp,yComp⟩

end PlanarHom.MultiGraph
