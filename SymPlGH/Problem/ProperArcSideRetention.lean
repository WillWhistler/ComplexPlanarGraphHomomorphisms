module

public import SymPlGH.Problem.ProperDiskArcSides

/-!
# A disjoint proper arc stays on one side of a crosscut

The two endpoints read the chosen side on its actual boundary.
Arcs with the same endpoints make the same choice.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- A path whose proper interior avoids a crosscut stays on one side.
The first endpoint may lie on the crosscut. -/
theorem properArc_lies_in_crosscut_side_of_open_avoidance (H L R : Plane ≃ₜ Plane) {cut : Set Plane}
    (cover : homeomorphicClosedDisk L ∪ homeomorphicClosedDisk R = homeomorphicClosedDisk H)
    (shared : homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R = cut)
    (seam : cut ⊆ frontier (homeomorphicClosedDisk L))
    (leftFrontier : frontier (homeomorphicClosedDisk L) ⊆ frontier (homeomorphicClosedDisk H) ∪ cut)
    (rightFrontier : frontier (homeomorphicClosedDisk R) ⊆ frontier (homeomorphicClosedDisk H) ∪ cut)
    {p q : Plane} (path : Path p q)
    (pOffLeft : p ∉ interior (homeomorphicClosedDisk L))
    (pOffRight : p ∉ interior (homeomorphicClosedDisk R))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (inside : ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk H))
    (avoids : ∀ t : I, Inside t → path t ∉ cut) :
    (p ∈ frontier (homeomorphicClosedDisk L) ∧ q ∈ frontier (homeomorphicClosedDisk L) ∧
      ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk L)) ∨
    (p ∈ frontier (homeomorphicClosedDisk R) ∧ q ∈ frontier (homeomorphicClosedDisk R) ∧
      ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk R)) := by
  let E := homeomorphicClosedDisk H
  let A := homeomorphicClosedDisk L
  let B := homeomorphicClosedDisk R
  let trace := path '' Ioo (0 : I) 1
  have inA : A ⊆ E := subset_union_left.trans cover.subset
  have inB : B ⊆ E := subset_union_right.trans cover.subset
  have pairwise : Disjoint (interior A) (interior B) := by
    apply Set.disjoint_left.mpr
    intro x left right
    have on : x ∈ cut := shared ▸ (show x ∈ A ∩ B from ⟨interior_subset left,interior_subset right⟩)
    exact (seam on).2 left
  have covered : trace ⊆ interior A ∪ interior B := by
    rintro _ ⟨t,ht,rfl⟩
    have step := inside t ht
    have off := avoids t ht
    rcases (cover.symm ▸ interior_subset step : path t ∈ A ∪ B) with left | right
    · left
      by_contra elsewhere
      have on : path t ∈ frontier A := ⟨subset_closure left,elsewhere⟩
      exact (leftFrontier on).elim (fun h => h.2 step) off
    · right
      by_contra elsewhere
      have on : path t ∈ frontier B := ⟨subset_closure right,elsewhere⟩
      exact (rightFrontier on).elim (fun h => h.2 step) off
  have connected : IsPreconnected trace := isPreconnected_Ioo.image _ path.continuous.continuousOn
  have goes : trace ⊆ interior A ∨ trace ⊆ interior B :=
    connected.subset_or_subset isOpen_interior isOpen_interior pairwise covered
  have endpoints {K : Set Plane} (fits : K ⊆ E) (closed : IsClosed K)
      (pOff : p ∉ interior K) (goes : trace ⊆ interior K) :
      p ∈ frontier K ∧ q ∈ frontier K ∧ ∀ t : I, Inside t → path t ∈ interior K := by
    have pathIn (t : I) : path t ∈ K := by
      have time : t ∈ closure (Ioo (0 : I) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨bot_le,le_top⟩
      exact closed.closure_subset (closure_mono (goes.trans interior_subset)
        (path.continuous.continuousAt.continuousWithinAt.mem_closure_image time))
    have pHere : p ∈ K := path.source ▸ pathIn 0
    have qHere : q ∈ K := path.target ▸ pathIn 1
    exact ⟨⟨subset_closure pHere,pOff⟩,
      ⟨subset_closure qHere,fun h => qBoundary.2 (interior_mono fits h)⟩,
      fun t within => goes ⟨t,within,rfl⟩⟩
  exact goes.imp (endpoints inA (homeomorphicClosedDisk_isCompact L).isClosed pOffLeft)
    (endpoints inB (homeomorphicClosedDisk_isCompact R).isClosed pOffRight)

/-- Two paths with a common terminal endpoint off the crosscut
choose the same side, even if the paths start on the crosscut. -/
theorem properArc_pair_lies_in_crosscut_side_of_open_avoidance (H L R : Plane ≃ₜ Plane) {cut : Set Plane}
    (cover : homeomorphicClosedDisk L ∪ homeomorphicClosedDisk R = homeomorphicClosedDisk H)
    (shared : homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R = cut)
    (seam : cut ⊆ frontier (homeomorphicClosedDisk L))
    (leftFrontier : frontier (homeomorphicClosedDisk L) ⊆ frontier (homeomorphicClosedDisk H) ∪ cut)
    (rightFrontier : frontier (homeomorphicClosedDisk R) ⊆ frontier (homeomorphicClosedDisk H) ∪ cut)
    {p q : Plane} (old new : Path p q)
    (pOffLeft : p ∉ interior (homeomorphicClosedDisk L))
    (pOffRight : p ∉ interior (homeomorphicClosedDisk R))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (oldInside : ∀ t : I, Inside t → old t ∈ interior (homeomorphicClosedDisk H))
    (newInside : ∀ t : I, Inside t → new t ∈ interior (homeomorphicClosedDisk H))
    (qOff : q ∉ cut) (oldAvoids : ∀ t : I, Inside t → old t ∉ cut)
    (newAvoids : ∀ t : I, Inside t → new t ∉ cut) :
    (p ∈ frontier (homeomorphicClosedDisk L) ∧ q ∈ frontier (homeomorphicClosedDisk L) ∧
      (∀ t : I, Inside t → old t ∈ interior (homeomorphicClosedDisk L)) ∧
      (∀ t : I, Inside t → new t ∈ interior (homeomorphicClosedDisk L))) ∨
    (p ∈ frontier (homeomorphicClosedDisk R) ∧ q ∈ frontier (homeomorphicClosedDisk R) ∧
      (∀ t : I, Inside t → old t ∈ interior (homeomorphicClosedDisk R)) ∧
      (∀ t : I, Inside t → new t ∈ interior (homeomorphicClosedDisk R))) := by
  have blocked (left : q ∈ frontier (homeomorphicClosedDisk L))
      (right : q ∈ frontier (homeomorphicClosedDisk R)) : False := by
    have leftIn := (homeomorphicClosedDisk_isCompact L).isClosed.closure_subset left.1
    have rightIn := (homeomorphicClosedDisk_isCompact R).isClosed.closure_subset right.1
    exact qOff (shared ▸ ⟨leftIn,rightIn⟩)
  have oldSide := properArc_lies_in_crosscut_side_of_open_avoidance H L R cover shared seam
    leftFrontier rightFrontier old pOffLeft pOffRight qBoundary oldInside oldAvoids
  have newSide := properArc_lies_in_crosscut_side_of_open_avoidance H L R cover shared seam
    leftFrontier rightFrontier new pOffLeft pOffRight qBoundary newInside newAvoids
  rcases oldSide with ⟨lp,lq,oldAt⟩ | ⟨rp,rq,oldAt⟩ <;>
    rcases newSide with ⟨_,lq',newAt⟩ | ⟨_,rq',newAt⟩
  · exact Or.inl ⟨lp,lq,oldAt,newAt⟩
  · exact (blocked lq rq').elim
  · exact (blocked lq' rq).elim
  · exact Or.inr ⟨rp,rq,oldAt,newAt⟩

end PlanarHom.MultiGraph
