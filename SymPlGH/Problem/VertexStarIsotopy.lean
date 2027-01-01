module

public import SymPlGH.Problem.ProperVertexStar

/-!
# Matching proper vertex stars rel disk frontier

Two named branches form the first crosscut. The remaining branches
meet it at their common root, and each can be matched on its own side.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

namespace ProperVertexStar

/-- Two finite proper stars with the same marked boundary and at least two
branches are carried onto each other, with each branch parameter preserved. -/
theorem exists_homeomorph_matching {A : Type*} [Finite A] {H : Plane ≃ₜ Plane}
    {start finish : Plane} {exit : A → Plane}
    (old : ProperVertexStar A H start exit) (new : ProperVertexStar A H finish exit)
    {i j : A} (different : i ≠ j) :
    ∃ h : Plane ≃ₜ Plane, EqOn h id (interior (homeomorphicClosedDisk H))ᶜ ∧
      ∀ k (t : I), h (old.arm k t) = new.arm k t := by
  classical
  let seamArc := new.crosscut i j
  obtain ⟨iso,_,pivotRead,pivotFixed,_,_⟩ := exists_relativeDiskIsotopy_matchingProperArcs H
    (old.crosscut i j) seamArc (old.crosscut_injective different) (new.crosscut_injective different)
    (new.exitOn i) (new.exitOn j) (old.crosscut_inside i j) (new.crosscut_inside i j)
  let first := iso 1
  have fixFirst {x : Plane} (off : x ∉ interior (homeomorphicClosedDisk H)) : first x = x :=
    pivotFixed 1 off
  have firstRead (t : I) : first (old.arm i t) = new.arm i t := by
    simpa [seamArc,first] using pivotRead (firstCrosscutTime t)
  have lastRead (t : I) : first (old.arm j t) = new.arm j t := by
    simpa [seamArc,first] using pivotRead (lastCrosscutTime t)
  have atRoot : first start = finish := by simpa using firstRead 0
  let moved (k : A) : Path finish (exit k) := ((old.arm k).map first.continuous).cast
    atRoot.symm (fixFirst (old.exitOn k).2).symm
  have movedRead (k : A) (t : I) : moved k t = first (old.arm k t) := rfl
  have movedSimple (k : A) : Function.Injective (moved k) := first.injective.comp (old.simple k)
  have movedInside (k : A) (t : I) (mid : Inside t) :
      moved k t ∈ interior (homeomorphicClosedDisk H) := by
    by_contra off
    have undo : old.arm k t = moved k t :=
      first.injective ((movedRead k t).symm.trans (fixFirst off).symm)
    exact off (undo ▸ old.inside k t mid.2)
  have newApart : Pairwise (fun k l => ∀ t : I, Inside t → new.arm k t ∉ range (new.arm l)) :=
    fun k l apart t mid => new.arm_not_mem_range k l apart t (ne_of_gt mid.1)
  have movedApart : Pairwise (fun k l => ∀ t : I, Inside t → moved k t ∉ range (moved l)) := by
    intro k l apart t mid
    rintro ⟨s,same⟩
    exact old.arm_not_mem_range k l apart t (ne_of_gt mid.1) ⟨s,first.injective same⟩
  have firstRange : range (moved i) = range (new.arm i) :=
    congrArg range (funext (fun t => (movedRead i t).trans (firstRead t)))
  have lastRange : range (moved j) = range (new.arm j) :=
    congrArg range (funext (fun t => (movedRead j t).trans (lastRead t)))
  obtain ⟨J,K,arcJ,arcK,rim,meeting⟩ :=
    closedDisk_frontier_arcs H (new.exitOn i) (new.exitOn j) (new.exit_injective.ne different)
  obtain ⟨L,R,cover,readL,readR,seam⟩ := exists_properDiskArc_closedSides H rim arcJ arcK meeting.le
    seamArc (new.crosscut_injective different) (new.exitOn i) (new.exitOn j) (new.crosscut_inside i j)
  have seamRange : range seamArc = range (new.arm i) ∪ range (new.arm j) := new.crosscut_range i j
  have rootOnSeam : finish ∈ range seamArc := by
    rw [seamRange]
    exact Or.inl (new.arm i).source_mem_range
  have leftSub : homeomorphicClosedDisk L ⊆ homeomorphicClosedDisk H := subset_union_left.trans cover.le
  have rightSub : homeomorphicClosedDisk R ⊆ homeomorphicClosedDisk H := subset_union_right.trans cover.le
  have leftSeam : range seamArc ⊆ frontier (homeomorphicClosedDisk L) :=
    readL.symm ▸ subset_union_right
  have rightSeam : range seamArc ⊆ frontier (homeomorphicClosedDisk R) :=
    readR.symm ▸ subset_union_right
  have left_boundary : frontier (homeomorphicClosedDisk L) ⊆
      frontier (homeomorphicClosedDisk H) ∪ range seamArc :=
    readL.symm ▸ union_subset_union (subset_union_left.trans rim.le) Subset.rfl
  have right_boundary : frontier (homeomorphicClosedDisk R) ⊆
      frontier (homeomorphicClosedDisk H) ∪ range seamArc :=
    readR.symm ▸ union_subset_union (subset_union_right.trans rim.le) Subset.rfl
  let Other := {k : A // k ≠ i ∧ k ≠ j}
  let side (b : Bool) : Plane ≃ₜ Plane := if b then R else L
  have targetOff : Pairwise fun k l => exit k ∉ range (new.arm l) := by
    intro k l apart
    simpa using new.arm_not_mem_range k l apart 1 one_ne_zero
  have each (k : Other) : ∃ b : Bool,
      finish ∈ frontier (homeomorphicClosedDisk (side b)) ∧
      exit k.val ∈ frontier (homeomorphicClosedDisk (side b)) ∧
      (∀ t : I, Inside t → moved k.val t ∈ interior (homeomorphicClosedDisk (side b))) ∧
      (∀ t : I, Inside t → new.arm k.val t ∈ interior (homeomorphicClosedDisk (side b))) := by
    rcases properArc_pair_lies_in_crosscut_side_of_open_avoidance H L R cover seam leftSeam
        left_boundary right_boundary (moved k.val) (new.arm k.val)
        (leftSeam rootOnSeam).2 (rightSeam rootOnSeam).2
        (new.exitOn k.val) (movedInside k.val) (fun t mid => new.inside k.val t mid.2)
        (by rw [seamRange]; exact not_or.mpr ⟨targetOff k.prop.1,targetOff k.prop.2⟩)
        (fun t mid => by
          rw [seamRange,← firstRange,← lastRange]
          exact not_or.mpr ⟨movedApart k.prop.1 t mid,movedApart k.prop.2 t mid⟩)
        (fun t mid => by
          rw [seamRange]
          exact not_or.mpr ⟨newApart k.prop.1 t mid,newApart k.prop.2 t mid⟩) with left | right
    · exact ⟨false,left⟩
    · exact ⟨true,right⟩
  choose branch fitting using each
  let Child (b : Bool) := {k : Other // branch k = b}
  let original {b : Bool} (k : Child b) : A := k.val.val
  have originalInj (b : Bool) : Function.Injective (original (b := b)) :=
    Subtype.val_injective.comp Subtype.val_injective
  have solveSide (b : Bool) : ∃ h : Plane ≃ₜ Plane,
      EqOn h id (interior (homeomorphicClosedDisk (side b)))ᶜ ∧
      ∀ k : Child b, ∀ t : I, h (moved (original k) t) = new.arm (original k) t := by
    have inSide (k : Child b) := k.prop ▸ fitting k.val
    exact exists_relativeDiskHomeomorph_matchingProperArcFamily_of_open_avoidance
      (side b) (fun _ => finish) (exit ∘ original)
      (fun k => moved (original k)) (fun k => new.arm (original k))
      (fun k => movedSimple (original k)) (fun k => new.simple (original k))
      (fun k => (inSide k).1) (fun k => (inSide k).2.1)
      (fun k => (inSide k).2.2.1) (fun k => (inSide k).2.2.2)
      (fun _ _ apart => movedApart ((originalInj b).ne apart))
      (fun _ _ apart => newApart ((originalInj b).ne apart))
      (fun _ _ apart => targetOff ((originalInj b).ne apart))
  obtain ⟨hL,fixL,readAtL⟩ := solveSide false
  obtain ⟨hR,fixR,readAtR⟩ := solveSide true
  have hL_keeps_right {x : Plane} (on : x ∈ homeomorphicClosedDisk R) : hL x = x :=
    fixL (fun hit => (leftSeam (seam ▸ ⟨interior_subset hit,on⟩)).2 hit)
  have hR_keeps_left {x : Plane} (on : x ∈ homeomorphicClosedDisk L) : hR x = x :=
    fixR (fun hit => (rightSeam (seam ▸ ⟨on,interior_subset hit⟩)).2 hit)
  have keepSeam {x : Plane} (on : x ∈ range seamArc) : hR (hL x) = x := by
    have both : x ∈ homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R := seam.symm ▸ on
    rw [hL_keeps_right both.2,hR_keeps_left both.1]
  refine ⟨(first.trans hL).trans hR,?_,?_⟩
  · intro x outside
    change hR (hL (first x)) = x
    have keepLeft : hL x = x := fixL (fun hit => outside (interior_mono leftSub hit))
    have keepRight : hR x = x := fixR (fun hit => outside (interior_mono rightSub hit))
    rw [fixFirst outside,keepLeft,keepRight]
  · intro k t
    change hR (hL (moved k t)) = new.arm k t
    by_cases isFirst : k = i
    · subst k
      rw [movedRead,firstRead]
      exact keepSeam (seamRange.symm ▸ Or.inl (mem_range_self t))
    by_cases isLast : k = j
    · subst k
      rw [movedRead,lastRead]
      exact keepSeam (seamRange.symm ▸ Or.inr (mem_range_self t))
    let l : Other := ⟨k,isFirst,isLast⟩
    cases chosen : branch l
    · let a : Child false := ⟨l,chosen⟩
      have inSide := chosen ▸ fitting l
      have on : new.arm k t ∈ homeomorphicClosedDisk L :=
        arcPoint_mem_closedDisk L (new.arm k) inSide.1 inSide.2.1 inSide.2.2.2 t
      exact (congrArg hR (readAtL a t)).trans (hR_keeps_left on)
    · let a : Child true := ⟨l,chosen⟩
      have inSide := chosen ▸ fitting l
      have on : moved k t ∈ homeomorphicClosedDisk R :=
        arcPoint_mem_closedDisk R (moved k) inSide.1 inSide.2.1 inSide.2.2.1 t
      exact (congrArg hR (hL_keeps_right on)).trans (readAtR a t)

/-- The matching homeomorphism is obtained by an ambient isotopy fixed outside
the open disk. -/
theorem exists_isotopy_matching {A : Type*} [Finite A] {H : Plane ≃ₜ Plane}
    {start finish : Plane} {exit : A → Plane}
    (old : ProperVertexStar A H start exit) (new : ProperVertexStar A H finish exit)
    {i j : A} (different : i ≠ j) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧
      (∀ k (t : I), slice 1 (old.arm k t) = new.arm k t) ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  obtain ⟨h,fixed,reads⟩ := old.exists_homeomorph_matching new different
  obtain ⟨slice,start,finish,keeps,move,undo⟩ := exists_relativeDiskAlexanderIsotopy H h fixed
  exact ⟨slice,start,fun k t => finish.symm ▸ reads k t,keeps,move,undo⟩

end ProperVertexStar

end PlanarHom.MultiGraph
