module

public import SymPlGH.Problem.ProperDiskArcIsotopy
public import SymPlGH.Problem.ProperArcSideRetention
public import SymPlGH.Problem.RedexDiskCrosscutGluing

/-!
# Relative isotopy of a finite proper arc family

The first matched arc cuts the disk into two sides. Each remaining
pair belongs to a common side, where the same construction applies
with fewer arcs. All path parameters and boundary points are retained.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

universe u

/-- Every point of a proper path is in the closed disk, including its two named endpoints. -/
theorem arcPoint_mem_closedDisk (K : Plane ≃ₜ Plane) {p q : Plane}
    (path : Path p q) (pOn : p ∈ frontier (homeomorphicClosedDisk K))
    (qOn : q ∈ frontier (homeomorphicClosedDisk K))
    (inside : ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk K)) (t : I) :
    path t ∈ homeomorphicClosedDisk K := by
  have closed := (homeomorphicClosedDisk_isCompact K).isClosed
  by_cases start : t = 0
  · exact start ▸ (path.source.symm ▸ closed.closure_subset pOn.1)
  by_cases finish : t = 1
  · exact finish ▸ (path.target.symm ▸ closed.closure_subset qOn.1)
  exact interior_subset (inside t (PlaneDrawing.inside_of_ne_endpoints start finish))

private theorem relativeDiskMap_family (n : ℕ) :
    ∀ (A : Type u) [Fintype A], Fintype.card A = n →
    ∀ (H : Plane ≃ₜ Plane) (p q : A → Plane) (old new : ∀ i, Path (p i) (q i)),
    (∀ i, Function.Injective (old i)) → (∀ i, Function.Injective (new i)) →
    (∀ i, p i ∈ frontier (homeomorphicClosedDisk H)) →
    (∀ i, q i ∈ frontier (homeomorphicClosedDisk H)) →
    (∀ i (t : I), Inside t → old i t ∈ interior (homeomorphicClosedDisk H)) →
    (∀ i (t : I), Inside t → new i t ∈ interior (homeomorphicClosedDisk H)) →
    Pairwise (fun i j => ∀ t : I, Inside t → old i t ∉ range (old j)) →
    Pairwise (fun i j => ∀ t : I, Inside t → new i t ∉ range (new j)) →
    Pairwise (fun i j => q i ∉ range (new j)) →
    ∃ h : Plane ≃ₜ Plane, EqOn h id (interior (homeomorphicClosedDisk H))ᶜ ∧
      ∀ i (t : I), h (old i t) = new i t := by
  induction n using Nat.strong_induction_on with
  | ind n smaller =>
    intro A _ count H p q old new oldSimple newSimple pOn qOn oldInside newInside oldApart newApart targetOff
    classical
    by_cases inhabited : Nonempty A
    · obtain ⟨a⟩ := inhabited
      obtain ⟨iso,_,pivotRead,pivotFixed,_,_⟩ := exists_relativeDiskIsotopy_matchingProperArcs H
        (old a) (new a) (oldSimple a) (newSimple a) (pOn a) (qOn a) (oldInside a) (newInside a)
      let first := iso 1
      have fixFirst {x : Plane} (off : x ∉ interior (homeomorphicClosedDisk H)) : first x = x :=
        pivotFixed 1 off
      let moved (i : A) : Path (p i) (q i) := ((old i).map first.continuous).cast
        (fixFirst (pOn i).2).symm (fixFirst (qOn i).2).symm
      have movedRead (i : A) (t : I) : moved i t = first (old i t) := rfl
      have movedSimple (i : A) : Function.Injective (moved i) := first.injective.comp (oldSimple i)
      have movedInside (i : A) (t : I) (mid : Inside t) :
          moved i t ∈ interior (homeomorphicClosedDisk H) := by
        by_contra off
        have undo : old i t = moved i t := first.injective ((movedRead i t).symm.trans (fixFirst off).symm)
        exact off (undo ▸ oldInside i t mid)
      have movedApart : Pairwise (fun i j => ∀ t : I, Inside t → moved i t ∉ range (moved j)) := by
        intro i j apart t inside
        rintro ⟨s,same⟩
        exact oldApart apart t inside ⟨s,first.injective same⟩
      have movedPivot (i : A) (off : i ≠ a) (t : I) (inside : Inside t) :
          moved i t ∉ range (new a) := by
        have same : range (moved a) = range (new a) :=
          congrArg range (funext (fun t => (movedRead a t).trans (pivotRead t)))
        rw [← same]
        exact movedApart off t inside
      have distinct : p a ≠ q a := by
        intro same
        exact zero_ne_one (newSimple a ((new a).source.trans (same.trans (new a).target.symm)))
      obtain ⟨J,K,arcJ,arcK,rim,meeting⟩ := closedDisk_frontier_arcs H (pOn a) (qOn a) distinct
      obtain ⟨L,R,cover,readL,readR,seam⟩ := exists_properDiskArc_closedSides H rim arcJ arcK meeting.le
        (new a) (newSimple a) (pOn a) (qOn a) (newInside a)
      have leftSub : homeomorphicClosedDisk L ⊆ homeomorphicClosedDisk H := subset_union_left.trans cover.le
      have rightSub : homeomorphicClosedDisk R ⊆ homeomorphicClosedDisk H := subset_union_right.trans cover.le
      have leftSeam : range (new a) ⊆ frontier (homeomorphicClosedDisk L) := readL.symm ▸ subset_union_right
      have rightSeam : range (new a) ⊆ frontier (homeomorphicClosedDisk R) := readR.symm ▸ subset_union_right
      have left_boundary : frontier (homeomorphicClosedDisk L) ⊆
          frontier (homeomorphicClosedDisk H) ∪ range (new a) :=
        readL.symm ▸ union_subset_union (subset_union_left.trans rim.le) Subset.rfl
      have right_boundary : frontier (homeomorphicClosedDisk R) ⊆
          frontier (homeomorphicClosedDisk H) ∪ range (new a) :=
        readR.symm ▸ union_subset_union (subset_union_right.trans rim.le) Subset.rfl
      let Other := {i : A // i ≠ a}
      let side (b : Bool) : Plane ≃ₜ Plane := if b then R else L
      have each (i : Other) : ∃ b : Bool,
          p i.val ∈ frontier (homeomorphicClosedDisk (side b)) ∧
          q i.val ∈ frontier (homeomorphicClosedDisk (side b)) ∧
          (∀ t : I, Inside t → moved i.val t ∈ interior (homeomorphicClosedDisk (side b))) ∧
          (∀ t : I, Inside t → new i.val t ∈ interior (homeomorphicClosedDisk (side b))) := by
        rcases properArc_pair_lies_in_crosscut_side_of_open_avoidance H L R cover seam
            leftSeam left_boundary right_boundary (moved i.val) (new i.val)
            (fun h => (pOn i.val).2 (interior_mono leftSub h))
            (fun h => (pOn i.val).2 (interior_mono rightSub h))
            (qOn i.val) (movedInside i.val) (newInside i.val) (targetOff i.prop)
            (movedPivot i.val i.prop) (newApart i.prop) with left | right
        · exact ⟨false,left⟩
        · exact ⟨true,right⟩
      choose branch fitting using each
      let Child (b : Bool) := {i : Other // branch i = b}
      let original {b : Bool} (i : Child b) : A := i.val.val
      have originalInj (b : Bool) : Function.Injective (original (b := b)) :=
        Subtype.val_injective.comp Subtype.val_injective
      have solveSide (b : Bool) : ∃ h : Plane ≃ₜ Plane,
          EqOn h id (interior (homeomorphicClosedDisk (side b)))ᶜ ∧
          ∀ i : Child b, ∀ t : I, h (moved (original i) t) = new (original i) t := by
        let : Fintype (Child b) := Fintype.ofFinite _
        have size : Fintype.card (Child b) < n := by
          rw [← count]
          exact Fintype.card_lt_of_injective_not_surjective original (originalInj b)
            (fun surj => let ⟨i,yes⟩ := surj a; i.val.prop yes)
        have inSide (i : Child b) := i.prop ▸ fitting i.val
        exact smaller _ size (Child b) rfl (side b) (p ∘ original) (q ∘ original)
          (fun i => moved (original i)) (fun i => new (original i))
          (fun i => movedSimple (original i)) (fun i => newSimple (original i))
          (fun i => (inSide i).1) (fun i => (inSide i).2.1)
          (fun i => (inSide i).2.2.1) (fun i => (inSide i).2.2.2)
          (fun _ _ apart => movedApart ((originalInj b).ne apart))
          (fun _ _ apart => newApart ((originalInj b).ne apart))
          (fun _ _ apart => targetOff ((originalInj b).ne apart))
      obtain ⟨hL,fixL,readAtL⟩ := solveSide false
      obtain ⟨hR,fixR,readAtR⟩ := solveSide true
      have hL_keeps_right {x : Plane} (on : x ∈ homeomorphicClosedDisk R) : hL x = x := by
        exact fixL (fun hit => (leftSeam (seam ▸ ⟨interior_subset hit,on⟩)).2 hit)
      have hR_keeps_left {x : Plane} (on : x ∈ homeomorphicClosedDisk L) : hR x = x := by
        exact fixR (fun hit => (rightSeam (seam ▸ ⟨on,interior_subset hit⟩)).2 hit)
      refine ⟨(first.trans hL).trans hR,?_,?_⟩
      · intro x outside
        change hR (hL (first x)) = x
        have keepLeft : hL x = x := fixL (fun hit => outside (interior_mono leftSub hit))
        have keepRight : hR x = x := fixR (fun hit => outside (interior_mono rightSub hit))
        rw [fixFirst outside,keepLeft,keepRight]
      · intro i t
        change hR (hL (moved i t)) = new i t
        by_cases onPivot : i = a
        · subst i
          rw [movedRead,pivotRead]
          have onSeam : new a t ∈ range (new a) := mem_range_self t
          have onBoth : new a t ∈ homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R := seam.symm ▸ onSeam
          rw [hL_keeps_right onBoth.2,hR_keeps_left onBoth.1]
        · let j : Other := ⟨i,onPivot⟩
          cases chosen : branch j
          · let k : Child false := ⟨j,chosen⟩
            have inSide := chosen ▸ fitting j
            have on : new i t ∈ homeomorphicClosedDisk L :=
              arcPoint_mem_closedDisk L (new i) inSide.1 inSide.2.1 inSide.2.2.2 t
            exact (congrArg hR (readAtL k t)).trans (hR_keeps_left on)
          · let k : Child true := ⟨j,chosen⟩
            have inSide := chosen ▸ fitting j
            have on : moved i t ∈ homeomorphicClosedDisk R :=
              arcPoint_mem_closedDisk R (moved i) inSide.1 inSide.2.1 inSide.2.2.1 t
            exact (congrArg hR (hL_keeps_right on)).trans (readAtR k t)
    · exact ⟨Homeomorph.refl Plane,fun _ _ => rfl,fun i _ => (inhabited ⟨i⟩).elim⟩

/-- A boundary-fixed homeomorphism matches finite proper arc families
whose open arcs are disjoint. Starting endpoints may coincide. -/
theorem exists_relativeDiskHomeomorph_matchingProperArcFamily_of_open_avoidance {A : Type u} [Finite A]
    (H : Plane ≃ₜ Plane) (p q : A → Plane) (old new : ∀ i, Path (p i) (q i))
    (oldSimple : ∀ i, Function.Injective (old i)) (newSimple : ∀ i, Function.Injective (new i))
    (pOn : ∀ i, p i ∈ frontier (homeomorphicClosedDisk H))
    (qOn : ∀ i, q i ∈ frontier (homeomorphicClosedDisk H))
    (oldInside : ∀ i (t : I), Inside t → old i t ∈ interior (homeomorphicClosedDisk H))
    (newInside : ∀ i (t : I), Inside t → new i t ∈ interior (homeomorphicClosedDisk H))
    (oldApart : Pairwise (fun i j => ∀ t : I, Inside t → old i t ∉ range (old j)))
    (newApart : Pairwise (fun i j => ∀ t : I, Inside t → new i t ∉ range (new j)))
    (targetOff : Pairwise (fun i j => q i ∉ range (new j))) :
    ∃ h : Plane ≃ₜ Plane, EqOn h id (interior (homeomorphicClosedDisk H))ᶜ ∧
      ∀ i (t : I), h (old i t) = new i t := by
  let : Fintype A := Fintype.ofFinite _
  exact relativeDiskMap_family (Fintype.card A) A rfl H p q old new oldSimple newSimple
    pOn qOn oldInside newInside oldApart newApart targetOff

/-- An ambient boundary-fixed isotopy realizes the specified
pointwise match between two finite disjoint proper arc families. -/
theorem exists_relativeDiskIsotopy_matchingProperArcFamily {A : Type u} [Finite A]
    (H : Plane ≃ₜ Plane) (p q : A → Plane) (old new : ∀ i, Path (p i) (q i))
    (oldSimple : ∀ i, Function.Injective (old i)) (newSimple : ∀ i, Function.Injective (new i))
    (pOn : ∀ i, p i ∈ frontier (homeomorphicClosedDisk H))
    (qOn : ∀ i, q i ∈ frontier (homeomorphicClosedDisk H))
    (oldInside : ∀ i (t : I), Inside t → old i t ∈ interior (homeomorphicClosedDisk H))
    (newInside : ∀ i (t : I), Inside t → new i t ∈ interior (homeomorphicClosedDisk H))
    (oldApart : Pairwise (fun i j => Disjoint (range (old i)) (range (old j))))
    (newApart : Pairwise (fun i j => Disjoint (range (new i)) (range (new j)))) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧
      (∀ i (t : I), slice 1 (old i t) = new i t) ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  obtain ⟨h,fixed,reads⟩ := exists_relativeDiskHomeomorph_matchingProperArcFamily_of_open_avoidance
    H p q old new oldSimple newSimple pOn qOn oldInside newInside
    (fun _ _ different t _ => Set.disjoint_left.mp (oldApart different) (mem_range_self t))
    (fun _ _ different t _ => Set.disjoint_left.mp (newApart different) (mem_range_self t))
    (fun i _ different => Set.disjoint_left.mp (newApart different) (new i).target_mem_range)
  obtain ⟨slice,start,finish,keeps,move,undo⟩ := exists_relativeDiskAlexanderIsotopy H h fixed
  exact ⟨slice,start,fun i t => finish.symm ▸ reads i t,keeps,move,undo⟩

end PlanarHom.MultiGraph
