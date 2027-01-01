module

public import SymPlGH.Problem.ProperDiskArcBoundaryMap
public import SymPlGH.Problem.RelativeClosedFacePasting

/-!
# A relative isotopy carrying one proper crosscut to another

The matching closed cells are supplied by the two actual arcs.
The ambient family keeps the original boundary fixed, and its
last map carries every original arc point to its paired point.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private theorem union_boolean_patches {X : Type*} (F : Bool → Set X) :
    (⋃ i, F i) = F false ∪ F true := by
  ext x
  constructor
  · intro hit
    obtain ⟨i,here⟩ := mem_iUnion.mp hit
    cases i
    · exact Or.inl here
    · exact Or.inr here
  · rintro (first | second)
    · exact mem_iUnion.mpr ⟨false,first⟩
    · exact mem_iUnion.mpr ⟨true,second⟩

/-- Two simple proper paths with the same boundary endpoints
are carried into one another by a boundary-fixed disk
isotopy, preserving their specified path parameters. -/
theorem exists_relativeDiskIsotopy_matchingProperArcs (H : Plane ≃ₜ Plane) {p q : Plane}
    (old new : Path p q) (oldSimple : Function.Injective old) (newSimple : Function.Injective new)
    (pBoundary : p ∈ frontier (homeomorphicClosedDisk H))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (oldInside : ∀ t : I, Inside t → old t ∈ interior (homeomorphicClosedDisk H))
    (newInside : ∀ t : I, Inside t → new t ∈ interior (homeomorphicClosedDisk H)) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧
      (∀ t : I, slice 1 (old t) = new t) ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  let E := homeomorphicClosedDisk H
  let rim := frontier E
  have distinct : p ≠ q := by
    intro same
    exact zero_ne_one (oldSimple (old.source.trans (same.trans old.target.symm)))
  obtain ⟨a,b,first,second,whole,meeting⟩ := (homeomorphicClosedDisk_frontier_isJordan H).two_arcs
    (show euclideanCoordinates p ∈ euclideanCoordinates '' rim from ⟨p,pBoundary,rfl⟩)
    (show euclideanCoordinates q ∈ euclideanCoordinates '' rim from ⟨q,qBoundary,rfl⟩)
    (euclideanCoordinates.injective.ne distinct)
  let A := euclideanCoordinates ⁻¹' a
  let B := euclideanCoordinates ⁻¹' b
  have image (S : Set Schoenflies.Plane) : euclideanCoordinates '' (euclideanCoordinates ⁻¹' S) = S := by
    rw [image_preimage_eq_inter_range,euclideanCoordinates.surjective.range_eq,inter_univ]
  have rimRead : A ∪ B = rim := by
    apply euclideanCoordinates.injective.image_injective
    rw [image_union]
    exact (congrArg₂ (· ∪ ·) (image a) (image b)).trans whole
  have boundA : A ⊆ rim := subset_union_left.trans rimRead.subset
  have boundB : B ⊆ rim := subset_union_right.trans rimRead.subset
  have split : A ∩ B ⊆ ({p,q} : Set Plane) := by
    rintro x ⟨aX,bX⟩
    have hit : euclideanCoordinates x ∈ {euclideanCoordinates p,euclideanCoordinates q} :=
      meeting ▸ (show euclideanCoordinates x ∈ a ∩ b from ⟨aX,bX⟩)
    rcases hit with pX | qX
    · exact Or.inl (euclideanCoordinates.injective pX)
    · exact Or.inr (euclideanCoordinates.injective (mem_singleton_iff.mp qX))
  have aArc : Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q) :=
    (image a).symm ▸ first
  have bArc : Schoenflies.IsArcBetween (euclideanCoordinates '' B) (euclideanCoordinates p) (euclideanCoordinates q) :=
    (image b).symm ▸ second
  obtain ⟨L,R,covers,readL,readR,seam⟩ := exists_properDiskArc_closedSides H rimRead aArc bArc split old oldSimple
    pBoundary qBoundary oldInside
  obtain ⟨L',R',covers',readL',readR',seam'⟩ := exists_properDiskArc_closedSides H rimRead aArc bArc split new newSimple
    pBoundary qBoundary newInside
  obtain ⟨marked,fix,exactArc⟩ := exists_properDiskArc_boundaryMap H old new oldSimple newSimple pBoundary qBoundary oldInside newInside
  let source : Bool → Plane ≃ₜ Plane | false => L | true => R
  let target : Bool → Plane ≃ₜ Plane | false => L' | true => R'
  have sourceCover : (⋃ i, homeomorphicClosedDisk (source i)) = E :=
    (union_boolean_patches _).trans covers
  have targetCover : (⋃ i, homeomorphicClosedDisk (target i)) = E :=
    (union_boolean_patches _).trans covers'
  have sourceMeet (i j : Bool) (ne : i ≠ j) :
      homeomorphicClosedDisk (source i) ∩ homeomorphicClosedDisk (source j) ⊆ frontier (homeomorphicClosedDisk (source i)) := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · change homeomorphicClosedDisk L ∩ homeomorphicClosedDisk R ⊆ frontier (homeomorphicClosedDisk L)
      rw [seam,readL]
      exact subset_union_right
    · change homeomorphicClosedDisk R ∩ homeomorphicClosedDisk L ⊆ frontier (homeomorphicClosedDisk R)
      rw [inter_comm,seam,readR]
      exact subset_union_right
    · exact (ne rfl).elim
  have targetMeet (i j : Bool) (ne : i ≠ j) :
      homeomorphicClosedDisk (target i) ∩ homeomorphicClosedDisk (target j) ⊆ frontier (homeomorphicClosedDisk (target i)) := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · change homeomorphicClosedDisk L' ∩ homeomorphicClosedDisk R' ⊆ frontier (homeomorphicClosedDisk L')
      rw [seam',readL']
      exact subset_union_right
    · change homeomorphicClosedDisk R' ∩ homeomorphicClosedDisk L' ⊆ frontier (homeomorphicClosedDisk R')
      rw [inter_comm,seam',readR']
      exact subset_union_right
    · exact (ne rfl).elim
  have joined {P : Set Plane} : (A ∪ P) ∪ (B ∪ P) = rim ∪ P := by
    rw [← rimRead]
    ext x
    simp only [mem_union]
    tauto
  have skeleton : (⋃ i, frontier (homeomorphicClosedDisk (source i))) = rim ∪ range old :=
    (union_boolean_patches _).trans ((congrArg₂ (· ∪ ·) readL readR).trans joined)
  have skeleton' : (⋃ i, frontier (homeomorphicClosedDisk (target i))) = rim ∪ range new :=
    (union_boolean_patches _).trans ((congrArg₂ (· ∪ ·) readL' readR').trans joined)
  let boundary := ((Homeomorph.setCongr skeleton).trans marked).trans (Homeomorph.setCongr skeleton'.symm)
  have subRead (Q : Set Plane) (withinQ : Q ⊆ rim) (x : ↥(rim ∪ range old)) :
      x.val ∈ Q ∪ range old ↔ (marked x).val ∈ Q ∪ range new := by
    constructor
    · rintro (onQ | ⟨t,whereT⟩)
      · exact Or.inl ((fix x (withinQ onQ)).symm ▸ onQ)
      · have read : x = ⟨old t,Or.inr ⟨t,rfl⟩⟩ := Subtype.ext whereT.symm
        exact Or.inr ⟨t,(exactArc t).symm.trans (congrArg (fun u => (marked u).val) read).symm⟩
    · rintro (onQ | ⟨t,whereT⟩)
      · let y : ↥(rim ∪ range old) := ⟨(marked x).val,Or.inl (withinQ onQ)⟩
        have reads : x = y := marked.injective (Subtype.ext (fix y (withinQ onQ)).symm)
        exact Or.inl (congrArg Subtype.val reads ▸ onQ)
      · let y : ↥(rim ∪ range old) := ⟨old t,Or.inr ⟨t,rfl⟩⟩
        have reads : x = y := marked.injective (Subtype.ext (whereT.symm.trans (exactArc t).symm))
        exact Or.inr ⟨t,(congrArg Subtype.val reads).symm⟩
  have faceRead (i : Bool) (x : (⋃ i, frontier (homeomorphicClosedDisk (source i)) : Set Plane)) :
      x.val ∈ frontier (homeomorphicClosedDisk (source i)) ↔
      (boundary x).val ∈ frontier (homeomorphicClosedDisk (target i)) := by
    let u : ↥(rim ∪ range old) := ⟨x.val,skeleton.subset x.prop⟩
    cases i
    · change x.val ∈ frontier (homeomorphicClosedDisk L) ↔ (marked u).val ∈ frontier (homeomorphicClosedDisk L')
      rw [readL,readL']
      exact subRead A boundA u
    · change x.val ∈ frontier (homeomorphicClosedDisk R) ↔ (marked u).val ∈ frontier (homeomorphicClosedDisk R')
      rw [readR,readR']
      exact subRead B boundB u
  have rimIncluded : rim ⊆ ⋃ i, frontier (homeomorphicClosedDisk (source i)) :=
    subset_union_left.trans skeleton.symm.subset
  have pinned (x : (⋃ i, frontier (homeomorphicClosedDisk (source i)) : Set Plane))
      (on : x.val ∈ rim) : (boundary x).val = x.val :=
    fix ⟨x.val,skeleton.subset x.prop⟩ on
  obtain ⟨h,readSkeleton,_,slice,start,finish,keeps,move,undo⟩ := exists_relativeDiskMap_of_matchedFaces H source target
    sourceCover targetCover sourceMeet targetMeet boundary faceRead rimIncluded pinned
  have closedE : IsClosed E := (homeomorphicClosedDisk_isCompact H).isClosed
  have oldStays (t : I) : old t ∈ E := by
    by_cases atFirst : t = 0
    · rw [atFirst,old.source]
      exact closedE.closure_subset pBoundary.1
    by_cases atLast : t = 1
    · rw [atLast,old.target]
      exact closedE.closure_subset qBoundary.1
    exact interior_subset (oldInside t (PlaneDrawing.inside_of_ne_endpoints atFirst atLast))
  refine ⟨slice,start,?_,keeps,move,undo⟩
  intro t
  let pt : E := ⟨old t,oldStays t⟩
  have named : pt.val ∈ ⋃ i, frontier (homeomorphicClosedDisk (source i)) :=
    skeleton.symm.subset (Or.inr ⟨t,rfl⟩)
  exact (finish pt).trans ((readSkeleton pt named).trans (exactArc t))

end PlanarHom.MultiGraph
