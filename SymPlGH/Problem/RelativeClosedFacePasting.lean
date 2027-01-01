module

public import SymPlGH.Problem.ClosedFaceBoundaryExtension
public import SymPlGH.Problem.Finite.FiniteClosedCoverHomeomorph
public import SymPlGH.Problem.BoundaryFixedDiskExtension

/-!
# Sew matching closed disk decompositions with a fixed rim

A single named skeleton map determines the restrictions to
all patch boundaries. Extend each restriction over its closed
Jordan face and paste the compatible maps and inverses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private def liftSubset {X : Type*} [TopologicalSpace X] {A B : Set X} (included : A ⊆ B) :
    A ≃ₜ (Subtype.val ⁻¹' A : Set B) where
  toFun x := ⟨⟨x.val,included x.prop⟩,x.prop⟩
  invFun x := ⟨x.val.val,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private def matchedSubset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (A : Set X) (B : Set Y) (fits : ∀ x, x ∈ A ↔ h x ∈ B) :
    A ≃ₜ B :=
  (h.image A).trans (Homeomorph.setCongr (by
    apply subset_antisymm
    · rintro _ ⟨x,here,rfl⟩
      exact (fits x).mp here
    · intro y there
      have locate : h (h.symm y) ∈ B := by rw [h.apply_symm_apply]; exact there
      exact ⟨h.symm y,(fits _).mpr locate,h.apply_symm_apply y⟩))

private theorem matches_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {A : Set X} {B : Set Y} (same : h '' A = B) (x : X) :
    x ∈ A ↔ h x ∈ B := by
  rw [← same]
  constructor
  · intro here
    exact ⟨x,here,rfl⟩
  · rintro ⟨y,here,equation⟩
    exact h.injective equation ▸ here

/-- Matching cell maps can prescribe the entire map on each cell,
including a labelled curve in its interior. The maps and their inverses
agree on seams because they extend one boundary homeomorphism. -/
theorem exists_relativeDiskMap_of_cellMaps {J : Type*} [Finite J]
    (outer : Plane ≃ₜ Plane) (source target : J → Plane ≃ₜ Plane)
    (sourceCover : (⋃ j, homeomorphicClosedDisk (source j)) = homeomorphicClosedDisk outer)
    (targetCover : (⋃ j, homeomorphicClosedDisk (target j)) = homeomorphicClosedDisk outer)
    (sourceMeet : ∀ i j, i ≠ j → homeomorphicClosedDisk (source i) ∩ homeomorphicClosedDisk (source j) ⊆
      frontier (homeomorphicClosedDisk (source i)))
    (targetMeet : ∀ i j, i ≠ j → homeomorphicClosedDisk (target i) ∩ homeomorphicClosedDisk (target j) ⊆
      frontier (homeomorphicClosedDisk (target i)))
    (boundary : (⋃ j, frontier (homeomorphicClosedDisk (source j))) ≃ₜ
      (⋃ j, frontier (homeomorphicClosedDisk (target j))))
    (faceRead : ∀ j (x : (⋃ j, frontier (homeomorphicClosedDisk (source j)) : Set Plane)),
      x.val ∈ frontier (homeomorphicClosedDisk (source j)) ↔
      (boundary x).val ∈ frontier (homeomorphicClosedDisk (target j)))
    (outerIncluded : frontier (homeomorphicClosedDisk outer) ⊆ ⋃ j, frontier (homeomorphicClosedDisk (source j)))
    (fixed : ∀ x : (⋃ j, frontier (homeomorphicClosedDisk (source j)) : Set Plane),
      x.val ∈ frontier (homeomorphicClosedDisk outer) → (boundary x).val = x.val)
    (ambient : J → Plane ≃ₜ Plane)
    (localImages : ∀ j, ambient j '' homeomorphicClosedDisk (source j) =
      homeomorphicClosedDisk (target j))
    (localRims : ∀ j (x : frontier (homeomorphicClosedDisk (source j))),
      ambient j x.val = (boundary ⟨x.val, mem_iUnion_of_mem j x.prop⟩).val) :
    ∃ h : (homeomorphicClosedDisk outer) ≃ₜ (homeomorphicClosedDisk outer),
      (∀ p : homeomorphicClosedDisk outer, ∀ on : p.val ∈ ⋃ j, frontier (homeomorphicClosedDisk (source j)),
        (h p).val = (boundary ⟨p.val,on⟩).val) ∧
      (∀ p : homeomorphicClosedDisk outer, p.val ∈ frontier (homeomorphicClosedDisk outer) → (h p).val = p.val) ∧
      ∃ slice : I → (Plane ≃ₜ Plane),
        slice 0 = Homeomorph.refl Plane ∧
        (∀ p : homeomorphicClosedDisk outer, slice 1 p.val = (h p).val) ∧
        (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk outer))ᶜ) ∧
        Continuous (fun p : I × Plane => slice p.1 p.2) ∧
        Continuous (fun p : I × Plane => (slice p.1).symm p.2) ∧
        ∀ i (p : Plane), p ∈ homeomorphicClosedDisk (source i) → slice 1 p = ambient i p := by
  let D := homeomorphicClosedDisk outer
  let A (i : J) := homeomorphicClosedDisk (source i)
  let B (i : J) := homeomorphicClosedDisk (target i)
  let rimsA := ⋃ j, frontier (A j)
  let rimsB := ⋃ j, frontier (B j)
  have sourcePoint (i : J) : frontier (A i) ⊆ rimsA := subset_iUnion (fun i => frontier (A i)) i
  have targetPoint (i : J) : frontier (B i) ⊆ rimsB := subset_iUnion (fun i => frontier (B i)) i
  let cellsA (i : J) : Set D := Subtype.val ⁻¹' A i
  let cellsB (i : J) : Set D := Subtype.val ⁻¹' B i
  have withinA (i : J) : A i ⊆ D := (subset_iUnion A i).trans sourceCover.subset
  have withinB (i : J) : B i ⊆ D := (subset_iUnion B i).trans targetCover.subset
  let patch (i : J) : cellsA i ≃ₜ cellsB i :=
    ((liftSubset (withinA i)).symm.trans (matchedSubset (ambient i) (A i) (B i)
      (matches_image (ambient i) (localImages i)))).trans (liftSubset (withinB i))
  have readsPatch (i : J) (u : cellsA i) : (patch i u).val.val = ambient i u.val.val := rfl
  have inversePatch (i : J) (u : cellsB i) :
      ((patch i).symm u).val.val = (ambient i).symm u.val.val := by
    apply (ambient i).injective
    rw [← readsPatch i ((patch i).symm u),(patch i).apply_symm_apply,(ambient i).apply_symm_apply]
  have fwd (i : J) {x : Plane} (here : x ∈ frontier (A i)) :
      ambient i x = (boundary ⟨x,sourcePoint i here⟩).val :=
    localRims i ⟨x,here⟩
  have bwd (i : J) {y : Plane} (here : y ∈ frontier (B i)) :
      (ambient i).symm y = (boundary.symm ⟨y,targetPoint i here⟩).val := by
    let p : rimsB := ⟨y,targetPoint i here⟩
    let q := boundary.symm p
    have atP : (boundary q).val = y := congrArg Subtype.val (boundary.apply_symm_apply p)
    have fits : q.val ∈ frontier (A i) := (faceRead i q).mpr (atP.symm ▸ here)
    have step : ambient i q.val = y := (fwd i fits).trans atP
    exact (congrArg (ambient i).symm step).symm.trans ((ambient i).symm_apply_apply q.val)
  have firstCover : (⋃ i, cellsA i) = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    have lives : x.val ∈ ⋃ i, A i := sourceCover.symm.subset x.prop
    obtain ⟨i,there⟩ := mem_iUnion.mp lives
    exact mem_iUnion.mpr ⟨i,there⟩
  have secondCover : (⋃ i, cellsB i) = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    have lives : x.val ∈ ⋃ i, B i := targetCover.symm.subset x.prop
    obtain ⟨i,there⟩ := mem_iUnion.mp lives
    exact mem_iUnion.mpr ⟨i,there⟩
  have firstClosed (i : J) : IsClosed (cellsA i) :=
    (homeomorphicClosedDisk_isCompact (source i)).isClosed.preimage continuous_subtypeVal
  have secondClosed (i : J) : IsClosed (cellsB i) :=
    (homeomorphicClosedDisk_isCompact (target i)).isClosed.preimage continuous_subtypeVal
  have compatible (i j : J) (p : D) (atI : p ∈ cellsA i) (atJ : p ∈ cellsA j) :
      (patch i ⟨p,atI⟩).val = (patch j ⟨p,atJ⟩).val := by
    by_cases same : i = j
    · subst j
      rfl
    · apply Subtype.ext
      rw [readsPatch,readsPatch]
      exact (fwd i (sourceMeet i j same ⟨atI,atJ⟩)).trans
        (fwd j (sourceMeet j i (Ne.symm same) ⟨atJ,atI⟩)).symm
  have inverses (i j : J) (p : D) (atI : p ∈ cellsB i) (atJ : p ∈ cellsB j) :
      ((patch i).symm ⟨p,atI⟩).val = ((patch j).symm ⟨p,atJ⟩).val := by
    by_cases same : i = j
    · subst j
      rfl
    · apply Subtype.ext
      rw [inversePatch,inversePatch]
      exact (bwd i (targetMeet i j same ⟨atI,atJ⟩)).trans
        (bwd j (targetMeet j i (Ne.symm same) ⟨atJ,atI⟩)).symm
  obtain ⟨h,localRead,_⟩ := exists_homeomorph_of_finiteClosedCover cellsA cellsB
    firstCover secondCover firstClosed secondClosed patch compatible inverses
  have tracks (p : D) (known : p.val ∈ rimsA) : (h p).val = (boundary ⟨p.val,known⟩).val := by
    obtain ⟨i,whereP⟩ := mem_iUnion.mp known
    have inI : p ∈ cellsA i := by
      change p.val ∈ A i
      have close : p.val ∈ closure (A i) := whereP.1
      exact (homeomorphicClosedDisk_isCompact (source i)).isClosed.closure_subset close
    exact (congrArg Subtype.val (localRead i ⟨p,inI⟩)).trans ((readsPatch i ⟨p,inI⟩).trans (fwd i whereP))
  have pinned (p : D) (place : p.val ∈ frontier D) : (h p).val = p.val :=
    (tracks p (outerIncluded place)).trans (fixed ⟨p.val,outerIncluded place⟩ place)
  obtain ⟨slice, starts, ends, fixedOutside, forward, inverse⟩ :=
    exists_relativeClosedDiskAlexanderIsotopy outer h pinned
  refine ⟨h, tracks, pinned, slice, starts, ends, fixedOutside, forward, inverse, ?_⟩
  intro i p inside
  let q : D := ⟨p, withinA i inside⟩
  exact (ends q).trans
    ((congrArg Subtype.val (localRead i ⟨q, inside⟩)).trans (readsPatch i ⟨q, inside⟩))

/-- A shared homeomorphism of the labelled cell boundaries
extends over both matching finite closed covers of the
ambient disk, fixing the outer boundary pointwise. -/
theorem exists_relativeDiskMap_of_matchedFaces {J : Type*} [Finite J]
    (outer : Plane ≃ₜ Plane) (source target : J → Plane ≃ₜ Plane)
    (sourceCover : (⋃ j, homeomorphicClosedDisk (source j)) = homeomorphicClosedDisk outer)
    (targetCover : (⋃ j, homeomorphicClosedDisk (target j)) = homeomorphicClosedDisk outer)
    (sourceMeet : ∀ i j, i ≠ j → homeomorphicClosedDisk (source i) ∩ homeomorphicClosedDisk (source j) ⊆
      frontier (homeomorphicClosedDisk (source i)))
    (targetMeet : ∀ i j, i ≠ j → homeomorphicClosedDisk (target i) ∩ homeomorphicClosedDisk (target j) ⊆
      frontier (homeomorphicClosedDisk (target i)))
    (boundary : (⋃ j, frontier (homeomorphicClosedDisk (source j))) ≃ₜ
      (⋃ j, frontier (homeomorphicClosedDisk (target j))))
    (faceRead : ∀ j (x : (⋃ j, frontier (homeomorphicClosedDisk (source j)) : Set Plane)),
      x.val ∈ frontier (homeomorphicClosedDisk (source j)) ↔
      (boundary x).val ∈ frontier (homeomorphicClosedDisk (target j)))
    (outerIncluded : frontier (homeomorphicClosedDisk outer) ⊆ ⋃ j, frontier (homeomorphicClosedDisk (source j)))
    (fixed : ∀ x : (⋃ j, frontier (homeomorphicClosedDisk (source j)) : Set Plane),
      x.val ∈ frontier (homeomorphicClosedDisk outer) → (boundary x).val = x.val) :
    ∃ h : (homeomorphicClosedDisk outer) ≃ₜ (homeomorphicClosedDisk outer),
      (∀ p : homeomorphicClosedDisk outer, ∀ on : p.val ∈ ⋃ j, frontier (homeomorphicClosedDisk (source j)),
        (h p).val = (boundary ⟨p.val,on⟩).val) ∧
      (∀ p : homeomorphicClosedDisk outer, p.val ∈ frontier (homeomorphicClosedDisk outer) → (h p).val = p.val) ∧
      ∃ slice : I → (Plane ≃ₜ Plane),
        slice 0 = Homeomorph.refl Plane ∧
        (∀ p : homeomorphicClosedDisk outer, slice 1 p.val = (h p).val) ∧
        (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk outer))ᶜ) ∧
        Continuous (fun p : I × Plane => slice p.1 p.2) ∧
        Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  let A (i : J) := homeomorphicClosedDisk (source i)
  let B (i : J) := homeomorphicClosedDisk (target i)
  let rimsA := ⋃ j, frontier (A j)
  let rimsB := ⋃ j, frontier (B j)
  have sourcePoint (i : J) : frontier (A i) ⊆ rimsA := subset_iUnion (fun i => frontier (A i)) i
  have targetPoint (i : J) : frontier (B i) ⊆ rimsB := subset_iUnion (fun i => frontier (B i)) i
  let rimPatch (i : J) : frontier (A i) ≃ₜ frontier (B i) :=
    ((liftSubset (sourcePoint i)).trans (matchedSubset boundary
      (Subtype.val ⁻¹' frontier (A i)) (Subtype.val ⁻¹' frontier (B i)) (faceRead i))).trans (liftSubset (targetPoint i)).symm
  have agreesRim (i : J) (x : frontier (A i)) :
      (rimPatch i x).val = (boundary ⟨x.val,sourcePoint i x.prop⟩).val := rfl
  have localMaps (i : J) := exists_ambientFaceMap_of_boundaryHomeomorph (source i) (target i) (rimPatch i)
  choose ambient localImages localRims using localMaps

  obtain ⟨h, reads, pinned, slice, starts, ends, fixedOutside, forward, inverse, _⟩ :=
    exists_relativeDiskMap_of_cellMaps outer source target sourceCover targetCover sourceMeet
      targetMeet boundary faceRead outerIncluded fixed ambient localImages
      (fun j x => (localRims j x).trans (agreesRim j x))
  exact ⟨h, reads, pinned, slice, starts, ends, fixedOutside, forward, inverse⟩

end PlanarHom.MultiGraph
