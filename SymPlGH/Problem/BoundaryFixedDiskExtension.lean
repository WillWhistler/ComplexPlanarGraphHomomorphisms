module

public import SymPlGH.Problem.RelativeDiskAlexander

/-!
# Extend a boundary-fixed map of a closed disk

The disk map and the identity agree on the common frontier.
Pasting them gives an ambient homeomorphism whose Alexander
isotopy fixes that same frontier and the whole exterior.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private def pasteDiskMap {K : Set Plane} (h : K → K) (x : Plane) : Plane := by
  classical
  exact if here : x ∈ K then (h ⟨x,here⟩).val else x

private theorem pasteDiskMap_on {K : Set Plane} (h : K → K) {x : Plane} (inside : x ∈ K) :
    pasteDiskMap h x = (h ⟨x,inside⟩).val := by
  classical
  simp only [pasteDiskMap,dite_eq_left inside]

private theorem pasteDiskMap_off {K : Set Plane} (h : K → K) {x : Plane} (outside : x ∉ K) :
    pasteDiskMap h x = x := by
  classical
  simp only [pasteDiskMap,dite_eq_right outside]

private theorem pasteDiskMap_fixed {K : Set Plane} (h : K → K)
    (fixed : ∀ x : K, x.val ∈ frontier K → (h x).val = x.val) :
    EqOn (pasteDiskMap h) id (interior K)ᶜ := by
  intro x outside
  by_cases inside : x ∈ K
  · exact (pasteDiskMap_on h inside).trans (fixed ⟨x,inside⟩ ⟨subset_closure inside,outside⟩)
  · exact pasteDiskMap_off h inside

private theorem continuous_pasteDiskMap {K : Set Plane} (closed : IsClosed K) (h : K → K)
    (cont : Continuous h) (fixed : ∀ x : K, x.val ∈ frontier K → (h x).val = x.val) :
    Continuous (pasteDiskMap h) := by
  have onDisk : ContinuousOn (pasteDiskMap h) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp cont using 1
    funext x
    exact pasteDiskMap_on h x.prop
  have outside : ContinuousOn (pasteDiskMap h) (interior K)ᶜ :=
    continuous_id.continuousOn.congr (pasteDiskMap_fixed h fixed)
  have cover : K ∪ (interior K)ᶜ = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    by_cases hit : x ∈ K
    · exact Or.inl hit
    · exact Or.inr (fun h => hit (interior_subset h))
  exact continuousOn_univ.mp (cover ▸ onDisk.union_of_isClosed outside closed isOpen_interior.isClosed_compl)

private theorem pasteDiskMap_comp {K : Set Plane} (h g : K → K) (invert : Function.LeftInverse g h) :
    Function.LeftInverse (pasteDiskMap g) (pasteDiskMap h) := by
  intro x
  by_cases present : x ∈ K
  · rw [pasteDiskMap_on h present,pasteDiskMap_on g (h ⟨x,present⟩).prop]
    exact congrArg Subtype.val (invert ⟨x,present⟩)
  · rw [pasteDiskMap_off h present,pasteDiskMap_off g present]

/-- A self-homeomorphism on a closed plane region which fixes
its frontier extends by the identity on the exterior. -/
theorem exists_ambientBoundaryFixedExtension {K : Set Plane} (closed : IsClosed K) (h : K ≃ₜ K)
    (fixed : ∀ x : K, x.val ∈ frontier K → (h x).val = x.val) :
    ∃ H : Plane ≃ₜ Plane,
      (∀ x : K, H x.val = (h x).val) ∧ EqOn H id (interior K)ᶜ := by
  have inverse : ∀ x : K, x.val ∈ frontier K → (h.symm x).val = x.val := by
    intro x border
    have same : h x = x := Subtype.ext (fixed x border)
    exact congrArg Subtype.val ((congrArg h.symm same).symm.trans (h.symm_apply_apply x))
  let H : Plane ≃ₜ Plane :=
    { toFun := pasteDiskMap h
      invFun := pasteDiskMap h.symm
      left_inv := pasteDiskMap_comp h h.symm h.left_inv
      right_inv := pasteDiskMap_comp h.symm h h.right_inv
      continuous_toFun := continuous_pasteDiskMap closed h h.continuous fixed
      continuous_invFun := continuous_pasteDiskMap closed h.symm h.symm.continuous inverse }
  exact ⟨H,fun x => pasteDiskMap_on h x.prop,pasteDiskMap_fixed h fixed⟩

/-- A relative self-map of the marked closed disk has a
jointly continuous ambient isotopy fixed on its boundary and
exterior, terminating in the supplied disk map. -/
theorem exists_relativeClosedDiskAlexanderIsotopy (H : Plane ≃ₜ Plane)
    (h : (homeomorphicClosedDisk H) ≃ₜ (homeomorphicClosedDisk H))
    (fixed : ∀ x : homeomorphicClosedDisk H, x.val ∈ frontier (homeomorphicClosedDisk H) → (h x).val = x.val) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧
      (∀ x : homeomorphicClosedDisk H, slice 1 x.val = (h x).val) ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  obtain ⟨ambient,restricts,exterior⟩ :=
    exists_ambientBoundaryFixedExtension (homeomorphicClosedDisk_isCompact H).isClosed h fixed
  obtain ⟨slice,start,finish,keeps,move,undo⟩ := exists_relativeDiskAlexanderIsotopy H ambient exterior
  exact ⟨slice,start,fun x => finish.symm ▸ restricts x,keeps,move,undo⟩

end PlanarHom.MultiGraph
