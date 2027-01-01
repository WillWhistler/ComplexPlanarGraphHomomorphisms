module

public import SymPlGH.Problem.ProperArcCollapse
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.JordanModelCoordinates
public import PlanarHom.SeparatedPlaneCollapses

/-!
# Move old terminals to a measured face rim

Each chosen lead is collapsed to its rim tip. The closed face disk
keeps an injective image, and the original graph keeps every vertex
and occurrence. Its only points on the resulting disk are the
original terminals, in the measured order.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph

open Set unitInterval


private theorem image_faceDisk_of_fibers
    (H : Plane ≃ₜ Plane) (F : C(Plane,Plane)) (proper : IsProperMap F)
    (onto : Function.Surjective F)
    (diskInjective : InjOn F (homeomorphicClosedDisk H))
    (interiorFiber : ∀ x ∈ interior (homeomorphicClosedDisk H), ∀ y, F y = F x → y = x)
    (J : Plane ≃ₜ Plane)
    (boundaryImage : F '' frontier (homeomorphicClosedDisk H) = J '' Metric.sphere (0 : Plane) 1) :
    F '' homeomorphicClosedDisk H = homeomorphicClosedDisk J := by
  let K := homeomorphicClosedDisk H
  let U := interior K
  have compact : IsCompact (F '' K) := (homeomorphicClosedDisk_isCompact H).image F.continuous
  have complement : (F '' U)ᶜ = F '' Uᶜ := by
    ext p
    constructor
    · intro absent
      obtain ⟨x,rfl⟩ := onto p
      exact ⟨x,fun present => absent ⟨x,present,rfl⟩,rfl⟩
    · rintro ⟨x,absent,rfl⟩ ⟨y,present,equal⟩
      exact absent ((interiorFiber y present x equal.symm) ▸ present)
  have openImage : IsOpen (F '' U) := by
    apply isClosed_compl_iff.mp
    rw [complement]
    exact proper.isClosedMap _ isOpen_interior.isClosed_compl
  have preOld : IsPreconnected U := by
    rw [show U = H '' Metric.ball (0 : Plane) 1 from homeomorphicClosedDisk_interior_eq H]
    exact (convex_ball _ _).isPreconnected.image _ H.continuous.continuousOn
  have pre : IsPreconnected (F '' U) := preOld.image F F.continuous.continuousOn
  have live : (F '' U).Nonempty := by
    apply Nonempty.image
    rw [show U = H '' Metric.ball (0 : Plane) 1 from homeomorphicClosedDisk_interior_eq H]
    exact ⟨H 0,0,Metric.mem_ball_self zero_lt_one,rfl⟩
  have closureImage : closure (F '' U) = F '' K := by
    apply subset_antisymm
    · exact closure_minimal (image_mono interior_subset) compact.isClosed
    · rintro _ ⟨x,onDisk,rfl⟩
      have near : x ∈ closure U := by
        change x ∈ closure (interior (homeomorphicClosedDisk H))
        rw [homeomorphicClosedDisk_closure_interior H]
        exact onDisk
      exact mem_closure_image F.continuous.continuousAt near
  have boundary : frontier (F '' U) = J '' Metric.sphere (0 : Plane) 1 := by
    rw [← boundaryImage,frontier,closureImage,openImage.interior_eq]
    change F '' K \ F '' U = F '' frontier K
    rw [frontier,(homeomorphicClosedDisk_isCompact H).isClosed.closure_eq]
    exact (Set.InjOn.image_sdiff_subset diskInjective interior_subset).symm
  exact closedRegion_eq_disk_of_frontier J compact openImage pre live closureImage boundary

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) {n : ℕ} (ports : Fin n ↪ V)
    (H : Plane ≃ₜ Plane) (f : ℝ → Plane) (time : Fin n → ℝ)
variable (lead : ∀ i, Path (D.point (ports i)) (f (time i)))

/-- The actual graph can bring distinct original terminals onto a
disjoint face disk, at their literal cyclic marks, without adding
any final vertices or edges. -/
theorem exists_atFaceRim_ofOrderedAccess
    (contour : ContinuousOn f unitInterval) (closed : f 0 = f 1) (simpleRim : InjOn f (Ico 0 1))
    (rim : f '' unitInterval = H '' Metric.sphere (0 : Plane) 1)
    (atTime : ∀ i, time i ∈ Ioo 0 1)
    (away : Disjoint (homeomorphicClosedDisk H) D.support)
    (leadOff : ∀ i (t : I), 0 < (t : ℝ) → lead i t ∉ D.support)
    (leadOut : ∀ i (t : I), t < 1 → lead i t ∉ homeomorphicClosedDisk H)
    (leadSimple : ∀ i, Function.Injective (lead i))
    (leadSeparate : Pairwise (fun i j => Disjoint (lead i '' Ioc (0 : I) 1) (lead j '' Ioc (0 : I) 1))) :
    ∃ (out : PlaneDrawing G) (J : Plane ≃ₜ Plane) (g : ℝ → Plane),
      ContinuousOn g unitInterval ∧ g 0 = g 1 ∧ InjOn g (Ico 0 1) ∧
      g '' unitInterval = J '' Metric.sphere (0 : Plane) 1 ∧
      (∀ i, out.point (ports i) = g (time i)) ∧
      out.support ∩ homeomorphicClosedDisk J = range (out.point ∘ ports) := by
  classical
  let K := homeomorphicClosedDisk H
  let S (i : Fin n) := range (lead i)
  let tip (i : Fin n) := f (time i)
  have tipRim (i : Fin n) : tip i ∈ frontier K := by
    rw [homeomorphicClosedDisk_frontier_eq,← rim]
    exact mem_image_of_mem f (Ioo_subset_Icc_self (atTime i))
  have tipOn (i : Fin n) : tip i ∈ S i := (lead i).target_mem_range
  have diskTouch (i : Fin n) (x : Plane) (onDisk : x ∈ K) (onLead : x ∈ S i) : x = tip i := by
    obtain ⟨t,rfl⟩ := onLead
    by_cases endTime : t = 1
    · rw [endTime,Path.target]
    · exact (leadOut i t (lt_of_le_of_ne le_top endTime) onDisk).elim
  have oldTouch (i : Fin n) (x : Plane) (onOld : x ∈ D.support) (onLead : x ∈ S i) :
      x = D.point (ports i) := by
    obtain ⟨t,rfl⟩ := onLead
    by_cases start : t = 0
    · rw [start,Path.source]
    · exact (leadOff i t (show (0 : I) < t from lt_of_le_of_ne bot_le (Ne.symm start)) onOld).elim
  have apart : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j distinct
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨t,equal⟩
    by_cases start : u = 0
    · rw [start,Path.source] at equal
      exact distinct (ports.injective (D.point_injective
        (oldTouch j _ (Or.inl ⟨ports i,rfl⟩) ⟨t,equal⟩)))
    by_cases first : t = 0
    · rw [first,Path.source] at equal
      exact leadOff i u (show (0 : I) < u from lt_of_le_of_ne bot_le (Ne.symm start)) (Or.inl ⟨ports j,equal⟩)
    · exact Set.disjoint_left.mp (leadSeparate distinct)
        ⟨u,⟨lt_of_le_of_ne bot_le (Ne.symm start),le_top⟩,rfl⟩
        ⟨t,⟨lt_of_le_of_ne bot_le (Ne.symm first),le_top⟩,equal⟩
  have localCollapse (i : Fin n) :
      ∃ C : ProperPlaneCollapse (S i) (tip i), ∀ j, j ≠ i → ∀ x ∈ S j, C.map x = x := by
    let keep := ⋃ j : {j : Fin n // j ≠ i}, S j.val
    have compact : IsCompact keep := isCompact_iUnion
      (fun (j : {j : Fin n // j ≠ i}) => isCompact_range (lead j.val).continuous)
    have clear : Disjoint keep (range (lead i).symm) := by
      rw [Path.symm_range]
      apply Set.disjoint_left.mpr
      rintro x member hit
      obtain ⟨j,atJ⟩ := mem_iUnion.mp member
      exact Set.disjoint_left.mp (apart j.prop) atJ hit
    have simple : Function.Injective (lead i).symm :=
      (leadSimple i).comp unitInterval.symm_involutive.injective
    obtain ⟨C,fixed⟩ := exists_properArcCollapse (lead i).symm simple compact clear
    have result : ∃ B : ProperPlaneCollapse (range (lead i).symm) (tip i),
        ∀ j, j ≠ i → ∀ x ∈ S j, B.map x = x :=
      ⟨C,fun j neq x hx => fixed x (mem_iUnion.mpr ⟨⟨j,neq⟩,hx⟩)⟩
    have supportRead : range (lead i).symm = S i := (lead i).symm_range
    rw [supportRead] at result
    exact result
  have stage (active : Finset (Fin n)) : ∃ C : SeparatedPlaneCollapse S active, ∀ i, C.map (tip i) = tip i := by
    induction active using Finset.induction_on with
    | empty => exact ⟨SeparatedPlaneCollapse.empty,fun _ => rfl⟩
    | @insert i active fresh ih =>
      obtain ⟨previous,oldTips⟩ := ih
      obtain ⟨one,fixed⟩ := localCollapse i
      refine ⟨previous.insert apart i fresh one fixed,?_⟩
      intro j
      change one.map (previous.map (tip j)) = tip j
      rw [oldTips]
      by_cases eq : j = i
      · subst j
        exact one.center_fixed
      · exact fixed j eq _ (tipOn j)
  obtain ⟨C,tips⟩ := stage Finset.univ
  have oldInjective : InjOn C.map D.support := by
    intro x hx y hy equal
    rcases (C.fibers x y).mp equal with direct | ⟨i,_,one,two⟩
    · exact direct
    · exact (oldTouch i x hx one).trans (oldTouch i y hy two).symm
  have diskInjective : InjOn C.map K := by
    intro x hx y hy equal
    rcases (C.fibers x y).mp equal with direct | ⟨i,_,one,two⟩
    · exact direct
    · exact (diskTouch i x hx one).trans (diskTouch i y hy two).symm
  have interiorFiber (x : Plane) (inside : x ∈ interior K) (y : Plane) (equal : C.map y = C.map x) :
      y = x := by
    rcases (C.fibers y x).mp equal with direct | ⟨i,_,_,onLead⟩
    · exact direct
    · rw [diskTouch i x (interior_subset inside) onLead] at inside
      exact ((tipRim i).2 inside).elim
  let out := D.mapOnSupport C.map oldInjective
  let g := C.map ∘ f
  have oldRimIn : f '' unitInterval ⊆ K := by
    rw [rim]
    exact Set.image_mono Metric.sphere_subset_closedBall
  have gContinuous : ContinuousOn g unitInterval := C.map.continuous.comp_continuousOn contour
  have gClosed : g 0 = g 1 := congrArg C.map closed
  have gSimple : InjOn g (Ico 0 1) := by
    intro x hx y hy equal
    exact simpleRim hx hy (diskInjective
      (oldRimIn (mem_image_of_mem f (Ico_subset_Icc_self hx)))
      (oldRimIn (mem_image_of_mem f (Ico_subset_Icc_self hy))) equal)
  obtain ⟨J,gRim⟩ := exists_ambientDiskChart_of_loop ⟨g,gContinuous,gClosed,gSimple,rfl⟩
  have boundaryImage : C.map '' frontier K = J '' Metric.sphere (0 : Plane) 1 := by
    rw [homeomorphicClosedDisk_frontier_eq,← rim,image_image]
    exact gRim.symm
  have sameDisk := image_faceDisk_of_fibers H C.map C.proper C.onto diskInjective interiorFiber J boundaryImage
  have atMark (i : Fin n) : out.point (ports i) = g (time i) :=
    (C.fibers _ _).mpr (Or.inr ⟨i,Finset.mem_univ _,(lead i).source_mem_range,tipOn i⟩)
  refine ⟨out,J,g,gContinuous,gClosed,gSimple,gRim.symm,atMark,?_⟩
  change (D.mapOnSupport C.map oldInjective).support ∩ homeomorphicClosedDisk J = _
  rw [D.support_mapOnSupport,← sameDisk]
  apply subset_antisymm
  · rintro p ⟨⟨x,onOld,rfl⟩,⟨y,onDisk,equal⟩⟩
    rcases (C.fibers y x).mp equal with same | ⟨i,_,_,onLead⟩
    · exact (Set.disjoint_left.mp away (same ▸ onDisk) onOld).elim
    · exact ⟨i,congrArg C.map (oldTouch i x onOld onLead).symm⟩
  · rintro p ⟨i,rfl⟩
    refine ⟨⟨D.point (ports i),Or.inl ⟨ports i,rfl⟩,rfl⟩,?_⟩
    exact ⟨tip i,oldRimIn (mem_image_of_mem f (Ioo_subset_Icc_self (atTime i))), (atMark i).symm⟩

end PlaneDrawing
end PlanarHom.MultiGraph
