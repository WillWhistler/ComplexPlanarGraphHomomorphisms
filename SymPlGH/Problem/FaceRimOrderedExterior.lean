module

public import SymPlGH.Problem.Ordered.OrderedFaceLeadCollapse
public import SymPlGH.Problem.RoundDiskChord
public import SymPlGH.Problem.ExteriorCircleOrderedCut
public import PlanarHom.PlaneDrawingMap
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cut the exterior of a measured face at its omitted base point

The Cayley height is continuous and injective on the open loop
clock. Choosing the corresponding horizontal direction preserves
the printed terminal order on the same incidence graph.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval
open SymPlGH PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart
open PlanarHom.PlanarityCircleCrossing PlanarHom.HardcoreLogicGadgets


variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) {n : ℕ} (ports : Fin n ↪ V)

/-- An actual face wall can be flattened on its exterior, with the
ordered original ports on the axis and every open curve above it. -/
theorem exists_orderedExterior_ofFaceRim
    (H : Plane ≃ₜ Plane) (f : ℝ → Plane)
    (continuous : ContinuousOn f unitInterval) (simple : InjOn f (Ico 0 1))
    (rim : f '' unitInterval = H '' Metric.sphere (0 : Plane) 1)
    (time : Fin n → ℝ) (order : StrictMono time) (within : ∀ i, time i ∈ Ioo 0 1)
    (atMark : ∀ i, D.point (ports i) = f (time i))
    (boundaryOnly : D.support ∩ homeomorphicClosedDisk H = range (D.point ∘ ports)) :
    Nonempty (OrderedPortDrawing G ports) := by
  let coord := (roundDiskChart H).symm
  let pole := coord (f 0)
  let d := mapPlaneDrawing D ⟨coord,coord.continuous⟩ coord.injective
  have circle (t : ℝ) (inside : t ∈ unitInterval) : rayLength (coord (f t)) = 1 := by
    apply (roundDiskChart_mem_frontier H).mp
    rw [homeomorphicClosedDisk_frontier_eq,← rim]
    exact mem_image_of_mem f inside
  have poleUnit : rayLength pole = 1 := circle 0 ⟨le_rfl,zero_le_one⟩
  have onCircle (i : Fin n) : rayLength (d.point (ports i)) = 1 := by
    change rayLength (coord (D.point (ports i))) = 1
    rw [atMark]
    exact circle _ (Ioo_subset_Icc_self (within i))
  have onPole (t : ℝ) (interior : t ∈ Ioo (0 : ℝ) 1) : coord (f t) ≠ pole := by
    intro equal
    have same := simple ⟨interior.1.le,interior.2⟩ ⟨le_rfl,zero_lt_one⟩ (coord.injective equal)
    exact interior.1.ne' same
  have pointOutside (v : V) : 1 ≤ (d.point v).1^2 + (d.point v).2^2 := by
    by_cases inDisk : D.point v ∈ homeomorphicClosedDisk H
    · obtain ⟨i,atI⟩ := boundaryOnly.subset ⟨Or.inl ⟨v,rfl⟩,inDisk⟩
      have same := D.point_injective atI
      rw [← same,← rayLength_sq,onCircle]
      norm_num
    · have outside : 1 < rayLength (d.point v) := lt_of_not_ge (fun loc =>
        inDisk ((roundDiskChart_mem_closedDisk H).mpr loc))
      rw [← rayLength_sq]
      exact (one_lt_pow₀ outside (by decide : 2 ≠ 0)).le
  have curveOutside (e : E) (t : I) (inside : Inside t) : 1 < (d.curve e t).1^2 + (d.curve e t).2^2 := by
    have out : D.curve e t ∉ homeomorphicClosedDisk H := by
      intro inDisk
      obtain ⟨i,eq⟩ := boundaryOnly.subset ⟨Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩),inDisk⟩
      exact D.interior_avoids e t inside (ports i) eq.symm
    have outside : 1 < rayLength (d.curve e t) := lt_of_not_ge (fun loc =>
        out ((roundDiskChart_mem_closedDisk H).mpr loc))
    rw [← rayLength_sq]
    exact one_lt_pow₀ outside (by decide : 2 ≠ 0)
  have pointAvoid (v : V) : d.point v ≠ pole := by
    intro hit
    have read : rayLength (coord (D.point v)) = 1 := by
      change rayLength (d.point v) = 1
      rw [hit,poleUnit]
    have inDisk : D.point v ∈ homeomorphicClosedDisk H := (roundDiskChart_mem_closedDisk H).mpr read.le
    obtain ⟨i,atI⟩ := boundaryOnly.subset ⟨Or.inl ⟨v,rfl⟩,inDisk⟩
    have old : D.point v = f (time i) := atI.symm.trans (atMark i)
    exact onPole _ (within i) ((congrArg coord old).symm.trans hit)
  let q (t : ℝ) := coord (f t)
  let rotated := rotate pole ∘ q
  let heights (t : ℝ) := height pole (q t)
  have qContinuous : ContinuousOn q (Ioo 0 1) :=
    coord.continuous.comp_continuousOn (continuous.mono Ioo_subset_Icc_self)
  have rotContinuous : ContinuousOn rotated (Ioo 0 1) := by
    have rot : Continuous (rotate pole) := by unfold rotate; fun_prop
    exact rot.comp_continuousOn qContinuous
  have denContinuous : ContinuousOn (fun t => inverseDen (rotated t)) (Ioo 0 1) := by
    have den : Continuous inverseDen := by unfold inverseDen; fun_prop
    exact den.comp_continuousOn rotContinuous
  have heightContinuous : ContinuousOn heights (Ioo 0 1) := by
    change ContinuousOn (fun t => 2 * (rotated t).1 / inverseDen (rotated t)) _
    exact (continuousOn_const.mul rotContinuous.fst).div denContinuous
      (fun _ inside => (inverseDen_pos (rotate_ne_pole poleUnit (onPole _ inside))).ne')
  have heightSimple : InjOn heights (Ioo 0 1) := by
    intro x hx y hy same
    have equal := height_injective poleUnit (circle _ (Ioo_subset_Icc_self hx))
      (circle _ (Ioo_subset_Icc_self hy)) (onPole _ hx) (onPole _ hy) same
    exact simple ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ (coord.injective equal)
  have atHeight (i : Fin n) : height pole (d.point (ports i)) = heights (time i) := by
    change height pole (coord (D.point (ports i))) = _
    rw [atMark]
  rcases heightContinuous.strictMonoOn_of_injOn_Ioo zero_lt_one heightSimple with mono | anti
  · have increasing : StrictMono (fun i => height pole (d.point (ports i))) := by
      intro i j earlier
      change height pole (d.point (ports i)) < height pole (d.point (ports j))
      rw [atHeight,atHeight]
      exact mono (within i) (within j) (order earlier)
    let reverse := ExteriorCircleCut.orderedReverse d pole poleUnit pointOutside curveOutside pointAvoid ports
      onCircle increasing
    let flip : C(Plane,Plane) := ⟨fun p => (-p.1,p.2),by fun_prop⟩
    have flipInjective : Function.Injective flip := by
      intro p q eq
      change (-p.1,p.2) = (-q.1,q.2) at eq
      exact Prod.ext (neg_injective (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    let reflected := mapPlaneDrawing reverse.drawing flip flipInjective
    refine ⟨⟨reflected,reverse.nonnegative,reverse.curves,?_,?_⟩⟩
    · intro i
      have axis := reverse.axis i.rev
      change (reverse.drawing.point (ports i.rev.rev)).2 = 0 at axis
      rwa [Fin.rev_rev] at axis
    · intro i j earlier
      have less := reverse.order (show j.rev < i.rev from Fin.rev_lt_rev.mpr earlier)
      change (reverse.drawing.point (ports j.rev.rev)).1 < (reverse.drawing.point (ports i.rev.rev)).1 at less
      rw [Fin.rev_rev,Fin.rev_rev] at less
      exact neg_lt_neg less
  · let reversePorts := Fin.revPerm.toEmbedding.trans ports
    have increasing : StrictMono (fun i => height pole (d.point (reversePorts i))) := by
      intro i j earlier
      change height pole (d.point (ports i.rev)) < height pole (d.point (ports j.rev))
      rw [atHeight,atHeight]
      exact anti (within j.rev) (within i.rev) (order (Fin.rev_lt_rev.mpr earlier))
    let out := ExteriorCircleCut.orderedReverse d pole poleUnit pointOutside curveOutside pointAvoid
      reversePorts (fun i => onCircle i.rev) increasing
    have portsExact : Fin.revPerm.toEmbedding.trans reversePorts = ports := by
      ext i
      change ports i.rev.rev = ports i
      rw [Fin.rev_rev]
    exact ⟨portsExact ▸ out⟩

end PlanarHom.MultiGraph.PlaneDrawing
