module

public import SymPlGH.Problem.VertexRimComparison
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.RoundLegCrossing
/-!
# A free access arm from an original terminal in a swept region

An exact vertex disk in the supplied region retains every named
original dart. A fresh radial direction reaches a free cut on the
same disk, touching the old support only at the designated terminal.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn RibbonDrawing RadialPottsAssemblyGeometry CirclePoleChart

variable {V E : Type} {G : MultiGraph V E}

/-- Draw the radial access to a specified free point on the same
original vertex disk. Its range only meets the original graph at
the original terminal. -/
theorem ExactDrawingVertexDisk.exists_radialAccessAt {D : PlaneDrawing G} {v : V}
    {U : Set Plane} (C : ExactDrawingVertexDisk D v U) {x : Plane}
    (onRim : x ∈ frontier C.disk) (fresh : x ∉ D.support) :
    ∃ (d : UnitRay) (arm : Path (D.point v) x),
      d.val ∉ range C.direction ∧
      Function.Injective arm ∧
      range arm ⊆ C.disk ∧
      (∀ t : I, t ≠ 1 → arm t ∈ interior C.disk) ∧
      (∀ t : I, C.coordinates (arm t) = (C.radius*(t : ℝ)) • d.val) ∧
      range arm ∩ D.support = {D.point v} := by
  let tip : frontier C.disk := ⟨x,onRim⟩
  let d := C.rimCoordinates.symm tip
  have imageD : C.rimCoordinates d = tip := C.rimCoordinates.apply_symm_apply tip
  have readTip : C.coordinates.symm (C.radius • d.val) = x := congrArg Subtype.val imageD
  have offDirections : d.val ∉ range C.direction := by
    rintro ⟨a,read⟩
    have equal : (⟨C.direction a,C.direction_unit a⟩ : UnitRay) = d := Subtype.ext read
    have old := (C.rimCoordinates_direction a).symm.trans
      ((congrArg C.rimCoordinates equal).trans imageD)
    have on : x ∈ D.support ∩ frontier C.disk :=
      C.frontier_exact.symm ▸ mem_range.mpr ⟨a,congrArg Subtype.val old⟩
    exact fresh on.1
  have readRoot : D.point v = C.coordinates.symm 0 := by
    apply C.coordinates.injective
    rw [C.root_exact,C.coordinates.apply_symm_apply]
  let ray := Path.segment (0 : Plane) (C.radius • d.val)
  let arm := (ray.map C.coordinates.symm.continuous).cast readRoot readTip.symm
  have coordinate (t : I) : C.coordinates (arm t) = (C.radius*(t : ℝ)) • d.val := by
    change C.coordinates (C.coordinates.symm (ray t)) = _
    rw [C.coordinates.apply_symm_apply,Path.segment_apply,AffineMap.lineMap_apply_module',
      sub_zero,add_zero,smul_smul,mul_comm]
  have radius (t : I) : rayLength (C.coordinates (arm t)) = C.radius*(t : ℝ) := by
    first | rw [coordinate,rayLength_smul,abs_of_nonneg (mul_nonneg C.radius_pos.le t.prop.1),d.prop,mul_one] | (rw [coordinate]; dsimp only; rw [rayLength_smul, abs_of_nonneg (mul_nonneg C.radius_pos.le t.prop.1), d.prop, mul_one])
  have distinct : (0 : Plane) ≠ C.radius • d.val := by
    intro same
    have length := congrArg rayLength same
    rw [rayLength_smul,abs_of_pos C.radius_pos,d.prop,mul_one] at length
    exact C.radius_pos.ne' (length.symm.trans (by simp [rayLength]))
  have simple : Function.Injective arm :=
    C.coordinates.symm.injective.comp ((AffineMap.lineMap_injective ℝ distinct).comp Subtype.val_injective)
  have inside (t : I) : arm t ∈ C.disk := by
    have on : C.coordinates (arm t) ∈ {p : Plane | rayLength p ≤ C.radius} := by
      change rayLength (C.coordinates (arm t)) ≤ C.radius
      rw [radius]
      exact mul_le_of_le_one_right C.radius_pos.le t.prop.2
    obtain ⟨y,atDisk,whereY⟩ := C.round.symm ▸ on
    exact C.coordinates.injective whereY ▸ atDisk
  have proper (t : I) (before : t ≠ 1) : arm t ∈ interior C.disk := by
    by_contra outside
    have rim : arm t ∈ frontier C.disk := ⟨subset_closure (inside t),outside⟩
    have eq := (C.mem_frontier_iff_radius (arm t)).mp rim
    rw [radius] at eq
    have early : (t : ℝ) < 1 := lt_of_le_of_ne t.prop.2 (fun h => before (Subtype.ext h))
    exact ((mul_lt_mul_of_pos_left early C.radius_pos).trans_eq (mul_one C.radius)).ne eq
  have noTouch (t : I) (after : t ≠ 0) : arm t ∉ D.support := by
    intro on
    have positive : 0 < (t : ℝ) := lt_of_le_of_ne t.prop.1 (fun h => after (Subtype.ext h.symm))
    have radialPositive : 0 < C.radius*(t : ℝ) := mul_pos C.radius_pos positive
    have atStar : C.coordinates (arm t) ∈ Insert.insert (0 : Plane)
        (⋃ a, segment ℝ (0 : Plane) (C.radius • C.direction a)) :=
      C.support_exact ▸ mem_image_of_mem C.coordinates ⟨on,inside t⟩
    rcases mem_insert_iff.mp atStar with origin | spoke
    · have read := radius t
      rw [origin,show rayLength (0 : Plane) = 0 by simp [rayLength]] at read
      exact radialPositive.ne' read.symm
    · obtain ⟨a,along⟩ := mem_iUnion.mp spoke
      rw [segment_eq_image_lineMap] at along
      obtain ⟨s,hs,read⟩ := along
      rw [AffineMap.lineMap_apply_module',sub_zero,add_zero,smul_smul] at read
      have sPositive : 0 < s := lt_of_le_of_ne hs.1 (fun same => by
        rw [← same,zero_mul,zero_smul] at read
        have measure := radius t
        rw [← read,show rayLength (0 : Plane) = 0 by simp [rayLength]] at measure
        exact radialPositive.ne' measure.symm)
      have equal := congrArg circleRay (read.trans (coordinate t))
      rw [circleRay_smul_of_unit _ (mul_pos sPositive C.radius_pos) (C.direction_unit a),
        circleRay_smul_of_unit _ radialPositive d.prop] at equal
      exact offDirections ⟨a,equal⟩
  have fits : range arm ⊆ C.disk := by
    rintro _ ⟨t,rfl⟩
    exact inside t
  refine ⟨d,arm,offDirections,simple,fits,proper,coordinate,?_⟩
  ext y
  constructor
  · rintro ⟨⟨t,rfl⟩,on⟩
    have start : t = 0 := by by_contra live; exact noTouch t live on
    rw [start,arm.source]
    exact mem_singleton _
  · intro same
    rw [mem_singleton_iff.mp same]
    exact ⟨arm.source_mem_range,Or.inl ⟨v,rfl⟩⟩

end PlanarHom.MultiGraph.PlaneDrawing
