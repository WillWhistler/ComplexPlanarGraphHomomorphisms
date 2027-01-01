module

public import SymPlGH.Problem.PairedOriginalVertexDisks

/-!
# Use the actual vertex rim as the radial comparison chart

A matched homeomorphism of the physical frontiers extends across the
chosen exact disks and tracks all old arms whose exit labels it preserves.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {D₀ D₁ : PlaneDrawing G}
variable {v : V} {U₀ U₁ : Set Plane}
variable (C₀ : ExactDrawingVertexDisk D₀ v U₀) (C₁ : ExactDrawingVertexDisk D₁ v U₁)

/-- The actual vertex frontier in its normalized physical coordinates. -/
theorem mem_frontier_iff_radius {D : PlaneDrawing G} {v : V} {U : Set Plane}
    (C : ExactDrawingVertexDisk D v U) (x : Plane) :
    x ∈ frontier C.disk ↔ rayLength (C.coordinates x) = C.radius := by
  have before : C.coordinates '' C.disk =
      homeomorphicClosedDisk (roundVertexDiskChart 0 C.radius_pos) := by
    rw [C.round,homeomorphicClosedDisk_roundVertexDiskChart]
    simp only [sub_zero]
  have read : C.coordinates '' frontier C.disk = {z | rayLength z = C.radius} := by
    rw [Homeomorph.image_frontier,before,frontier_roundVertexDiskChart]
    simp only [sub_zero]
  constructor
  · intro on
    show C.coordinates x ∈ {z | rayLength z = C.radius}
    rw [← read]
    exact mem_image_of_mem C.coordinates on
  · intro on
    obtain ⟨y,hy,eq⟩ := read.symm ▸ (show C.coordinates x ∈ {z | rayLength z = C.radius} from on)
    exact C.coordinates.injective eq ▸ hy

/-- The exact physical rim is the unit-ray circle in the supplied
radial coordinates. -/
def rimCoordinates {D : PlaneDrawing G} {v : V} {U : Set Plane}
    (C : ExactDrawingVertexDisk D v U) : UnitRay ≃ₜ frontier C.disk where
  toFun z := ⟨C.coordinates.symm (C.radius • z.val),by
    rw [mem_frontier_iff_radius,C.coordinates.apply_symm_apply,rayLength_smul,
      abs_of_pos C.radius_pos,z.prop,mul_one]⟩
  invFun x := ⟨C.radius⁻¹ • C.coordinates x.val,by
    rw [rayLength_smul,abs_of_pos (inv_pos.mpr C.radius_pos),(C.mem_frontier_iff_radius x.val).mp x.prop,
      inv_mul_cancel₀ C.radius_pos.ne']⟩
  left_inv z := by
    apply Subtype.ext
    change C.radius⁻¹ • C.coordinates (C.coordinates.symm (C.radius • z.val)) = z.val
    rw [C.coordinates.apply_symm_apply,inv_smul_smul₀ C.radius_pos.ne']
  right_inv x := by
    apply Subtype.ext
    change C.coordinates.symm (C.radius • (C.radius⁻¹ • C.coordinates x.val)) = x.val
    rw [smul_inv_smul₀ C.radius_pos.ne',C.coordinates.symm_apply_apply]
  continuous_toFun := by
    have scale : Continuous (fun _ : UnitRay => C.radius) := continuous_const
    have locate : Continuous (fun z : UnitRay => C.radius • z.val) :=
      scale.smul continuous_subtypeVal
    exact (C.coordinates.symm.continuous.comp locate).subtype_mk _
  continuous_invFun := by
    have scale : Continuous (fun _ : frontier C.disk => C.radius⁻¹) := continuous_const
    have locate : Continuous (fun x : frontier C.disk => C.coordinates x.val) :=
      C.coordinates.continuous.comp continuous_subtypeVal
    exact (scale.smul locate).subtype_mk _

/-- The rim coordinates of a dart's direction are the dart path at its cut time. -/
theorem rimCoordinates_direction {D : PlaneDrawing G} {v : V} {U : Set Plane}
    (C : ExactDrawingVertexDisk D v U) (a : {a : Dart E // (G.dartPair a).1 = v}) :
    C.rimCoordinates ⟨C.direction a,C.direction_unit a⟩ =
      ⟨D.dartPath a.val (C.cut a),C.cut_on_frontier a⟩ := by
  apply Subtype.ext
  apply C.coordinates.injective
  change C.coordinates (C.coordinates.symm (C.radius • C.direction a)) =
    C.coordinates (D.dartPath a.val (C.cut a))
  rw [C.coordinates.apply_symm_apply]
  simpa only [middleParameter_one,show ((1 : I) : ℝ) = 1 from rfl,mul_one] using (C.arm_exact a 1).symm

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk
