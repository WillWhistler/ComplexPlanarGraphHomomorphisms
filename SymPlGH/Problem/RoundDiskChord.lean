module

public import SymPlGH.Problem.ProperDiskArcSides
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PolygonalNormals

/-!
# Straight crosscuts in a round coordinate chart

The line through two distinct rim points meets the disk exactly
in their chord. Its proper interior lies inside the disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval Polygonal RadialPottsAssemblyGeometry

/-- The round coordinates of the same marked disk. -/
def roundDiskChart (H : Plane ≃ₜ Plane) : Plane ≃ₜ Plane := DiskSquareMap.squareHomeomorph.trans H

/-- The round chart preserves the radius. -/
theorem roundDiskChart_radius (H : Plane ≃ₜ Plane) (x : Plane) :
    rayLength ((roundDiskChart H).symm x) = ‖H.symm x‖ := DiskSquareMap.rayLength_roundMap _

/-- A point lies in the disk exactly when its round chart preimage has length at most one. -/
theorem roundDiskChart_mem_closedDisk (H : Plane ≃ₜ Plane) {x : Plane} :
    x ∈ homeomorphicClosedDisk H ↔ rayLength ((roundDiskChart H).symm x) ≤ 1 := by
  rw [homeomorphicClosedDisk,H.image_eq_preimage_symm,roundDiskChart_radius]
  exact mem_closedBall_zero_iff

/-- A point lies on the disk frontier exactly when its round chart preimage has length one. -/
theorem roundDiskChart_mem_frontier (H : Plane ≃ₜ Plane) {x : Plane} :
    x ∈ frontier (homeomorphicClosedDisk H) ↔ rayLength ((roundDiskChart H).symm x) = 1 := by
  rw [homeomorphicClosedDisk_frontier_eq,H.image_eq_preimage_symm,roundDiskChart_radius]
  exact mem_sphere_zero_iff_norm

/-- A point lies in the disk interior exactly when its round chart preimage has length less than
    one. -/
theorem roundDiskChart_mem_interior (H : Plane ≃ₜ Plane) {x : Plane} :
    x ∈ interior (homeomorphicClosedDisk H) ↔ rayLength ((roundDiskChart H).symm x) < 1 := by
  rw [homeomorphicClosedDisk_interior_eq,H.image_eq_preimage_symm,roundDiskChart_radius]
  exact mem_ball_zero_iff (E := Plane)

/-- The Euclidean squared radius along an affine segment. -/
theorem rayLength_lineMap_sq (p q : Plane) (t : ℝ) :
    rayLength (AffineMap.lineMap p q t)^2 =
      (1-t)*rayLength p^2 + t*rayLength q^2 - t*(1-t)*rayLength (q-p)^2 := by
  simp only [rayLength_sq,AffineMap.lineMap_apply_module,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem rayLength_unit_lineMap_sq {p q : Plane} (pOn : rayLength p = 1) (qOn : rayLength q = 1)
    (t : ℝ) : rayLength (AffineMap.lineMap p q t)^2 = 1 - t*(1-t)*rayLength (q-p)^2 := by
  rw [rayLength_lineMap_sq,pOn,qOn]
  ring

/-- A segment from a point strictly inside the round disk stays
inside until its final endpoint in the closed disk. -/
theorem rayLength_lineMap_lt_one {p q : Plane} (pInside : rayLength p < 1) (qWithin : rayLength q ≤ 1)
    {t : ℝ} (nonnegative : 0 ≤ t) (short : t < 1) : rayLength (AffineMap.lineMap p q t) < 1 := by
  have pSquare : rayLength p^2 < 1 := by nlinarith [rayLength_nonneg p]
  have qSquare : rayLength q^2 ≤ 1 := by nlinarith [rayLength_nonneg q]
  have strict := mul_lt_mul_of_pos_left pSquare (sub_pos.mpr short)
  have weak := mul_le_mul_of_nonneg_left qSquare nonnegative
  have loss := mul_nonneg (mul_nonneg nonnegative (sub_nonneg.mpr short.le)) (sq_nonneg (rayLength (q-p)))
  have square := rayLength_lineMap_sq p q t
  nlinarith [rayLength_nonneg (AffineMap.lineMap p q t)]

/-- The straight chord in round coordinates, with the original endpoint names. -/
def roundDiskChord (H : Plane ≃ₜ Plane) (p q : Plane) : Path p q :=
  let C := roundDiskChart H
  ((Path.segment (C.symm p) (C.symm q)).map C.continuous).cast
    (C.apply_symm_apply p).symm (C.apply_symm_apply q).symm

/-- The chord between distinct points is injective. -/
theorem roundDiskChord_simple (H : Plane ≃ₜ Plane) {p q : Plane} (different : p ≠ q) :
    Function.Injective (roundDiskChord H p q) := (roundDiskChart H).injective.comp
      ((AffineMap.lineMap_injective ℝ ((roundDiskChart H).symm.injective.ne different)).comp Subtype.val_injective)

/-- The interior points of a chord between frontier points lie inside the disk. -/
theorem roundDiskChord_inside (H : Plane ≃ₜ Plane) {p q : Plane}
    (pOn : p ∈ frontier (homeomorphicClosedDisk H)) (qOn : q ∈ frontier (homeomorphicClosedDisk H))
    (different : p ≠ q) (t : I) (middle : Inside t) :
    roundDiskChord H p q t ∈ interior (homeomorphicClosedDisk H) := by
  let C := roundDiskChart H
  rw [roundDiskChart_mem_interior]
  change rayLength (C.symm (C (AffineMap.lineMap (C.symm p) (C.symm q) (t : ℝ)))) < 1
  rw [C.symm_apply_apply]
  have normRead := rayLength_unit_lineMap_sq (roundDiskChart_mem_frontier H |>.mp pOn)
    (roundDiskChart_mem_frontier H |>.mp qOn) (t : ℝ)
  have diff : C.symm q - C.symm p ≠ 0 := sub_ne_zero.mpr (C.symm.injective.ne different.symm)
  have a : 0 < (t : ℝ) := middle.1
  have b : 0 < 1-(t : ℝ) := sub_pos.mpr middle.2
  have strict := mul_pos (mul_pos a b) (sq_pos_of_pos (rayLength_pos_of_ne_zero diff))
  nlinarith [rayLength_nonneg (AffineMap.lineMap (C.symm p) (C.symm q) (t : ℝ))]

end PlanarHom.MultiGraph
