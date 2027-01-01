module

public import PlanarHom.PlaneDrawingMap
public import PlanarHom.RadialPottsAssemblyCircleCoordinates
public import PlanarHom.PolygonalStrips
public import Mathlib.Tactic

/-!
# Radial comparison of the Euclidean disk and the product-norm ball

The plane drawing uses the product norm, while the Cayley disk construction
uses Euclidean circles. The radial map below sends Euclidean radius to
product-norm radius, is continuous and injective, and transports a plane
drawing without changing its vertex or edge occurrences.
-/

@[expose] public section

noncomputable section
open Set unitInterval
open PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry

namespace PlanarHom.DiskSquareMap

/-- Rescale each ray so that its product norm equals its old Euclidean radius. -/
def squareMap (p : Plane) : Plane := (rayLength p / ‖p‖) • p

theorem norm_squareMap (p : Plane) : ‖squareMap p‖ = rayLength p := by
  by_cases hp : p = 0
  · subst p
    simp [squareMap, rayLength]
  · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [squareMap, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (rayLength_nonneg p) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'

theorem rayLength_le_two_norm (p : Plane) : rayLength p ≤ 2 * ‖p‖ := by
  have hx : |p.1| ≤ ‖p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _
  have hy : |p.2| ≤ ‖p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  have hsq := rayLength_sq p
  have hn : 0 ≤ ‖p‖ := norm_nonneg _
  have hr := rayLength_nonneg p
  have hx2 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg hn (abs_nonneg p.1)), sq_abs p.1]
  have hy2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (add_nonneg hn (abs_nonneg p.2)), sq_abs p.2]
  nlinarith

theorem squareMap_injective : Function.Injective squareMap := by
  intro p q h
  by_cases hp : p = 0
  · subst p
    have hr : rayLength q = 0 := by
      rw [← norm_squareMap, ← h]
      simp [squareMap]
    by_contra hq
    exact (rayLength_pos_of_ne_zero (Ne.symm hq)).ne' hr
  · have hq : q ≠ 0 := by
      intro heq
      subst q
      have hr : rayLength p = 0 := by
        rw [← norm_squareMap, h]
        simp [squareMap]
      exact (rayLength_pos_of_ne_zero hp).ne' hr
    have hlen : rayLength p = rayLength q := by
      rw [← norm_squareMap, ← norm_squareMap, h]
    have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hlp := rayLength_pos_of_ne_zero hp
    have hlq := rayLength_pos_of_ne_zero hq
    have hlenMap := congrArg rayLength h
    have hscale' :
        |rayLength p / ‖p‖| * rayLength p =
          |rayLength q / ‖q‖| * rayLength q := by
      simpa only [squareMap, rayLength_smul] using hlenMap
    have hscale : rayLength p / ‖p‖ = rayLength q / ‖q‖ := by
      rw [abs_of_pos (div_pos hlp hnp), abs_of_pos (div_pos hlq hnq), hlen] at hscale'
      have hh := mul_right_cancel₀ hlq.ne' hscale'
      simpa only [hlen] using hh
    exact (smul_right_injective Plane (div_ne_zero hlp.ne' hnp.ne'))
      (by simpa [squareMap, hscale] using h)

theorem squareMap_continuous : Continuous squareMap := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    intro q hq
    have hb := rayLength_le_two_norm q
    have hq' : 2 * ‖q‖ < ε := by
      rw [dist_zero_right] at hq
      linarith
    change dist (squareMap q) (squareMap 0) < ε
    rw [show squareMap 0 = 0 by simp [squareMap], dist_zero_right, norm_squareMap]
    exact lt_of_le_of_lt hb hq'
  · unfold squareMap
    exact ((continuous_rayLength.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hp)).smul continuousAt_id)

/-- Inverse radial rescaling: its Euclidean radius is the old product norm. -/
def roundMap (p : Plane) : Plane := (‖p‖ / rayLength p) • p

theorem rayLength_roundMap (p : Plane) : rayLength (roundMap p) = ‖p‖ := by
  by_cases hp : p = 0
  · subst p
    simp [roundMap, rayLength]
  · have hr : 0 < rayLength p := rayLength_pos_of_ne_zero hp
    rw [roundMap, rayLength_smul, abs_of_pos (div_pos (norm_pos_iff.mpr hp) hr)]
    exact div_mul_cancel₀ _ hr.ne'

theorem squareMap_roundMap (p : Plane) : squareMap (roundMap p) = p := by
  by_cases hp : p = 0
  · subst p
    simp [squareMap, roundMap]
  · have hr : 0 < rayLength p := rayLength_pos_of_ne_zero hp
    have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hcoef : 0 < ‖p‖ / rayLength p := div_pos hn hr
    have hnorm : ‖roundMap p‖ = (‖p‖ / rayLength p) * ‖p‖ := by
      rw [roundMap, norm_smul, Real.norm_eq_abs, abs_of_pos hcoef]
    rw [squareMap, rayLength_roundMap, hnorm, roundMap, smul_smul]
    have hfactor :
        (‖p‖ / ((‖p‖ / rayLength p) * ‖p‖)) *
          (‖p‖ / rayLength p) = 1 := by
      field_simp
    rw [hfactor, one_smul]

theorem squareMap_inside {p : Plane}
    (hp : p.1 ^ 2 + p.2 ^ 2 < 1) : ‖squareMap p‖ < 1 := by
  rw [norm_squareMap]
  have hsq := rayLength_sq p
  have hnon := rayLength_nonneg p
  nlinarith

def squareMapContinuous : C(Plane, Plane) where
  toFun := squareMap
  continuous_toFun := squareMap_continuous

theorem roundMap_continuous : Continuous roundMap := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro q hq
    have hb := norm_le_rayLength (roundMap q)
    rw [rayLength_roundMap] at hb
    change dist (roundMap q) (roundMap 0) < ε
    rw [show roundMap 0 = 0 by simp [roundMap], dist_zero_right]
    exact lt_of_le_of_lt hb (by simpa only [dist_zero_right] using hq)
  · unfold roundMap
    exact ((continuous_norm.continuousAt.div continuous_rayLength.continuousAt
      (rayLength_pos_of_ne_zero hp).ne').smul continuousAt_id)

theorem roundMap_squareMap (p : Plane) : roundMap (squareMap p) = p := by
  apply squareMap_injective
  rw [squareMap_roundMap]

/-- The radial disk-to-ball conversion is a homeomorphism of the plane. -/
def squareHomeomorph : Plane ≃ₜ Plane where
  toFun := squareMap
  invFun := roundMap
  left_inv := roundMap_squareMap
  right_inv := squareMap_roundMap
  continuous_toFun := squareMap_continuous
  continuous_invFun := roundMap_continuous

open Polygonal

/-- Both radial conversions preserve the sign of the oriented area of two rays. -/
theorem squareMap_cross (p q : Plane) :
    cross (squareMap p) (squareMap q) =
      (rayLength p / ‖p‖) * (rayLength q / ‖q‖) * cross p q := by
  simp [squareMap, cross_smul_left, cross_smul_right]
  ring

theorem roundMap_cross (p q : Plane) :
    cross (roundMap p) (roundMap q) =
      (‖p‖ / rayLength p) * (‖q‖ / rayLength q) * cross p q := by
  simp [roundMap, cross_smul_left, cross_smul_right]
  ring

theorem squareMap_cross_pos_iff {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    0 < cross (squareMap p) (squareMap q) ↔ 0 < cross p q := by
  rw [squareMap_cross]
  have hcoef : 0 < (rayLength p / ‖p‖) * (rayLength q / ‖q‖) :=
    mul_pos (div_pos (rayLength_pos_of_ne_zero hp) (norm_pos_iff.mpr hp))
      (div_pos (rayLength_pos_of_ne_zero hq) (norm_pos_iff.mpr hq))
  exact mul_pos_iff_of_pos_left hcoef

theorem roundMap_cross_pos_iff {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    0 < cross (roundMap p) (roundMap q) ↔ 0 < cross p q := by
  rw [roundMap_cross]
  have hcoef : 0 < (‖p‖ / rayLength p) * (‖q‖ / rayLength q) :=
    mul_pos (div_pos (norm_pos_iff.mpr hp) (rayLength_pos_of_ne_zero hp))
      (div_pos (norm_pos_iff.mpr hq) (rayLength_pos_of_ne_zero hq))
  exact mul_pos_iff_of_pos_left hcoef

end PlanarHom.DiskSquareMap

namespace PlanarHom.MultiGraph.PlaneDrawing
variable {V E : Type*} {G : MultiGraph V E}

/-- Radially map a Euclidean disk drawing into a product-norm ball drawing. -/
def mapSquareDisk (D : PlaneDrawing G) : PlaneDrawing G :=
  PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D
    PlanarHom.DiskSquareMap.squareMapContinuous
    PlanarHom.DiskSquareMap.squareMap_injective

theorem mapSquareDisk_point (D : PlaneDrawing G) (v : V) :
    (mapSquareDisk D).point v = PlanarHom.DiskSquareMap.squareMap (D.point v) := rfl

theorem mapSquareDisk_curve (D : PlaneDrawing G) (e : E) (t : I) :
    (mapSquareDisk D).curve e t = PlanarHom.DiskSquareMap.squareMap (D.curve e t) := rfl

end PlanarHom.MultiGraph.PlaneDrawing
