module

public import PlanarHom.CirclePoleChart
public import PlanarHom.PlanarityCircleCrossing

/-!
# A Möbius chart opening a small circle onto the axis

For a centre `a`, a radius `ρ > 0` and a unit pole direction `P`, the map
`chart a P ρ` is the Cayley transform of `CirclePoleChart`, composed with
a quarter turn: it sends the circle of radius `ρ` about `a` to the
horizontal axis (the point at direction `w` going to the height
`height P w`), the exterior of the disk to the open upper half-plane, and
it is continuous and injective away from the single point `a + ρ P` of the
circle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CircleChart

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityCircleCrossing

/-- The scaled offset `(z - a) / ρ`. -/
def offset (a : Plane) (ρ : ℝ) (z : Plane) : Plane := (ρ⁻¹ * (z.1 - a.1), ρ⁻¹ * (z.2 - a.2))

/-- The chart: a quarter turn of the Cayley transform at the pole `P`. -/
def chart (a P : Plane) (ρ : ℝ) (z : Plane) : Plane :=
  let q := rotate P (offset a ρ z)
  (2 * q.1 / inverseDen q, (q.1 ^ 2 + q.2 ^ 2 - 1) / inverseDen q)

/-- The squared distance from the centre. -/
def distSq (a z : Plane) : ℝ := (z.1 - a.1) ^ 2 + (z.2 - a.2) ^ 2

variable {a P : Plane} {ρ : ℝ}

/-- The squared norm of the offset is the squared distance over `ρ ^ 2`. -/
theorem offset_normSq (hρ : 0 < ρ) (z : Plane) :
    (offset a ρ z).1 ^ 2 + (offset a ρ z).2 ^ 2 = distSq a z / ρ ^ 2 := by
  simp only [offset, distSq]
  field_simp

/-- Rotation keeps the squared norm of the offset. -/
theorem rotate_normSq (hP : rayLength P = 1) (hρ : 0 < ρ) (z : Plane) :
    (rotate P (offset a ρ z)).1 ^ 2 + (rotate P (offset a ρ z)).2 ^ 2 = distSq a z / ρ ^ 2 := by
  rw [rotate_norm_sq, unit_sq hP, one_mul, offset_normSq hρ]

/-- The single singular point of the chart. -/
def polePoint (a P : Plane) (ρ : ℝ) : Plane := (a.1 + ρ * P.1, a.2 + ρ * P.2)

/-- The offset map hits the point `P` exactly at the pole point. -/
theorem offset_eq_iff (hρ : 0 < ρ) (z : Plane) : offset a ρ z = P ↔ z = polePoint a P ρ := by
  simp only [offset, polePoint, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]; field_simp; ring
    · rw [← h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    constructor <;> field_simp <;> ring

/-- A point other than the pole does not rotate to `(0, 1)`. -/
theorem rotate_ne_of_ne_pole (hP : rayLength P = 1) (hρ : 0 < ρ) {z : Plane}
    (hz : z ≠ polePoint a P ρ) : rotate P (offset a ρ z) ≠ (0, 1) := by
  intro h
  rw [← rotate_pole hP] at h
  exact hz ((offset_eq_iff hρ z).mp (rotate_injective hP h))

/-- Away from the pole, the denominator of the inverse Möbius chart is positive. -/
theorem den_pos (hP : rayLength P = 1) (hρ : 0 < ρ) {z : Plane} (hz : z ≠ polePoint a P ρ) :
    0 < inverseDen (rotate P (offset a ρ z)) :=
  inverseDen_pos (rotate_ne_of_ne_pole hP hρ hz)

/-- On the circle the chart lands on the axis, at the height of the direction. -/
theorem chart_circle (hP : rayLength P = 1) (hρ : 0 < ρ) {z : Plane}
    (on : distSq a z = ρ ^ 2) :
    chart a P ρ z = (height P (offset a ρ z), 0) := by
  have hq := rotate_normSq (a := a) hP hρ z
  rw [on, div_self (pow_ne_zero 2 hρ.ne')] at hq
  simp only [chart, height, halfPlaneMap, Prod.mk.injEq, true_and]
  rw [hq, sub_self, zero_div]

/-- Outside the circle the chart is strictly above the axis. -/
theorem chart_snd_pos (hP : rayLength P = 1) (hρ : 0 < ρ) {z : Plane}
    (out : ρ ^ 2 < distSq a z) : 0 < (chart a P ρ z).2 := by
  have hz : z ≠ polePoint a P ρ := by
    rintro rfl
    simp only [distSq, polePoint, add_sub_cancel_left, mul_pow] at out
    have := unit_sq hP
    nlinarith
  have hq := rotate_normSq (a := a) hP hρ z
  have big : 1 < distSq a z / ρ ^ 2 := by
    rw [one_lt_div (pow_pos hρ 2)]; exact out
  simp only [chart]
  apply div_pos _ (den_pos hP hρ hz)
  linarith

/-- The circle chart is injective off the pole. -/
theorem chart_injOn (hP : rayLength P = 1) (hρ : 0 < ρ) :
    Set.InjOn (chart a P ρ) {z | z ≠ polePoint a P ρ} := by
  intro z hz z' hz' h
  have e : halfPlaneMap (rotate P (offset a ρ z)) = halfPlaneMap (rotate P (offset a ρ z')) := by
    simp only [chart, Prod.mk.injEq] at h
    simp only [halfPlaneMap, Prod.mk.injEq]
    refine ⟨?_, h.1⟩
    have := h.2
    have e1 : (1 - (rotate P (offset a ρ z)).1 ^ 2 - (rotate P (offset a ρ z)).2 ^ 2) /
        inverseDen (rotate P (offset a ρ z)) =
        -(((rotate P (offset a ρ z)).1 ^ 2 + (rotate P (offset a ρ z)).2 ^ 2 - 1) /
        inverseDen (rotate P (offset a ρ z))) := by ring
    have e2 : (1 - (rotate P (offset a ρ z')).1 ^ 2 - (rotate P (offset a ρ z')).2 ^ 2) /
        inverseDen (rotate P (offset a ρ z')) =
        -(((rotate P (offset a ρ z')).1 ^ 2 + (rotate P (offset a ρ z')).2 ^ 2 - 1) /
        inverseDen (rotate P (offset a ρ z'))) := by ring
    rw [e1, e2, this]
  have := halfPlaneMap_injOn (rotate_ne_of_ne_pole hP hρ hz) (rotate_ne_of_ne_pole hP hρ hz') e
  have := rotate_injective hP this
  simp only [offset, Prod.mk.injEq] at this
  have hi : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
  obtain ⟨h1, h2⟩ := this
  exact Prod.ext (by have := mul_left_cancel₀ hi h1; linarith)
    (by have := mul_left_cancel₀ hi h2; linarith)

/-- The circle chart is continuous off the pole. -/
theorem chart_continuousOn (hP : rayLength P = 1) (hρ : 0 < ρ) :
    ContinuousOn (chart a P ρ) {z | z ≠ polePoint a P ρ} := by
  have hq : Continuous fun z => rotate P (offset a ρ z) := by
    unfold rotate offset; fun_prop
  have hd : Continuous fun z => inverseDen (rotate P (offset a ρ z)) := by
    unfold inverseDen; fun_prop
  have ne : ∀ z ∈ {z | z ≠ polePoint a P ρ}, inverseDen (rotate P (offset a ρ z)) ≠ 0 :=
    fun z hz => (den_pos hP hρ hz).ne'
  unfold chart
  refine ContinuousOn.prodMk ?_ ?_
  · exact ((continuous_const.mul hq.fst).continuousOn).div hd.continuousOn ne
  · exact (((hq.fst.pow 2).add (hq.snd.pow 2)).sub continuous_const).continuousOn.div
      hd.continuousOn ne

end SymPlGH.CircleChart
