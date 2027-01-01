module

public import PlanarHom.PlanarVertexPatchAssembly
public import PlanarHom.FisherMonotonePath
public import Mathlib.Tactic

/-!
# Radial star patches at trimmed host vertices

Every incident half-edge port is joined to its original vertex center by a
straight radial occurrence. Distinct rays meet only at that center. The
result is a local plane drawing whose private vertex and open edge interiors
lie strictly inside the trimming ball, with exact named port positions.
-/

@[expose] public section

noncomputable section
open Set unitInterval
open scoped Convex
namespace PlanarHom.MultiGraph
namespace PlaneDrawing.Trimming
variable {V E : Type*} {G : MultiGraph V E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r) (v : V)

/-- One center vertex and one separate radial edge for each port occurrence. -/
def radialStarGraph : MultiGraph (T.PortAt v ⊕ Unit) (T.PortAt v) where
  src _ := .inr ()
  dst p := .inl p

theorem port_distance_at (p : T.PortAt v) :
    dist (T.port p.val) (d.point v) = r := by
  simpa [p.property] using T.port_distance p.val

theorem straightCurve_distance_center (c p : Plane) (t : I) :
    dist (Fisher.straightCurve c p t) c = (t : ℝ) * dist p c := by
  have hcurve : Fisher.straightCurve c p t = AffineMap.lineMap c p (t : ℝ) := by
    simp [Fisher.straightCurve, AffineMap.lineMap_apply_module]
  rw [hcurve, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.2.1,
    dist_comm c p]

theorem starCurve_distance (p : T.PortAt v) (t : I) :
    dist (Fisher.straightCurve (d.point v) (T.port p.val) t) (d.point v) =
      (t : ℝ) * r := by
  rw [straightCurve_distance_center, T.port_distance_at v p]

/-- The actual radial star drawing at the trimmed host ports. -/
def radialStarDrawing (hr0 : 0 < r) : PlaneDrawing (T.radialStarGraph v) where
  point
    | .inl p => T.port p.val
    | .inr _ => d.point v
  point_injective := by
    intro a b h
    cases a with
    | inl p =>
      cases b with
      | inl q =>
        apply congrArg Sum.inl
        exact Subtype.ext (T.port_injective h)
      | inr _ =>
        change T.port p.val = d.point v at h
        have hd := T.port_distance_at v p
        rw [h,dist_self] at hd
        exact False.elim (by linarith)
    | inr a =>
      cases b with
      | inl q =>
        change d.point v = T.port q.val at h
        have hd := T.port_distance_at v q
        rw [← h,dist_self] at hd
        exact False.elim (by linarith)
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)
  curve p := Fisher.straightCurve (d.point v) (T.port p.val)
  curve_zero p := Fisher.straightCurve_zero _ _
  curve_one p := Fisher.straightCurve_one _ _
  interior_injective := by
    intro p q s t hs ht heq
    by_cases hpq : p = q
    · subst q
      have hd := congrArg (fun z => dist z (d.point v)) heq
      rw [T.starCurve_distance v p s, T.starCurve_distance v p t] at hd
      exact ⟨rfl, Subtype.ext (mul_right_cancel₀ hr0.ne' hd)⟩
    · have hport : T.port p.val ≠ T.port q.val :=
        T.port_injective.ne (Subtype.val_injective.ne hpq)
      have hz := radial_intersection hr0 (T.port_distance_at v p)
        (T.port_distance_at v q) hport
        (Fisher.straightCurve_mem_segment _ _ s)
        (show Fisher.straightCurve (d.point v) (T.port p.val) s ∈
          [d.point v -[ℝ] T.port q.val] by
          rw [heq]
          exact Fisher.straightCurve_mem_segment _ _ t)
      have hd := T.starCurve_distance v p s
      rw [hz,dist_self] at hd
      exact False.elim (by nlinarith [mul_pos hs.1 hr0])
  interior_avoids := by
    intro p t ht a heq
    cases a with
    | inl q =>
      have hboundary : r ≤ dist (Fisher.straightCurve (d.point v)
          (T.port p.val) t) (d.point v) := by
        rw [heq, T.port_distance_at v q]
      have hd := T.starCurve_distance v p t
      nlinarith [mul_pos (sub_pos.mpr ht.2) hr0]
    | inr _ =>
      have hd := T.starCurve_distance v p t
      rw [heq,dist_self] at hd
      nlinarith [mul_pos ht.1 hr0]

theorem radialStar_port (hr0 : 0 < r) (p : T.PortAt v) :
    (T.radialStarDrawing v hr0).point (.inl p) = T.port p.val := rfl

theorem radialStar_private_inside (hr0 : 0 < r) (w : Unit) :
    dist ((T.radialStarDrawing v hr0).point (.inr w)) (d.point v) < r := by
  change dist (d.point v) (d.point v) < r
  simpa using hr0

theorem radialStar_curve_inside (hr0 : 0 < r) (p : T.PortAt v) (t : I)
    (ht : Inside t) :
    dist ((T.radialStarDrawing v hr0).curve p t) (d.point v) < r := by
  change dist (Fisher.straightCurve (d.point v) (T.port p.val) t) (d.point v) < r
  rw [T.starCurve_distance v p t]
  nlinarith [mul_pos (sub_pos.mpr ht.2) hr0]

end PlaneDrawing.Trimming
end PlanarHom.MultiGraph
