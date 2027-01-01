module

public import PlanarHom.PlanarRadialStarPatch

/-!
# A path patch inside a trimmed vertex ball

The outer PlaneDrawing.half of each radial segment attaches its port to the
inward copy. The inward copies lie on one smaller sphere. They
are joined in their increasing projection order.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open scoped Convex

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher

/-- Radial spokes and one path through the inward copies. -/
def inwardPathPatch (n : ℕ) : MultiGraph (Fin n ⊕ Fin n) (Fin n ⊕ Fin (n-1)) where
  src := Sum.elim Sum.inr (fun i => .inr (pathSource i))
  dst := Sum.elim Sum.inl (fun i => .inr (pathTarget i))

namespace InwardPathPatch

variable {n : ℕ} (centre : Plane) (ports : Fin n → Plane) {r : ℝ}
  (positive : 0 < r) (sphere : ∀ i, dist (ports i) centre = r)
  (axis : ℝ) (order : StrictMono (fun i => linearProjection axis (ports i)))

/-- The inner point on the spoke to port `i`. -/
def inner (i : Fin n) : Plane := straightCurve centre (ports i) PlaneDrawing.half

/-- The spoke to port `i`. -/
def spoke (i : Fin n) : C(I, Plane) :=
  (straightCurve centre (ports i)).comp (halfParameter true)

include sphere in
/-- Inner points lie at half the radius. -/
theorem inner_dist (i : Fin n) : dist (inner centre ports i) centre = r/2 := by
  rw [inner,PlaneDrawing.Trimming.straightCurve_distance_center,sphere]
  change (1/2 : ℝ) * r = r/2
  ring

include sphere in
/-- A spoke point at time `t` lies at distance `(1 + t) / 2` times the radius. -/
theorem spoke_dist (i : Fin n) (t : I) :
    dist (spoke centre ports i t) centre = (1+(t:ℝ))/2 * r := by
  change dist (straightCurve centre (ports i) (halfParameter true t)) centre = _
  rw [PlaneDrawing.Trimming.straightCurve_distance_center,sphere]
  rfl

include positive sphere in
/-- Spoke points lie strictly between half the radius and the radius. -/
theorem spoke_between (i : Fin n) (t : I) (inside : Inside t) :
    r/2 < dist (spoke centre ports i t) centre ∧ dist (spoke centre ports i t) centre < r := by
  rw [spoke_dist centre ports sphere]
  constructor <;> nlinarith [inside.1,inside.2,
    mul_pos positive inside.1,mul_pos positive (sub_pos.mpr inside.2)]

include order in
/-- Inner points are ordered along the axis. -/
theorem inner_order : StrictMono (fun i => linearProjection axis (inner centre ports i)) := by
  intro i j ij
  simp only [inner,projection_straightCurve]
  have before := order ij
  change _ + (1/2 : ℝ) * linearProjection axis (ports i) <
    _ + (1/2 : ℝ) * linearProjection axis (ports j)
  linarith

/-- The drawing of the path through the inner points. -/
def core : PlaneDrawing (pointPath n) :=
  monotonePathDrawing (inner centre ports) axis (inner_order centre ports axis order)

include sphere in
/-- The core path stays within half the radius. -/
theorem core_inside (i : Fin (n-1)) (t : I) :
    dist ((core centre ports axis order).curve i t) centre ≤ r/2 :=
  (convex_closedBall centre (r/2)).segment_subset
    (Metric.mem_closedBall.mpr (inner_dist centre ports sphere (pathSource i)).le)
    (Metric.mem_closedBall.mpr (inner_dist centre ports sphere (pathTarget i)).le)
    (straightCurve_mem_segment _ _ t)

include positive sphere order in
theorem spokes_interior_injective (i j : Fin n) (s t : I) (inside : Inside s)
    (same : spoke centre ports i s = spoke centre ports j t) : i = j ∧ s = t := by
  by_cases equal : i = j
  · subst j
    have distance := congrArg (fun x => dist x centre) same
    rw [spoke_dist centre ports sphere,spoke_dist centre ports sphere] at distance
    refine ⟨rfl,Subtype.ext ?_⟩
    have h := mul_right_cancel₀ positive.ne' distance
    linarith
  · have shares : spoke centre ports i s = centre :=
      radial_intersection positive (sphere i) (sphere j)
        (fun h => equal (order.injective (congrArg (linearProjection axis) h)))
        (straightCurve_mem_segment _ _ _) (same ▸ straightCurve_mem_segment _ _ _)
    have distant := (spoke_between centre ports positive sphere i s inside).1
    rw [shares,dist_self] at distant
    linarith

/-- A local path patch with the prescribed ports on the large sphere. -/
def drawing : PlaneDrawing (inwardPathPatch n) where
  point := Sum.elim ports (inner centre ports)
  point_injective := by
    rintro (i | i) (j | j) same
    · exact congrArg Sum.inl (order.injective (congrArg (linearProjection axis) same))
    · have distance := congrArg (fun x => dist x centre) same
      change dist (ports i) centre = dist (inner centre ports j) centre at distance
      rw [sphere,inner_dist centre ports sphere] at distance
      linarith
    · have distance := congrArg (fun x => dist x centre) same
      change dist (inner centre ports i) centre = dist (ports j) centre at distance
      rw [sphere,inner_dist centre ports sphere] at distance
      linarith
    · exact congrArg Sum.inr ((core centre ports axis order).point_injective same)
  curve := Sum.elim (spoke centre ports) (core centre ports axis order).curve
  curve_zero := by
    rintro (i | i)
    · exact congrArg (straightCurve centre (ports i)) halfParameter_true_zero
    · exact (core centre ports axis order).curve_zero i
  curve_one := by
    rintro (i | i)
    · change straightCurve centre (ports i) (halfParameter true 1) = ports i
      rw [halfParameter_true_one,straightCurve_one]
    · exact (core centre ports axis order).curve_one i
  interior_injective := by
    rintro (i | i) (j | j) s t hs ht same
    · obtain ⟨equality,parameters⟩ := spokes_interior_injective centre ports positive sphere axis order
        i j s t hs same
      exact ⟨congrArg Sum.inl equality,parameters⟩
    · have outer := (spoke_between centre ports positive sphere i s hs).1
      have inner := core_inside centre ports sphere axis order j t
      change spoke centre ports i s = (core centre ports axis order).curve j t at same
      rw [same] at outer
      exact (not_lt_of_ge inner outer).elim
    · have outer := (spoke_between centre ports positive sphere j t ht).1
      have inner := core_inside centre ports sphere axis order i s
      change (core centre ports axis order).curve i s = spoke centre ports j t at same
      rw [← same] at outer
      exact (not_lt_of_ge inner outer).elim
    · obtain ⟨equality,parameters⟩ := (core centre ports axis order).interior_injective i j s t hs ht same
      exact ⟨congrArg Sum.inr equality,parameters⟩
  interior_avoids := by
    rintro (i | i) t ht (j | j) same
    · have upper := (spoke_between centre ports positive sphere i t ht).2
      change spoke centre ports i t = ports j at same
      rw [same,sphere] at upper
      exact (lt_irrefl _ upper)
    · have lower := (spoke_between centre ports positive sphere i t ht).1
      change spoke centre ports i t = inner centre ports j at same
      rw [same,inner_dist centre ports sphere] at lower
      exact (lt_irrefl _ lower)
    · have bound := core_inside centre ports sphere axis order i t
      change (core centre ports axis order).curve i t = ports j at same
      rw [same,sphere] at bound
      linarith
    · exact (core centre ports axis order).interior_avoids i t ht j same

/-- The private points of the drawing lie inside. -/
theorem drawing_private_inside (i : Fin n) :
    dist ((drawing centre ports positive sphere axis order).point (.inr i)) centre < r := by
  change dist (inner centre ports i) centre < r
  rw [inner_dist centre ports sphere]
  linarith

/-- The curves of the drawing lie inside. -/
theorem drawing_curve_inside (e : Fin n ⊕ Fin (n-1)) (t : I) (ht : Inside t) :
    dist ((drawing centre ports positive sphere axis order).curve e t) centre < r := by
  rcases e with i | i
  · exact (spoke_between centre ports positive sphere i t ht).2
  · exact (core_inside centre ports sphere axis order i t).trans_lt (by linarith)

end InwardPathPatch
end SymPlGH
