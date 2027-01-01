module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.Problem.Ordered.OrderedBoundaryAlignment
public import PlanarHom.PlaneDrawingPolePlacement

/-!
# Match the ordered ports of a gadget to a circle

An ordered half-plane drawing can be placed in a host disk.
The chosen circle cut orders its actual terminal directions.
The entire original drawing is transported through the same map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {n : ℕ} {ports : Fin n ↪ V}
    (D : OrderedPortDrawing G ports)

private theorem curve_nonnegative (e : E) (t : unitInterval) : 0 ≤ (D.drawing.curve e t).2 := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [D.drawing.curve_zero]
    exact D.nonnegative _
  rcases eq_or_ne t 1 with rfl | h1
  · rw [D.drawing.curve_one]
    exact D.nonnegative _
  exact (D.curves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le

private def rightHalfPlane (f : C(ℝ,ℝ)) (p : Plane) : Plane := (p.2,f p.1)

private theorem rightHalfPlane_continuous (f : C(ℝ,ℝ)) : Continuous (rightHalfPlane f) :=
  continuous_snd.prodMk (f.continuous.comp continuous_fst)

private theorem rightHalfPlane_injective {f : C(ℝ,ℝ)} (order : StrictMono f) :
    Function.Injective (rightHalfPlane f) :=
  fun _ _ h => Prod.ext (order.injective (congrArg Prod.snd h)) (congrArg Prod.fst h)

private theorem diskMap_continuousOn_right :
    ContinuousOn diskMap {p : Plane | 0 ≤ p.1} := by
  have denom : Continuous cayleyDen := by
    unfold cayleyDen
    fun_prop
  unfold diskMap
  have hne : ∀ p ∈ {p : Plane | 0 ≤ p.1}, cayleyDen p ≠ 0 := fun p hp => (cayleyDen_pos p hp).ne'
  have h1 : Continuous fun p : Plane => 2 * p.2 := by fun_prop
  have h2 : Continuous fun p : Plane => p.1 ^ 2 + p.2 ^ 2 - 1 := by fun_prop
  exact ContinuousOn.prodMk
    (ContinuousOn.div (f := fun p : Plane => 2 * p.2) (g := cayleyDen) h1.continuousOn
      denom.continuousOn hne)
    (ContinuousOn.div (f := fun p : Plane => p.1 ^ 2 + p.2 ^ 2 - 1) (g := cayleyDen) h2.continuousOn
      denom.continuousOn hne)

private def compression (f : C(ℝ,ℝ)) (p : Plane) : Plane := diskMap (rightHalfPlane f p)

private theorem compression_continuousOn (f : C(ℝ,ℝ)) :
    ContinuousOn (compression f) {p : Plane | 0 ≤ p.2} :=
  diskMap_continuousOn_right.comp (rightHalfPlane_continuous f).continuousOn (fun _ h => h)

private theorem compression_injective {f : C(ℝ,ℝ)} (order : StrictMono f) :
    Set.InjOn (compression f) {p : Plane | 0 ≤ p.2} :=
  fun _ hp _ hq h => rightHalfPlane_injective order (diskMap_injOn hp hq h)

private def compressed (f : C(ℝ,ℝ)) (order : StrictMono f) : PlaneDrawing G where
  point v := compression f (D.drawing.point v)
  point_injective := fun _ _ h => D.drawing.point_injective
    (compression_injective order (D.nonnegative _) (D.nonnegative _) h)
  curve e := ⟨fun t => compression f (D.drawing.curve e t),
    (compression_continuousOn f).comp_continuous (D.drawing.curve e).continuous (D.curve_nonnegative e)⟩
  curve_zero e := congrArg (compression f) (D.drawing.curve_zero e)
  curve_one e := congrArg (compression f) (D.drawing.curve_one e)
  interior_injective e g s t hs ht h := D.drawing.interior_injective e g s t hs ht
    (compression_injective order (D.curve_nonnegative _ _) (D.curve_nonnegative _ _) h)
  interior_avoids e t ht v h := D.drawing.interior_avoids e t ht v
    (compression_injective order (D.curve_nonnegative _ _) (D.nonnegative _) h)

private theorem compression_norm_sq_le (f : C(ℝ,ℝ)) (p : Plane) (nonnegative : 0 ≤ p.2) :
    (compression f p).1^2 + (compression f p).2^2 ≤ 1 := by
  unfold compression
  rw [diskMap_norm_sq _ (cayleyDen_pos (rightHalfPlane f p) nonnegative).ne']
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) nonnegative) (cayleyDen_pos _ nonnegative).le)

/-- The closed Euclidean disk of the circle chart. -/
def radialDisc (center : Plane) (radius : ℝ) : Set Plane :=
  {x | rayLength (x-center) ≤ radius}

private theorem placed_rayLength (center pole q : Plane) {radius : ℝ}
    (positive : 0 < radius) (unit : rayLength pole = 1) :
    rayLength (MultiGraph.placeInBall center radius (unrotate pole q)-center) = radius * rayLength q := by
  have fromCenter : MultiGraph.placeInBall center radius (unrotate pole q) - center =
      radius • unrotate pole q := by
    apply Prod.ext <;> simp [MultiGraph.placeInBall,smul_eq_mul]
  rw [fromCenter,rayLength_smul,abs_of_nonneg positive.le,unrotate_rayLength unit]

include D in
/-- Prescribe all port positions, and place each originally
positive-height vertex strictly inside the resulting disc. -/
theorem exists_placed_on_circle_preserving_height (center pole : Plane) {radius : ℝ}
    (positive : 0 < radius) (unit : rayLength pole = 1) (direction : Fin n → Plane)
    (unitPort : ∀ i, rayLength (direction i) = 1) (avoidsCut : ∀ i, direction i ≠ pole)
    (order : StrictMono (fun i => height pole (direction i))) :
    ∃ H : PlaneDrawing G,
      (∀ v, H.point v ∈ radialDisc center radius) ∧
      (∀ e t, Inside t → rayLength (H.curve e t - center) < radius) ∧
      (∀ i, H.point (ports i) = MultiGraph.placeInBall center radius (direction i)) ∧
      (∀ v, 0 < (D.drawing.point v).2 → rayLength (H.point v - center) < radius) := by
  obtain ⟨f,mono,aligned⟩ := exists_orderedBoundaryAlignment
    (fun i => (D.drawing.point (ports i)).1) (fun i => height pole (direction i)) D.order order
  let H := (D.compressed f mono).placePoleDisk pole unit center positive
  have inside (p : Plane) (positiveHeight : 0 < p.2) : rayLength (compression f p) < 1 := by
    have bound := diskMap_interior (rightHalfPlane f p) positiveHeight
    change rayLength (diskMap (rightHalfPlane f p)) < 1
    nlinarith [rayLength_sq (diskMap (rightHalfPlane f p))]
  refine ⟨H,?_,?_,?_,?_⟩
  · intro v
    change rayLength (MultiGraph.placeInBall center radius
      (unrotate pole (compression f (D.drawing.point v))) - center) ≤ radius
    rw [placed_rayLength center pole _ positive unit]
    have bound := compression_norm_sq_le f _ (D.nonnegative v)
    have len : rayLength (compression f (D.drawing.point v)) ≤ 1 := by
      nlinarith [rayLength_sq (compression f (D.drawing.point v))]
    exact mul_le_of_le_one_right positive.le len
  · intro e t ht
    change rayLength (MultiGraph.placeInBall center radius
      (unrotate pole (compression f (D.drawing.curve e t))) - center) < radius
    rw [placed_rayLength center pole _ positive unit]
    exact mul_lt_of_lt_one_right positive (inside _ (D.curves e t ht))
  · intro i
    change MultiGraph.placeInBall center radius (unrotate pole (compression f (D.drawing.point (ports i)))) = _
    unfold compression rightHalfPlane
    rw [D.axis,aligned,unrotate_height_realizes unit (unitPort i) (avoidsCut i)]
  · intro v privateHeight
    change rayLength (MultiGraph.placeInBall center radius
      (unrotate pole (compression f (D.drawing.point v))) - center) < radius
    rw [placed_rayLength center pole _ positive unit]
    exact mul_lt_of_lt_one_right positive (inside _ privateHeight)

include D in
/-- Prescribe the actual port positions in a disk. The chart of
outer directions is strictly ordered at its chosen cut. -/
theorem exists_placed_on_circle (center pole : Plane) {radius : ℝ}
    (positive : 0 < radius) (unit : rayLength pole = 1) (direction : Fin n → Plane)
    (unitPort : ∀ i, rayLength (direction i) = 1) (avoidsCut : ∀ i, direction i ≠ pole)
    (order : StrictMono (fun i => height pole (direction i))) :
    ∃ H : PlaneDrawing G,
      (∀ v, H.point v ∈ radialDisc center radius) ∧
      (∀ e t, Inside t → rayLength (H.curve e t - center) < radius) ∧
      (∀ i, H.point (ports i) = MultiGraph.placeInBall center radius (direction i)) := by
  obtain ⟨drawing,vertices,curves,ports,_⟩ :=
    D.exists_placed_on_circle_preserving_height center pole positive unit direction unitPort avoidsCut order
  exact ⟨drawing,vertices,curves,ports⟩

end SymPlGH.OrderedPortDrawing
