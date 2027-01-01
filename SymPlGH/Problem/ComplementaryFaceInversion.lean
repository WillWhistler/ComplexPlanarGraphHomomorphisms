module

public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Card
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.CountableCover
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Metrizable.Real

/-!
# Invert the plane drawing about a point of a complementary face

All named vertices and occurrences are retained. The radial inverse
sends points sufficiently close to the chosen pole to one unbounded
complementary component of the transported drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Function Set unitInterval

/-- Radial inversion in the product norm on the plane. -/
def radialInversion (centre p : Plane) : Plane :=
  centre + (‖p-centre‖⁻¹ ^ 2) • (p-centre)

private theorem radialInversion_sub (c p : Plane) :
    radialInversion c p-c = (‖p-c‖⁻¹ ^ 2) • (p-c) := by
  rw [radialInversion,add_sub_cancel_left]

/-- Radial inversion about `c` fixes `c`. -/
@[simp] theorem radialInversion_self (c : Plane) : radialInversion c c = c := by
  simp [radialInversion]

/-- Radial inversion about `c` inverts the distance to `c`. -/
theorem dist_radialInversion (c p : Plane) : dist (radialInversion c p) c = (dist p c)⁻¹ := by
  rcases eq_or_ne p c with rfl | away
  · simp
  · rw [dist_eq_norm,radialInversion_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),pow_two,mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr away)),mul_one]
    rw [dist_eq_norm]

/-- Two applications of the same radial inversion restore every point. -/
theorem radialInversion_involutive (c : Plane) : Involutive (radialInversion c) := by
  intro p
  rcases eq_or_ne p c with rfl | away
  · simp
  · have inverseNorm := dist_radialInversion c p
    simp only [dist_eq_norm] at inverseNorm
    have nonzero : ‖p-c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr away)
    change c + (‖radialInversion c p-c‖⁻¹ ^ 2) • (radialInversion c p-c) = p
    rw [inverseNorm,inv_inv,radialInversion_sub,smul_smul,← mul_pow,mul_inv_cancel₀ nonzero,one_pow,one_smul]
    abel

/-- Radial inversion about `c` is continuous away from `c`. -/
theorem radialInversion_continuousOff (c : Plane) : ContinuousOn (radialInversion c) {c}ᶜ := by
  intro p hp
  have nonzero : ‖p-c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  have subContinuous : ContinuousAt (fun q : Plane => q-c) p := continuousAt_id.sub continuousAt_const
  exact (continuousAt_const.add (((subContinuous.norm.inv₀ nonzero).pow 2).smul subContinuous)).continuousWithinAt

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (centre : Plane)
  (outside : centre ∉ D.support)

include outside in
theorem curve_ne_inversionCentre (e : E) (t : I) : D.curve e t ≠ centre :=
  fun hit => outside (Or.inr (Set.mem_iUnion.mpr ⟨e,t,hit⟩))

/-- Transport every edge and point through the same inversion about
an original point in the complement. -/
def invertAbout : PlaneDrawing G where
  point := radialInversion centre ∘ D.point
  point_injective := (radialInversion_involutive centre).injective.comp D.point_injective
  curve e := ⟨fun t => radialInversion centre (D.curve e t),
    (radialInversion_continuousOff centre).comp_continuous (D.curve e).continuous
      (D.curve_ne_inversionCentre centre outside e)⟩
  curve_zero e := congrArg (radialInversion centre) (D.curve_zero e)
  curve_one e := congrArg (radialInversion centre) (D.curve_one e)
  interior_injective e f s t hs ht hit := D.interior_injective e f s t hs ht
    ((radialInversion_involutive centre).injective hit)
  interior_avoids e t inside v hit := D.interior_avoids e t inside v
    ((radialInversion_involutive centre).injective hit)

/-- The image is taken on the actual support, including isolated vertices. -/
theorem invertAbout_support : (D.invertAbout centre outside).support = radialInversion centre '' D.support := by
  ext p
  constructor
  · rintro (⟨v,rfl⟩ | along)
    · exact ⟨D.point v,Or.inl ⟨v,rfl⟩,rfl⟩
    · simp only [Set.mem_iUnion,Set.mem_range] at along
      obtain ⟨edge,t,rfl⟩ := along
      exact ⟨D.curve edge t,Or.inr (Set.mem_iUnion.mpr ⟨edge,t,rfl⟩),rfl⟩
  · rintro ⟨p,(⟨v,rfl⟩ | along),rfl⟩
    · exact Or.inl ⟨v,rfl⟩
    · simp only [Set.mem_iUnion,Set.mem_range] at along
      obtain ⟨edge,t,rfl⟩ := along
      exact Or.inr (Set.mem_iUnion.mpr ⟨edge,t,rfl⟩)

/-- Off-support points are transported to off-support points. -/
theorem invertAbout_not_mem_iff (p : Plane) :
    radialInversion centre p ∉ (D.invertAbout centre outside).support ↔ p ∉ D.support := by
  rw [invertAbout_support]
  constructor
  · intro off hit
    exact off ⟨p,hit,rfl⟩
  · rintro off ⟨q,hit,same⟩
    exact off ((radialInversion_involutive centre).injective same ▸ hit)

private def horizontalRay (c : Plane) (t : ℝ) : Plane := (c.1+t,c.2)

private theorem dist_horizontalRay (c : Plane) (t : ℝ) : dist (horizontalRay c t) c = |t| := by
  simp [horizontalRay,Prod.dist_eq]

/-- A neighborhood of the chosen complementary point is transported
into a single unbounded face. The stated ray lies in that face, and
its points are the images of points in the original chosen face. -/
theorem invertAbout_unboundedRay [Finite V] [Finite E] :
    ∃ R > (0 : ℝ), ∃ seed ∈ (D.invertAbout centre outside).supportᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn (D.invertAbout centre outside).supportᶜ seed) ∧
      ∀ t > R, (centre.1+t,centre.2) ∈ connectedComponentIn (D.invertAbout centre outside).supportᶜ seed ∧
        radialInversion centre (centre.1+t,centre.2) ∈ connectedComponentIn D.supportᶜ centre := by
  obtain ⟨ε,positive,ball⟩ := Metric.isOpen_iff.mp D.isCompact_support.isClosed.isOpen_compl centre outside
  let R := ε⁻¹
  have Rpos : 0 < R := inv_pos.mpr positive
  let far := horizontalRay centre '' Set.Ioi R
  have nearby {t : ℝ} (beyond : R < t) : radialInversion centre (horizontalRay centre t) ∈ Metric.ball centre ε := by
    have pos := Rpos.trans beyond
    rw [Metric.mem_ball,dist_radialInversion,dist_horizontalRay,abs_of_pos pos]
    exact (inv_lt_comm₀ positive pos).mp beyond
  let fresh := D.invertAbout centre outside
  have off : far ⊆ fresh.supportᶜ := by
    rintro p ⟨t,beyond,rfl⟩
    have safe := ball (nearby beyond)
    have same := (D.invertAbout_not_mem_iff centre outside (radialInversion centre (horizontalRay centre t))).mpr safe
    rwa [radialInversion_involutive] at same
  have connected : IsPreconnected far := (convex_Ioi R).isPreconnected.image (horizontalRay centre)
    (by unfold horizontalRay; fun_prop)
  let seed := horizontalRay centre (R+1)
  have inFar : seed ∈ far := ⟨R+1,by simp, rfl⟩
  have inFace := connected.subset_connectedComponentIn inFar off
  have unbounded : ¬ Bornology.IsBounded far := by
    intro bounded
    obtain ⟨limit,cover⟩ := (Metric.isBounded_iff_subset_closedBall centre).mp bounded
    let t := max limit R + 1
    have large : R < t := by dsimp [t]; linarith [le_max_right limit R]
    have measured := Metric.mem_closedBall.mp (cover (show horizontalRay centre t ∈ far from ⟨t,large,rfl⟩))
    rw [dist_horizontalRay,abs_of_pos (Rpos.trans large)] at measured
    dsimp [t] at measured
    linarith [le_max_left limit R]
  refine ⟨R,Rpos,seed,off inFar,fun bounded => unbounded (bounded.subset inFace),fun t ht => ?_⟩
  refine ⟨inFace ⟨t,ht,rfl⟩,?_⟩
  exact (Metric.isPreconnected_ball.subset_connectedComponentIn (Metric.mem_ball_self positive) ball) (nearby ht)

end PlanarHom.MultiGraph.PlaneDrawing
