module

public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.OccurrenceKasteleynCircleFans

/-!
# Common angular brackets at the original measured ports

Narrow both sides of the original ribbons at once. Their ends bracket
each original ray, while every old strict rank comparison survives.
The fixed Cayley poles still cut the same original circular rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityCircleCrossing PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open Set Filter Topology unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}
variable (M : MeasuredPlaneDrawing R)
variable {d : PolygonalDrawing G} {strips : d.TwoSidedStripData}

/-- The actual fixed chart height of an endpoint of a displaced ribbon. -/
def signedEndpointHeight
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) (b : Bool) (a : Dart E) (s : ℝ) : ℝ :=
  height (M.pole (G.dartPair a).1) (normalizedFan (fan b) a s)

private theorem signedDirection_zero
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) (b : Bool) (a : Dart E) :
    normalizedFan (fan b) a 0 = M.ray a := by
  change circleRay ((fan b a).direction 0) = _
  rw [PolygonalDrawing.TwoSidedStripData.EndpointFan.direction,zero_smul,add_zero]
  exact circleRay_smul_of_unit _ (fan b a).scale_pos (M.unit a)

private theorem signedEndpointHeight_zero
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) (b : Bool) (a : Dart E) :
    M.signedEndpointHeight fan b a 0 = M.dartHeight a := by
  unfold signedEndpointHeight
  rw [M.signedDirection_zero]

private theorem continuousAt_signedEndpointHeight
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) (b : Bool) (a : Dart E) :
    ContinuousAt (M.signedEndpointHeight fan b a) 0 := by
  let v := (G.dartPair a).1
  let f := fun s : ℝ => rotate (M.pole v) (normalizedFan (fan b) a s)
  have continuousFan : Continuous (fun s : ℝ => normalizedFan (fan b) a s) :=
    (normalizedFan (fan b) a).continuous
  have continuousF : Continuous f :=
    ((continuous_const.mul continuousFan.fst).sub (continuous_const.mul continuousFan.snd)).prodMk
      ((continuous_const.mul continuousFan.fst).add (continuous_const.mul continuousFan.snd))
  have continuousDen : Continuous (fun s => inverseDen (f s)) := by unfold inverseDen; fun_prop
  have offPole : f 0 ≠ (0,1) := by
    dsimp only [f]
    rw [M.signedDirection_zero]
    exact rotate_ne_pole (M.poleCircle v) (M.away a)
  change ContinuousAt (fun s => (2 * (f s).1) / inverseDen (f s)) 0
  exact (continuous_const.mul continuousF.fst).continuousAt.div continuousDen.continuousAt
    (inverseDen_pos offPole).ne'

private theorem signedEndpointHeight_side
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) (b : Bool) (a : Dart E)
    {s : ℝ} (live : 0 < s)
    (offPole : normalizedFan (fan b) a s ≠ M.pole (G.dartPair a).1)
    (small : 0 < M.dartHeight a * M.signedEndpointHeight fan b a s + 1) :
    if b = a.2 then M.dartHeight a < M.signedEndpointHeight fan b a s
    else M.signedEndpointHeight fan b a s < M.dartHeight a := by
  let v := (G.dartPair a).1
  let x := M.dartHeight a
  let y := M.signedEndpointHeight fan b a s
  have xRead : diskMap (0,x) = rotate (M.pole v) (M.ray a) :=
    height_realizes (M.poleCircle v) (M.unit a) (M.away a)
  have yRead : diskMap (0,y) = rotate (M.pole v) (normalizedFan (fan b) a s) :=
    height_realizes (M.poleCircle v) (normalizedFan_circle (fan b) a s) offPole
  have crossRead : Polygonal.cross (diskMap (0,x)) (diskMap (0,y)) =
      Polygonal.cross ((fan b a).direction 0) ((fan b a).direction s) /
        (rayLength ((fan b a).direction 0)*rayLength ((fan b a).direction s)) := by
    rw [xRead,yRead,rotate_cross (M.poleCircle v)]
    exact (congrArg (fun q => Polygonal.cross q (normalizedFan (fan b) a s))
      (M.signedDirection_zero fan b a).symm).trans (circleRay_cross _ _)
  have fanDen : 0 < rayLength ((fan b a).direction 0)*rayLength ((fan b a).direction s) :=
    mul_pos (rayLength_pos_of_ne_zero ((fan b a).direction_ne_zero 0))
      (rayLength_pos_of_ne_zero ((fan b a).direction_ne_zero s))
  have chartDen : 0 < (x^2+1)*(y^2+1) := by positivity
  have raw := (fan b a).direction_order live
  change if b = a.2 then x < y else y < x
  have product : 0 < x*y+1 := small
  split_ifs with side
  · have forward : 0 < Polygonal.cross (diskMap (0,x)) (diskMap (0,y)) := by
      rw [crossRead]
      exact div_pos (by simpa only [side,ite_true] using raw) fanDen
    rw [diskMap_boundary_cross] at forward
    have numerator := (lt_div_iff₀ chartDen).mp forward
    have shifted : 0 < 2*(y-x) := (mul_lt_mul_iff_left₀ product).mp
      (by simpa only [zero_mul] using numerator)
    linarith
  · have backward : Polygonal.cross (diskMap (0,x)) (diskMap (0,y)) < 0 := by
      rw [crossRead]
      exact div_neg_of_neg_of_pos (by simpa only [side,ite_false] using raw) fanDen
    rw [diskMap_boundary_cross] at backward
    have numerator := (div_lt_iff₀ chartDen).mp backward
    have shifted : 2*(y-x) < 0 := (mul_lt_mul_iff_left₀ product).mp
      (by simpa only [zero_mul] using numerator)
    linarith

/-- The two ends at each old port have the angular order lower, old,
upper, uniformly on the same original chart. Every pair of different
old ranks keeps its order even with both sides displaced. -/
theorem exists_signedEndpoints_atSmallWidths
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : I, 0 < (s : ℝ) → (s : ℝ) < ε →
      (∀ b a, normalizedFan (fan b) a s ≠ M.pole (G.dartPair a).1) ∧
      (∀ a, M.signedEndpointHeight fan (!a.2) a s < M.dartHeight a ∧
        M.dartHeight a < M.signedEndpointHeight fan a.2 a s) ∧
      ∀ a b, M.dartHeight a < M.dartHeight b →
        M.signedEndpointHeight fan a.2 a s < M.signedEndpointHeight fan (!b.2) b s := by
  have good : ∀ᶠ s : ℝ in 𝓝 0, ∀ (b : Bool) (a : Dart E),
      normalizedFan (fan b) a s ≠ M.pole (G.dartPair a).1 ∧
      0 < M.dartHeight a * M.signedEndpointHeight fan b a s + 1 := by
    refine Filter.eventually_all.mpr fun b => Filter.eventually_all.mpr fun a => ?_
    have avoid := (normalizedFan (fan b) a).continuous.continuousAt.eventually_ne
      ((M.signedDirection_zero fan b a).trans_ne (M.away a))
    have continuousProduct : ContinuousAt
        (fun s : ℝ => M.dartHeight a * M.signedEndpointHeight fan b a s + 1) 0 :=
      (continuousAt_const.mul (M.continuousAt_signedEndpointHeight fan b a)).add continuousAt_const
    have read : 0 < M.dartHeight a * M.signedEndpointHeight fan b a 0 + 1 := by
      rw [M.signedEndpointHeight_zero]
      nlinarith [sq_nonneg (M.dartHeight a)]
    exact avoid.and (continuousAt_const.eventually_lt continuousProduct read)
  have order : ∀ᶠ s : ℝ in 𝓝 0, ∀ (a b : Dart E), M.dartHeight a < M.dartHeight b →
      M.signedEndpointHeight fan a.2 a s < M.signedEndpointHeight fan (!b.2) b s := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_
    by_cases ab : M.dartHeight a < M.dartHeight b
    · exact ((M.continuousAt_signedEndpointHeight fan a.2 a).eventually_lt
        (M.continuousAt_signedEndpointHeight fan (!b.2) b)
        (by simpa only [M.signedEndpointHeight_zero] using ab)).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ h => (ab h).elim
  obtain ⟨ε,εPos,close⟩ := Metric.eventually_nhds_iff_ball.mp (good.and order)
  refine ⟨ε,εPos,fun s live small => ?_⟩
  have ball : (s : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos live]
  obtain ⟨atPoint,inOrder⟩ := close s ball
  refine ⟨fun b a => (atPoint b a).1,?_,inOrder⟩
  intro a
  have lower := M.signedEndpointHeight_side fan (!a.2) a live (atPoint (!a.2) a).1 (atPoint (!a.2) a).2
  have upper := M.signedEndpointHeight_side fan a.2 a live (atPoint a.2 a).1 (atPoint a.2 a).2
  cases h : a.2 <;> simp only [h,Bool.not_false,Bool.not_true,Bool.true_eq_false,
    Bool.false_eq_true,ite_false,ite_true] at lower upper ⊢ <;> exact ⟨lower,upper⟩

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
