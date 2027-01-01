module

public import PlanarHom.FiniteCirclePointGap
public import PlanarHom.CircleBoundaryArcRanges
public import PlanarHom.OccurrenceKasteleynCircleCorners
public import Mathlib.Tactic

/-!
# Move the pole of a measured circle

Moving the pole to a finite height puts the old heights above
that cut first, then those below it. The order within each group
is unchanged. All coordinates are on the original circle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry

/-- The point at a finite height is another pole on the same unit circle. -/
def poleAtHeight (pole : Plane) (atHeight : ℝ) : Plane :=
  unrotate pole (diskMap (0,atHeight))

/-- The moved pole lies on the unit circle. -/
theorem poleAtHeight_rayLength {pole : Plane} (unit : rayLength pole = 1) (h : ℝ) :
    rayLength (poleAtHeight pole h) = 1 := by
  rw [poleAtHeight,unrotate_rayLength unit,diskMap_boundary_rayLength]

/-- The pole at height is injective. -/
theorem poleAtHeight_injective {pole : Plane} (unit : rayLength pole = 1) :
    Function.Injective (poleAtHeight pole) := by
  intro a b same
  exact congrArg Prod.snd (diskMap_injOn (show (0 : ℝ) ≤ 0 from le_rfl)
    (show (0 : ℝ) ≤ 0 from le_rfl) (unrotate_injective unit same))

/-- For a point `p` of the unit circle other than the pole, the point at height `height pole p`
    relative to the pole is `p`. -/
theorem poleAtHeight_height {pole p : Plane} (unit : rayLength pole = 1)
    (circle : rayLength p = 1) (away : p ≠ pole) :
    poleAtHeight pole (height pole p) = p := by
  rw [poleAtHeight,height_realizes unit circle away,unrotate_rotate unit]

private theorem rotate_both_unrotate {pole : Plane} (unit : rayLength pole = 1) (p q : Plane) :
    rotate (unrotate pole p) (unrotate pole q) = rotate p q := by
  apply Prod.ext
  · calc
      _ = (pole.1^2+pole.2^2)*(rotate p q).1 := by simp only [rotate,unrotate]; ring
      _ = _ := by rw [unit_sq unit,one_mul]
  · calc
      _ = (pole.1^2+pole.2^2)*(rotate p q).2 := by simp only [rotate,unrotate]; ring
      _ = _ := by rw [unit_sq unit,one_mul]

/-- Exact change of Cayley coordinates when the new pole is a finite old height. -/
theorem height_recut {pole : Plane} (unit : rayLength pole = 1) {cut t : ℝ} (away : t ≠ cut) :
    height (poleAtHeight pole cut) (poleAtHeight pole t) = (1+cut*t)/(cut-t) := by
  let q := rotate (diskMap (0,cut)) (diskMap (0,t))
  let den := (1+cut^2)*(1+t^2)
  have denPos : 0 < den := by dsimp [den]; positivity
  have x : q.1 = 2*(cut-t)*(1+cut*t)/den := by
    simp only [q,den,rotate,diskMap,cayleyDen,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    field_simp [show 0 < 1+cut^2 by positivity,show 0 < 1+t^2 by positivity]
    ring
  have y : 1-q.2 = 2*(cut-t)^2/den := by
    simp only [q,den,rotate,diskMap,cayleyDen,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    field_simp [show 0 < 1+cut^2 by positivity,show 0 < 1+t^2 by positivity]
    ring
  have qUnit : q.1^2+q.2^2 = 1 := by
    rw [show q = _ from rfl,rotate_norm_sq,
      unit_sq (diskMap_boundary_rayLength cut),unit_sq (diskMap_boundary_rayLength t),mul_one]
  have inverse : inverseDen q = 2*(1-q.2) := by
    unfold inverseDen
    nlinarith
  have diff : cut-t ≠ 0 := sub_ne_zero.mpr away.symm
  unfold height poleAtHeight
  rw [rotate_both_unrotate unit]
  change 2*q.1/inverseDen q = _
  rw [inverse,x,y]
  field_simp [denPos.ne',diff]

private theorem recutHeight_sub {cut a b : ℝ} (ha : a ≠ cut) (hb : b ≠ cut) :
    (1+cut*b)/(cut-b) - (1+cut*a)/(cut-a) =
      (b-a)*(1+cut^2)/((cut-b)*(cut-a)) := by
  field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hb.symm]
  ring

/-- Recutting preserves the order of heights on the same side of the cut. -/
theorem recutHeight_lt_on_side {cut a b : ℝ} (increasing : a < b)
    (sameSide : (a < cut ∧ b < cut) ∨ (cut < a ∧ cut < b)) :
    (1+cut*a)/(cut-a) < (1+cut*b)/(cut-b) := by
  have denom : 0 < (cut-b)*(cut-a) := by
    rcases sameSide with ⟨aSide,bSide⟩ | ⟨aSide,bSide⟩
    · exact mul_pos (sub_pos.mpr bSide) (sub_pos.mpr aSide)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr bSide) (sub_neg.mpr aSide)
  have ha : a ≠ cut := fun h => (mul_ne_zero_iff.mp denom.ne').2 (sub_eq_zero.mpr h.symm)
  have hb : b ≠ cut := fun h => (mul_ne_zero_iff.mp denom.ne').1 (sub_eq_zero.mpr h.symm)
  apply sub_pos.mp
  rw [recutHeight_sub ha hb]
  exact div_pos (mul_pos (sub_pos.mpr increasing) (by positivity)) denom

/-- Recutting reverses the side of heights across the cut. -/
theorem recutHeight_lt_across {cut a b : ℝ} (aSide : cut < a) (bSide : b < cut) :
    (1+cut*a)/(cut-a) < (1+cut*b)/(cut-b) := by
  apply sub_pos.mp
  rw [recutHeight_sub aSide.ne.symm bSide.ne]
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (sub_neg.mpr (bSide.trans aSide)) (by positivity))
    (mul_neg_of_pos_of_neg (sub_pos.mpr bSide) (sub_neg.mpr aSide))

end PlanarHom.CirclePoleChart
