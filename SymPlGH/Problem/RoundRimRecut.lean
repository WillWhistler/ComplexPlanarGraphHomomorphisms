module

public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.Measured.MeasuredThetaCyclicOrder

/-!
# Change the cut of the same positively traversed circle

A new basepoint at time (s) shifts the old times by (-s) modulo
one. This keeps the measured orientation of every triple and the
exact physical point at each changed parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open unitInterval Set CirclePoleChart

/-- Start the same rim traversal at an original rim parameter. -/
def recutRimBase (base : Circle) (s : I) : Circle :=
  base * Circle.exp (2 * Real.pi * (s : ℝ))

/-- The numerical time of an original point after changing the cut. -/
def recutRimTime (s t : I) : I :=
  if after : s ≤ t then ⟨(t : ℝ) - (s : ℝ),by
    change (s : ℝ) ≤ (t : ℝ) at after
    constructor <;> linarith [s.prop.1,t.prop.2]⟩
  else ⟨(t : ℝ) - (s : ℝ) + 1,by
    have before : (t : ℝ) < (s : ℝ) := lt_of_not_ge after
    constructor <;> linarith [t.prop.1,s.prop.2]⟩

/-- Recutting the rim base reparametrizes the traversal. -/
theorem roundRimTraversal_recut (H : Plane ≃ₜ Plane) (base : Circle) (s t : I) :
    roundRimTraversal H (recutRimBase base s) (recutRimTime s t) =
      roundRimTraversal H base t := by
  change roundRimPoint H ((base * Circle.exp (2 * Real.pi * (s : ℝ))) *
    Circle.exp (2 * Real.pi * (recutRimTime s t : ℝ))) =
      roundRimPoint H (base * Circle.exp (2 * Real.pi * (t : ℝ)))
  rw [mul_assoc,← Circle.exp_add]
  congr 2
  unfold recutRimTime
  split
  · have angle : 2 * Real.pi * (s : ℝ) + 2 * Real.pi * ((t : ℝ) - (s : ℝ)) =
      2 * Real.pi * (t : ℝ) := by ring
    exact congrArg Circle.exp angle
  · have angle : 2 * Real.pi * (s : ℝ) + 2 * Real.pi * ((t : ℝ) - (s : ℝ) + 1) =
      2 * Real.pi * (t : ℝ) + 2 * Real.pi := by ring
    exact (congrArg Circle.exp angle).trans (Circle.exp_add_two_pi _)

/-- Recut times of inside times away from the cut are inside. -/
theorem recutRimTime_inside {s t : I} (inTime : Inside t) (different : t ≠ s) :
    Inside (recutRimTime s t) := by
  unfold recutRimTime
  split
  · rename_i after
    have strictly : (s : ℝ) < (t : ℝ) := lt_of_le_of_ne after (Ne.symm (Subtype.coe_ne_coe.mpr different))
    constructor <;> linarith [inTime.2,s.prop.1]
  · rename_i before
    have strictly : (t : ℝ) < (s : ℝ) := lt_of_not_ge before
    constructor <;> linarith [inTime.1,s.prop.2]

/-- The translated upper group comes before the translated lower
group, with the same increasing order inside each group. -/
theorem recutRimTime_lt_iff (s : I) {a b : I} (aInside : Inside a) (bInside : Inside b) :
    recutRimTime s a < recutRimTime s b ↔
      (s ≤ a ∧ ¬ s ≤ b) ∨ ((s ≤ a ↔ s ≤ b) ∧ a < b) := by
  have across : (a : ℝ) < (b : ℝ) + 1 := by linarith [aInside.2,bInside.1]
  have back : (b : ℝ) < (a : ℝ) + 1 := by linarith [bInside.2,aInside.1]
  change (recutRimTime s a : ℝ) < (recutRimTime s b : ℝ) ↔
    (s ≤ a ∧ ¬ s ≤ b) ∨ ((s ≤ a ↔ s ≤ b) ∧ (a : ℝ) < (b : ℝ))
  by_cases aAfter : s ≤ a <;> by_cases bAfter : s ≤ b <;>
    simp only [recutRimTime,dite_eq_left,dite_eq_right,aAfter,bAfter,not_true_eq_false,not_false_eq_true,
      and_true,true_and,false_and,and_false,false_or,true_or,iff_true,iff_false,iff_self] <;>
    first | linarith | constructor <;> intro h <;> linarith

/-- Positive recutting leaves the intrinsic cyclic order of every
triple of measured internal times unchanged. -/
theorem cyclicHeightOrder_recutRimTime (s : I) {a b c : I}
    (aInside : Inside a) (bInside : Inside b) (cInside : Inside c) :
    CyclicHeightOrder (recutRimTime s a : ℝ) (recutRimTime s b : ℝ) (recutRimTime s c : ℝ) ↔
      CyclicHeightOrder a b c := by
  unfold CyclicHeightOrder
  change ((recutRimTime s a < recutRimTime s b ∧ recutRimTime s b < recutRimTime s c) ∨
    (recutRimTime s b < recutRimTime s c ∧ recutRimTime s c < recutRimTime s a) ∨
    (recutRimTime s c < recutRimTime s a ∧ recutRimTime s a < recutRimTime s b)) ↔ _
  rw [recutRimTime_lt_iff s aInside bInside,recutRimTime_lt_iff s bInside cInside,
    recutRimTime_lt_iff s cInside aInside]
  by_cases aAfter : s ≤ a <;> by_cases bAfter : s ≤ b <;> by_cases cAfter : s ≤ c <;>
    simp only [aAfter,bAfter,cAfter,not_true_eq_false,not_false_eq_true,and_true,true_and,
      false_and,and_false,false_or,or_false,iff_true,iff_false,iff_self] <;>
    simp only [← Subtype.coe_lt_coe,← Subtype.coe_le_coe] at * <;>
    grind

end PlanarHom.MultiGraph
