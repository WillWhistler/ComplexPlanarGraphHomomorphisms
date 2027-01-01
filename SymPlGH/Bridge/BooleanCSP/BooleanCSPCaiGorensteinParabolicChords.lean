module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

/-!
# Chord intersections in parabolic boundary order

A straight chord of the parabola `y = x²` between the parameters
`left` and `right` has height `(x-left)*(right-x)` above the parabola.
Two distinct open chords meet exactly when their endpoints alternate.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

structure ParabolicChord where
  left : ℝ
  right : ℝ
  ordered : left < right

namespace ParabolicChord

variable (chord : ParabolicChord)

def height (x : ℝ) : ℝ := (x - chord.left) * (chord.right - x)

def HasInteriorAbscissa (x : ℝ) : Prop := chord.left < x ∧ x < chord.right

def Meets (other : ParabolicChord) (x : ℝ) : Prop :=
  chord.HasInteriorAbscissa x ∧ other.HasInteriorAbscissa x ∧ chord.height x = other.height x

def Alternates (other : ParabolicChord) : Prop :=
  (chord.left < other.left ∧ other.left < chord.right ∧ chord.right < other.right) ∨
  (other.left < chord.left ∧ chord.left < other.right ∧ other.right < chord.right)

theorem height_pos {x : ℝ} (inside : chord.HasInteriorAbscissa x) : 0 < chord.height x :=
  mul_pos (sub_pos.mpr inside.1) (sub_pos.mpr inside.2)

theorem Meets.symm {first second : ParabolicChord} {x : ℝ} (meet : first.Meets second x) :
    second.Meets first x := ⟨meet.2.1, meet.1, meet.2.2.symm⟩

theorem endpoints_ext {first second : ParabolicChord}
    (left : first.left = second.left) (right : first.right = second.right) : first = second := by
  cases first
  cases second
  cases left
  cases right
  rfl

private theorem height_lt_of_contained {inner outer : ParabolicChord} {x : ℝ}
    (left : outer.left ≤ inner.left) (right : inner.right ≤ outer.right) (different : inner ≠ outer)
    (inside : inner.HasInteriorAbscissa x) : inner.height x < outer.height x := by
  have leftFactor : 0 < x - inner.left := sub_pos.mpr inside.1
  have rightFactor : 0 < inner.right - x := sub_pos.mpr inside.2
  by_cases strictLeft : outer.left < inner.left
  · calc
      inner.height x < (x - outer.left) * (inner.right - x) :=
        mul_lt_mul_of_pos_right (by linarith) rightFactor
      _ ≤ outer.height x := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have leftSame : inner.left = outer.left := le_antisymm (le_of_not_gt strictLeft) left
    have strictRight : inner.right < outer.right := lt_of_le_of_ne right
      (fun rightSame => different (endpoints_ext leftSame rightSame))
    unfold height
    rw [leftSame]
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

private theorem alternating_of_meets_of_left_le {first second : ParabolicChord} {x : ℝ}
    (different : first ≠ second) (ordered : first.left ≤ second.left) (meet : first.Meets second x) :
    first.left < second.left ∧ second.left < first.right ∧ first.right < second.right := by
  refine ⟨?_, lt_trans meet.2.1.1 meet.1.2, ?_⟩
  · by_contra h
    have same : first.left = second.left := le_antisymm ordered (le_of_not_gt h)
    by_cases right : first.right ≤ second.right
    · have lt := height_lt_of_contained same.ge right different meet.1
      exact (ne_of_lt lt) meet.2.2
    · have lt := height_lt_of_contained ordered (le_of_not_ge right) different.symm meet.2.1
      exact (ne_of_lt lt) meet.2.2.symm
  · by_contra h
    have lt := height_lt_of_contained ordered (le_of_not_gt h) different.symm meet.2.1
    exact (ne_of_lt lt) meet.2.2.symm

/-- An intersection of unequal open chords forces alternating
boundary endpoints. Shared-endpoint and nested chords have no such
intersection. -/
theorem alternating_of_meets {first second : ParabolicChord} {x : ℝ}
    (different : first ≠ second) (meet : first.Meets second x) : first.Alternates second := by
  rcases le_total first.left second.left with order | order
  · exact Or.inl (alternating_of_meets_of_left_le different order meet)
  · exact Or.inr (alternating_of_meets_of_left_le different.symm order meet.symm)

private theorem exists_meets_of_order {first second : ParabolicChord}
    (left : first.left < second.left) (middle : second.left < first.right)
    (right : first.right < second.right) : ∃ x, first.Meets second x := by
  let spacing := second.left + second.right - first.left - first.right
  let offset := second.left * second.right - first.left * first.right
  have positive : 0 < spacing := by dsimp [spacing]; linarith
  let x := offset / spacing
  have leftProduct : 0 < (second.left - first.left) * (first.right - second.left) :=
    mul_pos (sub_pos.mpr left) (sub_pos.mpr middle)
  have rightProduct : 0 < (first.right - second.left) * (second.right - first.right) :=
    mul_pos (sub_pos.mpr middle) (sub_pos.mpr right)
  have leftBound : second.left < x := by
    apply (lt_div_iff₀ positive).mpr
    dsimp [spacing, offset]
    nlinarith
  have rightBound : x < first.right := by
    apply (div_lt_iff₀ positive).mpr
    dsimp [spacing, offset]
    nlinarith
  refine ⟨x, ⟨left.trans leftBound, rightBound⟩, ⟨leftBound, rightBound.trans right⟩, ?_⟩
  have equation : x * spacing = offset := div_mul_cancel₀ _ positive.ne'
  dsimp [spacing, offset] at equation
  unfold height
  nlinarith

/-- The intersection forced by alternating endpoints is unique. -/
theorem existsUnique_meets_of_alternating {first second : ParabolicChord}
    (alternating : first.Alternates second) : ∃! x, first.Meets second x := by
  obtain ⟨point, meet⟩ : ∃ x, first.Meets second x := by
    rcases alternating with ⟨left, middle, right⟩ | ⟨left, middle, right⟩
    · exact exists_meets_of_order left middle right
    · obtain ⟨point, meet⟩ := exists_meets_of_order left middle right
      exact ⟨point, meet.symm⟩
  refine ⟨point, meet, fun other otherMeet => ?_⟩
  have distinctSlopes : first.left + first.right - second.left - second.right ≠ 0 := by
    rcases alternating with ⟨left, _, right⟩ | ⟨left, _, right⟩ <;> linarith
  have ourEquation := meet.2.2
  have otherEquation := otherMeet.2.2
  unfold height at ourEquation otherEquation
  have cancel : (first.left + first.right - second.left - second.right) * (other - point) = 0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left distinctSlopes)

/-- The allocated lobe above the parabola is the actual straight
segment before subtracting the parabola height. -/
theorem straight_height (x : ℝ) :
    x ^ 2 + chord.height x = (chord.left + chord.right) * x - chord.left * chord.right := by
  unfold height
  ring

end ParabolicChord

end SymPlGH.Bridge.CaiGorenstein
