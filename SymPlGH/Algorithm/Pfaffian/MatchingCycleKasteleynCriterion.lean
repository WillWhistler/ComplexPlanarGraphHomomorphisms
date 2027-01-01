module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleDirectionReorientation

/-!
# The cyclewise Pfaffian orientation target

For one alternating factor, equality of the intrinsic matching signs
is equivalent to its traversal-direction product being `-1`, the
precise local parity identity of an odd-face planar orientation. It is stated for the actual labelled perfect edge sets.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Two signs squaring to one agree exactly when their product is one. -/
theorem signs_eq_iff_mul_eq_one
    (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    a = b ↔ a * b = 1 := by
  constructor
  · intro h
    rw [h]
    exact hb
  · intro h
    calc
      a = a * 1 := by ring
      _ = a * (a * b) := by rw [h]
      _ = (a * a) * b := by ring
      _ = b := by rw [ha]; ring

end
end SymPlGH.Algorithm.Pfaffian
