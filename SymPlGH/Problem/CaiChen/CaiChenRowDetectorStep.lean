module

public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorExponent
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The bounded-power common step

Liu–Meng, arXiv:2608.14845, Lemma 8.2 and Theorem 8.4 use the
least common multiple of the positive integers up to the domain
size. Mathlib's `Nat.lcmUpto` supplies that step, including at domain
size zero.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

/-- The detector's power-progression step. -/
def rowDetectorStep (d : ℕ) : ℕ := Nat.lcmUpto d

/-- The row detector step is positive. -/
theorem rowDetectorStep_pos (d : ℕ) :
    0 < rowDetectorStep d :=
  Nat.lcmUpto_pos d

/-- Every positive integer up to `d` divides the row detector step. -/
theorem dvd_rowDetectorStep
    {d m : ℕ} (hpositive : 0 < m) (hbound : m ≤ d) :
    m ∣ rowDetectorStep d := by
  unfold rowDetectorStep Nat.lcmUpto
  exact Finset.dvd_lcm
    (Finset.mem_Icc.mpr ⟨hpositive, hbound⟩)

end SymPlGH.Problem.CaiChen
