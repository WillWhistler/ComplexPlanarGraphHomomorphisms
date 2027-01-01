module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The bounds of the simple support of the even test

The bank bound is the dimension estimate for one shore. For the square carriers we
keep one complementary grade after cancellation (Theorem 42.2).
The original table still has all its labels.
-/

@[expose] public section

namespace SymPlGH.Decision.Even.Bound

/-- The bound of the words of one bank of `n` currents on a shore of `q` colours: `q! ∑_{j ≤ q} (n q)^j`. -/
def shoreBound (q n : ℕ) : ℕ := q.factorial * ∑ j ∈ Finset.range (q + 1), (n * q) ^ j

/-- Number of square grades at period h. -/
def squareGrades (h : ℕ) : ℕ := if 2 ∣ h then h / 2 else h

/-- The number of square grades `squareGrades h` is at most `h`. -/
theorem squareGrades_le (h : ℕ) : squareGrades h ≤ h := by
  unfold squareGrades
  split <;> omega

/-- For positive `h`, the number of square grades is positive. -/
theorem squareGrades_pos {h : ℕ} (hh : 0 < h) : 0 < squareGrades h := by
  unfold squareGrades
  split <;> omega

/-- `h` divides twice the number of square grades. -/
theorem dvd_twice_squareGrades (h : ℕ) : h ∣ 2 * squareGrades h := by
  unfold squareGrades
  split
  · rename_i e
    rw [Nat.mul_div_cancel' e]
  · exact dvd_mul_left _ _

/-- At `h = 2^(t+1)` the number of square grades is `2^t`. -/
theorem squareGrades_pow (t : ℕ) : squareGrades (2 ^ (t + 1)) = 2 ^ t := by
  rw [pow_succ', squareGrades, ite_eq_left (dvd_mul_right _ _)]
  omega

/-- Total dimension after the two bank reductions and one residual square carrier. -/
def nameBound (q h a b : ℕ) : ℕ :=
  (squareGrades h * q.factorial ^ 2 * q) * shoreBound q a * shoreBound q b

/-- The shore bound is at least one. -/
theorem one_le_shoreBound (q n : ℕ) : 1 ≤ shoreBound q n := by
  unfold shoreBound
  have h1 : 1 ≤ q.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : 1 ≤ ∑ j ∈ Finset.range (q + 1), (n * q) ^ j := by
    calc 1 = (n * q) ^ 0 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j => (n * q) ^ j) (fun j _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.succ_pos q))
  calc 1 = 1 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul h1 h2

/-- The shore bound is monotone in both arguments. -/
theorem shoreBound_mono {q q' n n' : ℕ} (hq : q ≤ q') (hn : n ≤ n') : shoreBound q n ≤ shoreBound q' n' := by
  unfold shoreBound
  refine Nat.mul_le_mul (Nat.factorial_le hq) ?_
  calc ∑ j ∈ Finset.range (q + 1), (n * q) ^ j ≤ ∑ j ∈ Finset.range (q + 1), (n' * q') ^ j :=
        Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.mul_le_mul hn hq) j
    _ ≤ ∑ j ∈ Finset.range (q' + 1), (n' * q') ^ j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hq))

/-- The name bound is monotone in its last two arguments. -/
theorem nameBound_mono {q h a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : nameBound q h a b ≤ nameBound q h a' b' := by
  unfold nameBound
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (shoreBound_mono le_rfl ha)) (shoreBound_mono le_rfl hb)

end SymPlGH.Decision.Even.Bound
