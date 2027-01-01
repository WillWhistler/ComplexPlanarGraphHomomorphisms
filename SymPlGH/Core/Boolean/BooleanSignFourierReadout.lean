module

public import SymPlGH.Core.Boolean.BooleanSignOrthogonality

/-!
# A nonzero Boolean table has a nonzero linear sign sum

The checked sign orthogonality recovers a table entry from the linear
sign sums. This lets a fixed diagonal sign choice select a nonzero
readout of a quadratic slice.
-/

@[expose] public section

namespace SymPlGH.Core

private theorem zmodTwo_add_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  have table : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  exact table a b

open scoped Classical BigOperators

variable {K I : Type} [Field K] [CharZero K] [Fintype I]

omit [CharZero K] in
private theorem sum_booleanSigns_at_two_words (x y : I → ZMod 2) :
    (∑ u : I → ZMod 2,
      booleanSign (K := K) (∑ i, u i * x i) * booleanSign (K := K) (∑ i, u i * y i)) =
      if x = y then (2 : K) ^ Fintype.card I else 0 := by
  classical
  have zero : (∀ i, x i + y i = 0) ↔ x = y := by
    constructor
    · intro all
      exact funext (fun i => (zmodTwo_add_zero_iff _ _).mp (all i))
    · intro equal i
      exact (zmodTwo_add_zero_iff _ _).mpr (congrFun equal i)
  calc
    _ = ∑ u : I → ZMod 2, booleanSign (K := K) (∑ i, u i * (x i + y i)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← booleanSign_add]
      simp [mul_add, Finset.sum_add_distrib]
    _ = _ := by
      simpa only [zero] using (sum_booleanSign_linear (K := K) (fun i => x i + y i))

/-- At least one linear sign twist of a nonzero finite Boolean table
has nonzero complete sum. -/
theorem exists_booleanLinearSign_sum_ne_zero (f : (I → ZMod 2) → K)
    (nonzero : ∃ x, f x ≠ 0) :
    ∃ u : I → ZMod 2,
      (∑ x : I → ZMod 2, f x * booleanSign (K := K) (∑ i, u i * x i)) ≠ 0 := by
  classical
  obtain ⟨point, pointNonzero⟩ := nonzero
  let weighted (u : I → ZMod 2) := ∑ x : I → ZMod 2, f x * booleanSign (K := K) (∑ i, u i * x i)
  by_contra! vanish
  have recover : (∑ u : I → ZMod 2, weighted u * booleanSign (K := K) (∑ i, u i * point i)) =
      f point * (2 : K) ^ Fintype.card I := by
    calc
      _ = ∑ x : I → ZMod 2, f x *
          (∑ u : I → ZMod 2,
            booleanSign (K := K) (∑ i, u i * x i) * booleanSign (K := K) (∑ i, u i * point i)) := by
              simp only [weighted, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
      _ = _ := by
        simp_rw [sum_booleanSigns_at_two_words]
        simp [Finset.sum_ite_eq', mul_ite]
  have eqZero : (∑ u : I → ZMod 2, weighted u * booleanSign (K := K) (∑ i, u i * point i)) = 0 := by
    simp [weighted, vanish]
  exact mul_ne_zero pointNonzero (pow_ne_zero _ (by norm_num)) (recover.symm.trans eqZero)

end SymPlGH.Core
