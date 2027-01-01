module

public import SymPlGH.Problem.Directed.DirectedCubeReturnPolynomial
public import SymPlGH.Problem.CubeIntervalCard

/-!
# The support test for a signed moment path

The least weighted distance to a nonzero moment gives a distinguished
inner colour. Its term is alone at its degree in both directions of
the two-bundle path. The diagonal of the distinguished colour also
has a nonzero constant term.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ} {K : Type} [Field K]

/-- A two-bundle path through the signed moment on its internal cube. -/
def directedMomentPolynomial (weights : Fin d → ℕ) (H : Cube d → Cube d → K)
    (E : Cube d → K) (m n : ℕ) (s t : Cube d) : Polynomial K :=
  ∑ u : Cube d, Polynomial.C (E u * (H s u ^ m * H u t ^ n)) *
    Polynomial.X ^ (m * cubeWeightDistance weights s u + n * cubeWeightDistance weights u t)

/-- The directed moment polynomial at `z` is `∑ u, E u * (H s u * z ^ dist s u) ^ m * (H u t * z ^
    dist u t) ^ n`, with `dist` the weighted cube distance. -/
theorem directedMomentPolynomial_eval (weights : Fin d → ℕ) (H : Cube d → Cube d → K)
    (E : Cube d → K) (m n : ℕ) (s t : Cube d) (z : K) :
    (directedMomentPolynomial weights H E m n s t).eval z =
      ∑ u : Cube d, E u * ((H s u * z ^ cubeWeightDistance weights s u) ^ m *
        (H u t * z ^ cubeWeightDistance weights u t) ^ n) := by
  unfold directedMomentPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_add, mul_pow, pow_mul']
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem distance_self (weights : Fin d → ℕ) (x : Cube d) :
    cubeWeightDistance weights x x = 0 := by
  simp [cubeWeightDistance]

/-- The coefficient from a closest supported colour cannot cancel
with another term in the directed path. -/
theorem directedMomentPolynomial_ne_zero_of_closest
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (H : Cube d → Cube d → K) (E : Cube d → K) (m n : ℕ) (hn : 0 < n)
    (s y : Cube d) (hy : E y ≠ 0)
    (hs : H s y ≠ 0) (hyy : H y y ≠ 0)
    (closest : ∀ u, E u ≠ 0 →
      cubeWeightDistance weights s y ≤ cubeWeightDistance weights s u) :
    directedMomentPolynomial weights H E m n s y ≠ 0 := by
  let target := m * cubeWeightDistance weights s y
  have coeff : (directedMomentPolynomial weights H E m n s y).coeff target =
      E y * (H s y ^ m * H y y ^ n) := by
    unfold directedMomentPolynomial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single y]
    · rw [Polynomial.coeff_C_mul_X_pow, distance_self, mul_zero, add_zero]
      exact ite_eq_left rfl
    · intro u _ different
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases live : E u = 0
      · simp [live]
      have first := Nat.mul_le_mul_left m (closest u live)
      have second := Nat.mul_pos hn (cubeWeightDistance_pos_of_ne weights positive different)
      exact ite_eq_right (by omega)
    · simp
  intro zero
  rw [zero, Polynomial.coeff_zero] at coeff
  exact (mul_ne_zero hy (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hyy))) coeff.symm

/-- Reversing the direction exchanges the arguments of the directed moment polynomial. -/
theorem directedMomentPolynomial_reverse
    (weights : Fin d → ℕ) (H : Cube d → Cube d → K)
    (symmetric : ∀ s t, H s t = H t s)
    (E : Cube d → K) (m n : ℕ) (s t : Cube d) :
    directedMomentPolynomial weights H E n m t s =
      directedMomentPolynomial weights H E m n s t := by
  unfold directedMomentPolynomial
  apply Finset.sum_congr rfl
  intro u _
  rw [symmetric t u, symmetric u s, cubeWeightDistance_symm weights t u,
    cubeWeightDistance_symm weights u s, add_comm, mul_comm (H u t ^ n)]

/-- Some colour provides a surviving connection in both directions
from the prescribed colour, and a surviving loop at its own colour. -/
theorem exists_directedMomentPolynomial_support
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (H : Cube d → Cube d → K) (live : ∀ s t, H s t ≠ 0)
    (symmetric : ∀ s t, H s t = H t s)
    (E : Cube d → K) (nonzero : ∃ y, E y ≠ 0)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (s : Cube d) :
    ∃ y, E y ≠ 0 ∧ directedMomentPolynomial weights H E m n s y ≠ 0 ∧
      directedMomentPolynomial weights H E m n y s ≠ 0 ∧
      directedMomentPolynomial weights H E m n y y ≠ 0 := by
  let support := Finset.univ.filter (fun y => E y ≠ 0)
  have inhabited : support.Nonempty := by
    obtain ⟨y, hy⟩ := nonzero
    exact ⟨y, by simp [support, hy]⟩
  obtain ⟨y, hy, hyMin⟩ := Finset.exists_min_image support
    (cubeWeightDistance weights s) inhabited
  have wy : E y ≠ 0 := (Finset.mem_filter.mp hy).2
  have closest (u : Cube d) (hu : E u ≠ 0) :
      cubeWeightDistance weights s y ≤ cubeWeightDistance weights s u :=
    hyMin u (by simp [support, hu])
  refine ⟨y, wy, ?_, ?_, ?_⟩
  · exact directedMomentPolynomial_ne_zero_of_closest weights positive H E m n hn s y wy
      (live s y) (live y y) closest
  · rw [directedMomentPolynomial_reverse weights H symmetric E n m s y]
    exact directedMomentPolynomial_ne_zero_of_closest weights positive H E n m hm s y wy
      (live s y) (live y y) closest
  · apply directedMomentPolynomial_ne_zero_of_closest weights positive H E m n hn y y wy
      (live y y) (live y y)
    simp [distance_self]

end SymPlGH.TwoSorted
