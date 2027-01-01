module

public import SymPlGH.Problem.Directed.DirectedCubePhase
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# The first coefficient of a directed cube path

For positive bit weights the smallest possible two-step distance
is the direct distance. Its summands are precisely the Boolean
interval. The associated formal polynomial therefore exposes the
interval coefficient without a limiting convention.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ}

/-- Weighted Hamming distance in the given cube coordinates. -/
def cubeWeightDistance (weights : Fin d → ℕ) (x y : Cube d) : ℕ :=
  ∑ i : Fin d, if x i = y i then 0 else weights i

def outsideWeight (weights : Fin d → ℕ) (x z y : Cube d) : ℕ :=
  ∑ i : Fin d, if x i = y i ∧ z i ≠ x i then weights i else 0

/-- The weighted distances via a middle point exceed the direct distance by twice the outside
    weight. -/
theorem cubeWeightDistance_via (weights : Fin d → ℕ) (x z y : Cube d) :
    cubeWeightDistance weights x z + cubeWeightDistance weights z y =
      cubeWeightDistance weights x y + 2 * outsideWeight weights x z y := by
  unfold cubeWeightDistance outsideWeight
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases z i <;> cases y i <;> simp <;> omega

private theorem outsideWeight_eq_zero_iff (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (x z y : Cube d) : outsideWeight weights x z y = 0 ↔ InCubeInterval x z y := by
  unfold outsideWeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro zero i
    by_contra outside
    obtain ⟨hx, hy⟩ := not_or.mp outside
    have same : x i = y i := by
      cases a : x i <;> cases b : y i <;> cases c : z i <;> simp_all
    have h := zero i (Finset.mem_univ i)
    rw [ite_eq_left ⟨same, hx⟩] at h
    exact (positive i).ne' h
  · intro within i _
    by_cases h : x i = y i ∧ z i ≠ x i
    · rcases within i with here | there
      · exact (h.2 here).elim
      · exact (h.2 (there.trans h.1.symm)).elim
    · exact ite_eq_right h

/-- For positive weights equality in the two-step bound is exactly
membership in the Boolean interval. -/
theorem cubeWeightDistance_eq_via_iff (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (x z y : Cube d) :
    cubeWeightDistance weights x z + cubeWeightDistance weights z y = cubeWeightDistance weights x y ↔
      InCubeInterval x z y := by
  rw [cubeWeightDistance_via, ← outsideWeight_eq_zero_iff weights positive x z y]
  omega

variable {K : Type} [CommSemiring K]

/-- The two directed arcs evaluated with a common monomial variable
and positive prescribed coordinate weights. -/
def directedCubePathPolynomial (weights : Fin d → ℕ) (Θ : Cube d → Cube d → K)
    (x y : Cube d) : Polynomial K :=
  ∑ z : Cube d,
    Polynomial.C (Θ x z * Θ z y) *
      Polynomial.X ^ (cubeWeightDistance weights x z + cubeWeightDistance weights z y)

/-- At the first possible exponent the coefficient is the sum over
the actual interval. This statement allows cancellation in that sum. -/
theorem directedCubePathPolynomial_intervalCoeff
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i) (Θ : Cube d → Cube d → K)
    (x y : Cube d) :
    (directedCubePathPolynomial weights Θ x y).coeff (cubeWeightDistance weights x y) =
      ∑ z : Cube d with InCubeInterval x z y, Θ x z * Θ z y := by
  unfold directedCubePathPolynomial
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases within : InCubeInterval x z y
  · have equal := (cubeWeightDistance_eq_via_iff weights positive x z y).mpr within
    simp [equal, within]
  · have different := (cubeWeightDistance_eq_via_iff weights positive x z y).not.mpr within
    simp [Ne.symm different, within]

/-- The constant term on the diagonal is fixed by the normalization. -/
theorem directedCubePathPolynomial_diag (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (Θ : Cube d → Cube d → K) (diag : ∀ x, Θ x x = 1) (x : Cube d) :
    (directedCubePathPolynomial weights Θ x x).coeff 0 = 1 := by
  have distance : cubeWeightDistance weights x x = 0 := by simp [cubeWeightDistance]
  rw [← distance, directedCubePathPolynomial_intervalCoeff weights positive]
  have h (z : Cube d) : InCubeInterval x z x ↔ z = x := by
    constructor
    · intro inside
      funext i
      exact (inside i).elim id id
    · rintro rfl i
      exact Or.inl rfl
  have only : (Finset.univ.filter (fun z : Cube d => InCubeInterval x z x)) = {x} := by
    ext z
    simp [h]
  rw [only, Finset.sum_singleton, diag, one_mul]

private theorem interval_eq_pair_of_adjacent {x y : Cube d} (j : Fin d)
    (agree : ∀ i, i ≠ j → x i = y i) (z : Cube d) :
    InCubeInterval x z y ↔ z = x ∨ z = y := by
  constructor
  · intro h
    rcases h j with left | right
    · left
      funext i
      by_cases same : i = j
      · subst i; exact left
      · exact (h i).elim id (fun other => other.trans (agree i same).symm)
    · right
      funext i
      by_cases same : i = j
      · subst i; exact right
      · exact (h i).elim (fun here => here.trans (agree i same)) id
  · intro h i
    exact h.elim (fun left => Or.inl (congrFun left i)) (fun right => Or.inr (congrFun right i))

/-- An edge has exactly two minimizing internal colours, both with
the same directed coefficient. -/
theorem directedCubePathPolynomial_edgeCoeff (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (Θ : Cube d → Cube d → K) (diag : ∀ x, Θ x x = 1) (x y : Cube d)
    (j : Fin d) (different : x j ≠ y j) (agree : ∀ i, i ≠ j → x i = y i) :
    (directedCubePathPolynomial weights Θ x y).coeff (cubeWeightDistance weights x y) = 2 * Θ x y := by
  rw [directedCubePathPolynomial_intervalCoeff weights positive]
  have hset : (Finset.univ.filter (fun z : Cube d => InCubeInterval x z y)) = {x, y} := by
    ext z
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using interval_eq_pair_of_adjacent j agree z
  have hne : x ≠ y := fun same => different (congrFun same j)
  rw [hset, Finset.sum_pair hne, diag, diag, one_mul, mul_one, two_mul]

end SymPlGH.TwoSorted
