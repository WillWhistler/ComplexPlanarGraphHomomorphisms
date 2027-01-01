module

public import SymPlGH.Problem.Directed.DirectedMomentSupport
public import PlanarHom.Structures
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Nonzero moment diagonals from sampled nonnegative classes

A nonnegative classified graph cannot connect a loopless colour to a
colour with a loop. For the signed moment path, a closest supported
colour has a nonzero loop polynomial and nonzero connections in both
directions. This forces a nonzero diagonal polynomial at each colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Structures
open PlanarHom
open PlanarHom.Boolean (Cube)
open scoped Classical

private theorem nonnegativeClass_diagonal_ne_zero {C : Type} (M : Matrix C C ℝ)
    (classified : NonnegativeClass M) (i j : C)
    (edge : M i j ≠ 0) (loop : M j j ≠ 0) : M i i ≠ 0 := by
  obtain ⟨t, block, _, offBlock, inside⟩ := classified
  have same : block i = block j := by
    by_contra different
    exact edge (offBlock i j different)
  let x : {c : C // block c = block i} := ⟨i, rfl⟩
  let y : {c : C // block c = block i} := ⟨j, same.symm⟩
  cases inside (block i) with
  | zero e h => exact (edge (h x y)).elim
  | positive k d hk a ρ ha hρ e h =>
    have entry := h x x
    change M i i = _ at entry
    rw [entry]
    exact (mul_pos (mul_pos (ha _) (ha _)) (PlanarHom.Boolean.tensor_pos hρ _ _)).ne'
  | bipartite k l d hk hl a b ρ ha hb hρ e h =>
    apply (loop ?_).elim
    have entry := h y y
    change M j j = _ at entry
    rw [entry]
    cases (e y).1 <;> simp [bipartiteAmplitude]

/-- A nonzero edge to a looped vertex forces a nonzero diagonal in
an allowed nonnegative class, also before the actual-row quotient. -/
theorem positiveVertexWeightClass_diagonal_ne_zero {C : Type} [Fintype C]
    (M : Matrix C C ℝ) (w : C → ℝ) (symmetric : ∀ i j, M i j = M j i)
    (classified : PositiveVertexWeightClass M w symmetric) (i j : C)
    (edge : M i j ≠ 0) (loop : M j j ≠ 0) : M i i ≠ 0 := by
  exact nonnegativeClass_diagonal_ne_zero (Twins.quotientMatrix M symmetric)
    classified.unweighted (Quotient.mk _ i) (Quotient.mk _ j) edge loop

/-- The symmetric nonnegative product of the two directed moment
values, on the original colour set. -/
def directedMomentReturnSample {d : ℕ} {C : Type} (site : C → Cube d)
    (weights : Fin d → ℕ) (H : Cube d → Cube d → ℂ) (E : Cube d → ℂ)
    (m n : ℕ) (z : ℂ) (scale : ℝ) : Matrix C C ℝ :=
  fun i j => scale * Complex.normSq
    ((directedMomentPolynomial weights H E m n (site i) (site j)).eval z *
      (directedMomentPolynomial weights H E m n (site j) (site i)).eval z)

/-- Infinitely many classified squared returns rule out an identically
zero signed moment diagonal at any site. -/
theorem directedMomentPolynomial_diagonal_ne_zero_of_samples {d : ℕ} {C : Type} [Fintype C]
    (site : C → Cube d) (onto : Function.Surjective site)
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (H : Cube d → Cube d → ℂ) (live : ∀ x y, H x y ≠ 0)
    (symmetric_H : ∀ x y, H x y = H y x)
    (E : Cube d → ℂ) (nonzero : ∃ x, E x ≠ 0)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (scale : ℝ) (scaleLive : scale ≠ 0)
    (samples : Set ℂ) (infinite : samples.Infinite)
    (classified : ∀ z ∈ samples,
      let M := directedMomentReturnSample site weights H E m n z scale
      ∃ symmetric : ∀ i j, M i j = M j i,
        PositiveVertexWeightClass M (fun _ => 1) symmetric) :
    ∀ s, directedMomentPolynomial weights H E m n s s ≠ 0 := by
  intro s zero
  obtain ⟨y, _, forward, reverse, loop⟩ := exists_directedMomentPolynomial_support
    weights positive H live symmetric_H E nonzero m n hm hn s
  let A := directedMomentPolynomial weights H E m n s y
  let B := directedMomentPolynomial weights H E m n y s
  let D := directedMomentPolynomial weights H E m n y y
  have roots : ({z | A.IsRoot z} ∪ {z | B.IsRoot z} ∪ {z | D.IsRoot z} : Set ℂ).Finite :=
    ((Polynomial.finite_setOfPred_isRoot forward).union
      (Polynomial.finite_setOfPred_isRoot reverse)).union (Polynomial.finite_setOfPred_isRoot loop)
  obtain ⟨z, admitted, avoids⟩ := (infinite.sdiff roots).nonempty
  have az : A.eval z ≠ 0 := fun hz => avoids (Or.inl (Or.inl hz))
  have bz : B.eval z ≠ 0 := fun hz => avoids (Or.inl (Or.inr hz))
  have dz : D.eval z ≠ 0 := fun hz => avoids (Or.inr hz)
  obtain ⟨i, hi⟩ := onto s
  obtain ⟨j, hj⟩ := onto y
  let M := directedMomentReturnSample site weights H E m n z scale
  have hEdge : M i j ≠ 0 := by
    unfold M directedMomentReturnSample
    rw [hi, hj]
    exact mul_ne_zero scaleLive (Complex.normSq_eq_zero.not.mpr (mul_ne_zero az bz))
  have hLoop : M j j ≠ 0 := by
    unfold M directedMomentReturnSample
    rw [hj]
    exact mul_ne_zero scaleLive (Complex.normSq_eq_zero.not.mpr (mul_ne_zero dz dz))
  obtain ⟨symmetric, hClass⟩ := classified z admitted
  have h := positiveVertexWeightClass_diagonal_ne_zero M (fun _ => 1) symmetric hClass
    i j hEdge hLoop
  apply h
  unfold M directedMomentReturnSample
  simp [hi, zero]

end SymPlGH.TwoSorted
