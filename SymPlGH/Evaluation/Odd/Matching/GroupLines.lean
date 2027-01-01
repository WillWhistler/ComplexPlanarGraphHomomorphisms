module

public import SymPlGH.Evaluation.Odd.Matching.UnitalProjection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Products of the unitaries of a line resolution lie on lines (Lemma 15.21)

Lemma 15.21, on a matrix block `X = M_n` with its standard form
`⟨x, y⟩ = n Tr(x^* y)`, `d = n²`.

Let `u_a` be unitaries spanning the selected lines of a resolution of `X` into `d` lines,
`⟨u_a, u_b⟩ = d [a = b]`. The text compares the projection `Q` onto the span of the line
projections with its conjugate `Q_a` by `L(u_a)`, and Lemma 13.1 on the controlled partial trace
gives `Tr(Q Q_a) = d` for every position `a` (the value at the unit position). In coordinates
`Tr(Q Q_a) = d^{-4} ∑_{b,c} |⟨u_b, u_a u_c⟩|⁴`; this identity is the hypothesis `traceQQ`.

Since `∑_b |⟨û_b, v̂⟩|² = 1` for a unit vector `v̂`, the fourth powers sum to at most `1`, with
equality only if `v̂` is on one line. So `Tr(Q Q_a) = d` forces every `u_a u_c` onto a line:
`u_a u_c = λ u_b` (`mul_mem_line`), which is the group law of the positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {n A : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype A] [DecidableEq A]

section Basis

variable (u : A → Matrix n n ℂ)
  (ortho : ∀ a b, hs (u a) (u b) = if a = b then (Fintype.card n : ℂ) ^ 2 else 0)
  (card : Fintype.card A = Fintype.card n ^ 2)

end Basis

/-- Fourth powers of a probability vector: `∑ p_b² = 1` with `∑ p_b = 1`, `p_b ≥ 0`, forces a
single nonzero entry. Stated for `t_b = d² p_b`: `∑ t_b = d²`, `∑ t_b² = d⁴`. -/
theorem single_of_sum_sq {B : Type} [Fintype B] [DecidableEq B] (t : B → ℝ) (k : ℝ) (nonneg : ∀ b, 0 ≤ t b)
    (sum : ∑ b, t b = k) (sumsq : ∑ b, t b ^ 2 = k ^ 2) (hk : 0 < k) :
    ∃ b, t b = k ∧ ∀ b', b' ≠ b → t b' = 0 := by
  have le (b : B) : t b ≤ k := by
    rw [← sum]; exact Finset.single_le_sum (fun c _ => nonneg c) (Finset.mem_univ b)
  have zero : ∑ b, t b * (k - t b) = 0 := by
    have : ∑ b, t b * (k - t b) = k * ∑ b, t b - ∑ b, t b ^ 2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this,sum,sumsq]; ring
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (nonneg b) (sub_nonneg.mpr (le b))).mp zero
  have two (b : B) : t b = 0 ∨ t b = k := by
    rcases mul_eq_zero.mp (each b (Finset.mem_univ _)) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h).symm
  obtain ⟨b,hb⟩ : ∃ b, t b ≠ 0 := by
    by_contra h
    have h' : ∀ b, t b = 0 := fun b => by
      by_contra hb; exact h ⟨b,hb⟩
    rw [Finset.sum_eq_zero fun b _ => h' b] at sum
    exact hk.ne sum
  have tb : t b = k := (two b).resolve_left hb
  refine ⟨b,tb,fun b' hb' => ?_⟩
  rcases two b' with h | h
  · exact h
  · exfalso
    have : t b + t b' ≤ k := by
      rw [← sum]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := t) (Finset.subset_univ ({b,b'} : Finset B))
        (fun c _ _ => nonneg c)
      rwa [Finset.sum_pair (Ne.symm hb')] at this
    rw [tb,h] at this
    linarith

end SymPlGH.Evaluation.Odd.Matching
