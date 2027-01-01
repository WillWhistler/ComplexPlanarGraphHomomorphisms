module

public import SymPlGH.Decision.Even.Reading

/-!
# The block test at the unit

Theorem 42.1: for a single region `b^*` on two intervals is a combination of the
indicated `d^*` after decomposition, by the block test at the unit; the blocks after decomposition are zero between
different names and scalar on each copy of the same name.

A map `φ : H_i H_j → 1`, written as a matrix `H_i × H_j`, that vanishes on every summand of
nonzero name of a decomposition `d` of `H_i H_j` lies in the span of the rows of the summands of
name zero (`mem_span_unitRows`); with `H_0` one-dimensional these rows are the `(d^{0,a}_{ij})^*`.
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open Matrix

variable {K : Type*} [CommRing K] {ι : Type*} {Hc : ι → Type*} [∀ i, Fintype (Hc i)]
  [∀ i, DecidableEq (Hc i)]

/-- The rows of the summands of name `zero` of a decomposition of `H_i H_j`, read as matrices
`H_i × H_j`: the maps `(d^{0,a}_{ij})^*`. -/
def unitRows (zero : ι) {i j : ι} (Δ : Decomposition (K := K) Hc (Hc i × Hc j)) :
    Set (Matrix (Hc i) (Hc j) K) :=
  {ψ | ∃ b, Δ.name b = zero ∧ ∃ x, ψ = Matrix.of fun h h' => Δ.row b x (h, h')}

/-- **The block test at the unit**: a map `H_i H_j → 1` vanishing on every summand of nonzero
name is a combination of the `(d^{0,a}_{ij})^*`. -/
theorem mem_span_unitRows (zero : ι) {i j : ι} (Δ : Decomposition (K := K) Hc (Hc i × Hc j))
    (φ : Matrix (Hc i) (Hc j) K)
    (hφ : ∀ b, Δ.name b ≠ zero → ∀ x, ∑ p : Hc i × Hc j, φ p.1 p.2 * Δ.col b p x = 0) :
    φ ∈ Submodule.span K (unitRows zero Δ) := by
  have key : φ = ∑ b, ∑ x, (∑ p : Hc i × Hc j, φ p.1 p.2 * Δ.col b p x) •
      (Matrix.of fun h h' => Δ.row b x (h, h') : Matrix (Hc i) (Hc j) K) := by
    ext h h'
    have e : ∀ p : Hc i × Hc j, ∑ b, ∑ x, Δ.col b p x * Δ.row b x (h, h') =
        if p = (h, h') then 1 else 0 := by
      intro p
      have := congrFun (congrFun Δ.resolve p) (h, h')
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply] using this
    calc φ h h' = ∑ p : Hc i × Hc j, φ p.1 p.2 * (if p = (h, h') then 1 else 0) := by
          simp [mul_ite, Finset.sum_ite_eq']
      _ = ∑ p : Hc i × Hc j, ∑ b, ∑ x, φ p.1 p.2 * Δ.col b p x * Δ.row b x (h, h') := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← e p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ b, ∑ x, ∑ p : Hc i × Hc j, φ p.1 p.2 * Δ.col b p x * Δ.row b x (h, h') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := by
          simp [Matrix.sum_apply, Finset.sum_mul]
  rw [key]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun x _ => ?_
  by_cases hb : Δ.name b = zero
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, x, rfl⟩)
  · rw [hφ b hb x, zero_smul]; exact zero_mem _

end SymPlGH.Decision.Even
