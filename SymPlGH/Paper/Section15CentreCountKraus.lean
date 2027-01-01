module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic

/-!
# Lemma 15.69, the first count: the sum of the squared traces is the trace of the map of the slices

For matrices `ς_a` the number `Σ_a |tr ς_a|²` is the trace of the map `K ↦ Σ_a ς_a K ς_a^*` on the matrices of the
wire (`sum_normSq_trace_eq_mapTrace`). So two families of slices with the same map have the same count
(`sum_normSq_trace_of_sandwich_eq`): the first count of Lemma 15.69 depends on the slices of the labels of the bundle of
the centre only through that map, the end cut carried to the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix

/-- **The sum of the squared traces is the trace of the map of the slices**: `Σ_a |tr ς_a|²` is the trace of
`K ↦ Σ_a ς_a K ς_a^*`, read on the matrix units `E_ij`. -/
theorem sum_normSq_trace_eq_mapTrace {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) :
    ∑ a, star (A a).trace * (A a).trace =
      ∑ i, ∑ j, (∑ a, A a * Matrix.single i j (1 : ℂ) * (A a)ᴴ : Matrix n n ℂ) i j := by
  have e : ∀ (a : ι) (i j : n), (A a * Matrix.single i j (1 : ℂ) * (A a)ᴴ) i j = A a i i * star (A a j j) := by
    intro a i j
    have hc : ∀ k, (A a * Matrix.single i j (1 : ℂ)) i k = if k = j then A a i i else 0 := by
      intro k
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => by
        simp only [Matrix.single_apply]; rw [ite_eq_right (fun h => hb h.1.symm)]; simp) (by simp)]
      by_cases hk : k = j
      · subst hk; simp
      · have hk' : ¬j = k := fun h => hk h.symm
        simp [hk, hk']
    rw [Matrix.mul_apply]
    simp only [hc, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have t : ∀ a, star (A a).trace * (A a).trace = ∑ i, ∑ j, A a i i * star (A a j j) := by
    intro a
    simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [Matrix.sum_apply, e, t]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **Two families of slices with the same map have the same first count**: if `Σ_a ς_a K ς_a^* = Σ_z A_z K A_z^*`
for every matrix `K` of the wire, then `Σ_a |tr ς_a|² = Σ_z |tr A_z|²`. -/
theorem sum_normSq_trace_of_sandwich_eq {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (h : ∀ K : Matrix n n ℂ, ∑ a, A a * K * (A a)ᴴ = ∑ z, B z * K * (B z)ᴴ) :
    ∑ a, star (A a).trace * (A a).trace = ∑ z, star (B z).trace * (B z).trace := by
  rw [sum_normSq_trace_eq_mapTrace, sum_normSq_trace_eq_mapTrace]
  simp only [h]

/-- **The map of the slices of the columns of a matrix through a linear action**: for slices
`ς_t = Σ_w U(w, t) χ_w`, `Σ_t ς_t K ς_t^* = Σ_{w, w'} (U U^*)(w, w') χ_w K χ_{w'}^*`; for an isometry onto the range of
a projection `P` (`U U^* = P`) the map is that of `P`, whatever orthonormal basis of the range is taken. -/
theorem sandwich_sum_of_coords {ι W n : Type} [Fintype ι] [Fintype W] [Fintype n] [DecidableEq n]
    (U : Matrix W ι ℂ) (χ : W → Matrix n n ℂ) (K : Matrix n n ℂ) :
    ∑ t, (∑ w, U w t • χ w) * K * (∑ w, U w t • χ w)ᴴ =
      ∑ w, ∑ w', (U * Uᴴ) w w' • (χ w * K * (χ w')ᴴ) := by
  have e : ∀ t, (∑ w, U w t • χ w) * K * (∑ w, U w t • χ w)ᴴ =
      ∑ w, ∑ w', (U w t * star (U w' t)) • (χ w * K * (χ w')ᴴ) := by
    intro t
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [mul_comm]
  simp only [e, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]

end SymPlGH.Paper.Section15Steps
