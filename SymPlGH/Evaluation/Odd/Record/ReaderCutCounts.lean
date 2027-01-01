module

public import SymPlGH.Evaluation.Odd.Record.ReaderGramTraces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut traces of a reader from the multiplicities of its selected piece (Lemma 15.17)

Lemma 15.17 (the reader `Θ` onto `S_i^v ⊗_(L_i) φ S_j`), notes: the reader counts
`N_Y d = d_B p d`, `N_Yᵗ d = d_B q d`.

Let a module `Y` over a reference with block units `e_α` of sizes `d_α` carry an idempotent `Θ` whose range has the
multiplicity matrix `N` (left block `α`, right block `γ`), read through the cut traces
`tr (e_α Θ) = d_α (N d)_α` and `tr (Θ ê_γ) = d_γ (Nᵗ d)_γ` (`ê_γ` the right action). If `N = M_iᵗ U M_j` for the
multiplicity matrices of the two rows of the selected piece (Lemma 15.17), then for every central `z = ∑ c_α e_α` and
`P = ∑ p_α e_α`, `Q = ∑ q_α e_α`:

* `trace_leftCut_eq`: `tr (l(z) Θ) = d_B tr (L_P L_z)`;
* `trace_rightCut_eq`: `tr (Θ r(z)) = d_B tr (L_Q L_z)`,

where the traces on the right are those of the left regular action, `tr (L_(e_α) L_(e_β)) = [α = β] d_α²`. These are
the two cut counts of `FusedSlotCounts`, read in a realization of the fused datum.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

section Counts

variable {𝕜 : Type} [Field 𝕜] {α ℓ ℓ' Y Λ : Type} [Fintype α] [DecidableEq α] [Fintype ℓ] [Fintype ℓ']
  [Fintype Y] [Fintype Λ] [DecidableEq Λ]

/-- The trace of the left regular action of a combination of block units against another. -/
theorem trace_blocks_mul (E : α → Matrix Λ Λ 𝕜) (d : α → 𝕜)
    (hE : ∀ a b, E a * E b = if a = b then E a else 0) (htr : ∀ a, (E a).trace = d a * d a) (p c : α → 𝕜) :
    ((∑ a, p a • E a) * ∑ a, c a • E a).trace = ∑ a, p a * c a * (d a * d a) := by
  rw [Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, trace_sum, Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hE, ite_eq_left rfl, trace_smul, trace_smul, htr, smul_eq_mul, smul_eq_mul]
    ring
  · intro b _ hb
    rw [Matrix.smul_mul, Matrix.mul_smul, hE, ite_eq_right (Ne.symm hb), smul_zero, smul_zero, trace_zero]
  · simp

/-- **The left cut trace of a reader from the multiplicities of its piece** (Lemma 15.17): with
`tr (e_α Θ) = d_α (N d)_α`, `N = M_iᵗ U M_j` and the multiplicities of the two rows,
`tr (l(z) Θ) = d_B tr (L_P L_z)` for `z = ∑ c_α e_α`, `P = ∑ p_α e_α`. -/
theorem trace_leftCut_eq (Θ : Matrix Y Y 𝕜) (e : α → Matrix Y Y 𝕜) (E : α → Matrix Λ Λ 𝕜) (d : α → 𝕜)
    (hE : ∀ a b, E a * E b = if a = b then E a else 0) (htr : ∀ a, (E a).trace = d a * d a)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (p : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hj : Mj *ᵥ d = (b / ρ) • dj) (hU : U *ᵥ dj = di) (hi : Miᵀ *ᵥ di = ρ • (p * d))
    (hΘ : ∀ a, (e a * Θ).trace = d a * ((Miᵀ * U * Mj) *ᵥ d) a) (c : α → 𝕜) :
    ((∑ a, c a • e a) * Θ).trace = b * ((∑ a, p a • E a) * ∑ a, c a • E a).trace := by
  have hN := multiplicity_reader Mi Mj U d di dj p hρ hj hU hi
  rw [trace_blocks_mul E d hE htr, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, trace_smul, hΘ, hN, smul_eq_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **The right cut trace of a reader from the multiplicities of its piece** (Lemma 15.17): with
`tr (Θ ê_α) = d_α (Nᵗ d)_α`, `N = M_iᵗ U M_j` and the multiplicities of the two rows,
`tr (Θ r(z)) = d_B tr (L_Q L_z)` for `z = ∑ c_α ê_α`, `Q = ∑ q_α e_α`. -/
theorem trace_rightCut_eq (Θ : Matrix Y Y 𝕜) (e : α → Matrix Y Y 𝕜) (E : α → Matrix Λ Λ 𝕜) (d : α → 𝕜)
    (hE : ∀ a b, E a * E b = if a = b then E a else 0) (htr : ∀ a, (E a).trace = d a * d a)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (q : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hi : Mi *ᵥ d = (b / ρ) • di) (hU : Uᵀ *ᵥ di = dj) (hj : Mjᵀ *ᵥ dj = ρ • (q * d))
    (hΘ : ∀ a, (Θ * e a).trace = d a * ((Miᵀ * U * Mj)ᵀ *ᵥ d) a) (c : α → 𝕜) :
    (Θ * ∑ a, c a • e a).trace = b * ((∑ a, q a • E a) * ∑ a, c a • E a).trace := by
  have hN := multiplicity_reader_transpose Mi Mj U d di dj q hρ hi hU hj
  rw [trace_blocks_mul E d hE htr, Matrix.mul_sum, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, trace_smul, hΘ, hN, smul_eq_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

end Counts

end SymPlGH.Evaluation.Odd.Record
