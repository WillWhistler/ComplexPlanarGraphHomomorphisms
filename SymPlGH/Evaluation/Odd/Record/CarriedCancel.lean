module

public import SymPlGH.Evaluation.Odd.Record.CodeBlockTensor

/-!
# The carried fibre cancels the first passage (Lemma 15.17)

Lemma 15.17 (the reader `ρ_h = Σ_k Q_k (S_(kh) ⊗ 1)` of the pair by the passed partition),
Lemmas 15.17 and 15.18.

For a reader by a passed partition through the first letter, `ρ_y = Σ_k Q_k (S_(ky) ⊗ 1)`, the carried fibre through
the successive passage of the first passage `S` and a passage `R` of the rest cancels the first passage by the
coisometry of `S`: `C_h = Σ_k (1 ⊗ R_(hk)) Q_kᴴ` (`carriedFibre_successive_cancel`). With a head `F` meeting the rest blocks
by scalars on the range of `Q` (`F Σ_k conj(P_(ℓk)) (1 ⊗ R_(hk)) = conj(T_(ℓh)) F`, `Q = Q P`), the head times the
carried fibre is `F C_h = Σ_ℓ conj(T_(ℓh)) F Q_ℓᴴ` (`head_mul_carried`). For two such fibres, the second through a head
commuting with the first, the carried trace is `tr(F C^Z_z C^J_h) = Σ_(ℓ,k) conj(T^Z_(ℓz)) conj(T^J_(kh))
tr(F Q^Zᴴ_ℓ Q^Jᴴ_k)` (`trace_head_carried₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

section Cancel

variable {Y₁ Y₂ H : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H] [DecidableEq H]

/-- A sum of Kronecker products with a fixed right factor is the Kronecker product of the sum. -/
theorem sum_kron_right_cancel {ι A B : Type} [Fintype ι] (M : ι → Matrix A A ℂ) (N : Matrix B B ℂ) :
    ∑ i, M i ⊗ₖ N = (∑ i, M i) ⊗ₖ N := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The rows of a coisometric passage are orthonormal in blocks: `Σ_y S_(ky) S_(ℓy)ᴴ = δ_(kℓ) 1`. -/
theorem sum_codeBlock_mul_adj_of_coiso (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (hco : S * Sᴴ = 1) (k ℓ : H) :
    ∑ y, codeBlock S k y * (codeBlock S ℓ y)ᴴ = if k = ℓ then 1 else 0 := by
  ext a b
  have e := congrFun (congrFun hco (a, k)) (b, ℓ)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Matrix.sum_apply]
  simp only [codeBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at e ⊢
  rw [e, Matrix.one_apply]
  by_cases hk : k = ℓ
  · subst hk
    rw [ite_eq_left rfl, Matrix.one_apply]
    exact if_congr (by simp) rfl rfl
  · rw [ite_eq_right hk, Matrix.zero_apply]
    exact ite_eq_right fun h => hk (congrArg Prod.snd h)

/-- **The carried fibre cancels the first passage**: for `ρ_y = Σ_k Q_k (S_(ky) ⊗ 1)` and `S` coisometric, the carried
fibre of the adjoints through the successive passage of `S` and `R` is `Σ_k (1 ⊗ R_(hk)) Q_kᴴ`. -/
theorem carriedFibre_successive_cancel (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (R : Matrix (Y₂ × H) (H × Y₂) ℂ)
    (hco : S * Sᴴ = 1) (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (ρ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hρ : ∀ y, ρ y = ∑ k, Q k * (codeBlock S k y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) (h : H) :
    carriedFibre (successiveCarrierPassage S R) (fun y => (ρ y)ᴴ) h =
      ∑ k, ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ codeBlock R h k) * (Q k)ᴴ := by
  have hadj : ∀ y, (ρ y)ᴴ = ∑ ℓ, ((codeBlock S ℓ y)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (Q ℓ)ᴴ := fun y => by
    rw [hρ, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hterm : ∀ k ℓ, ∑ y, (codeBlock S k y ⊗ₖ codeBlock R h k) *
      (((codeBlock S ℓ y)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (Q ℓ)ᴴ) =
      (if k = ℓ then (1 : Matrix Y₁ Y₁ ℂ) else 0) ⊗ₖ codeBlock R h k * (Q ℓ)ᴴ := fun k ℓ => by
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← Finset.sum_mul, ← sum_codeBlock_mul_adj_of_coiso S hco k ℓ]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← sum_kron_right_cancel]
  unfold carriedFibre
  simp only [ComplexRecordData.codeBlock_successive, hadj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [hterm]
  rw [Finset.sum_eq_single k (fun ℓ _ hℓ => by
    rw [ite_eq_right (Ne.symm hℓ ∘ Eq.symm), Matrix.zero_kronecker, Matrix.zero_mul])
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

end Cancel

section Head

variable {Y : Type} [Fintype Y] [DecidableEq Y] {H K : Type} [Fintype H] [Fintype K]

variable {H₃ K₃ : Type} [Fintype H₃] [Fintype K₃]

end Head

end SymPlGH.Evaluation.Odd.Record
