module

public import SymPlGH.Evaluation.Odd.Record.SortedCopyMul

/-!
# The merged family of projections is a projection (Section 15)

Lemma 15.17 (the merges have orthogonal ranges), Lemma 15.17.

* `mergedSum_proj`: for isometries `m c` with orthogonal ranges and self-adjoint idempotents `A c`, the merged sum
  `Σ m_c A_c m_cᴴ` is a self-adjoint idempotent;
* `one_kron_cancel`, `kron_one_cancel`: `1 ⊗ X` and `X ⊗ 1` determine `X` over a nonempty factor;
* `sortedMerged_proj`: **the matrix `Dm` presenting the merged family of the projections at the pairs outside `P`
  as `1 ⊗ (Dm ⊗ 1)` is a self-adjoint idempotent** (the premises `hDs`, `hDD` of the rule).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

section Generic

variable {ι K X : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]

/-- **The merged sum of projections over isometries with orthogonal ranges is a projection.** -/
theorem mergedSum_proj (m : ι → Matrix K X ℂ) (horth : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0)
    (A : ι → Matrix X X ℂ) (hA : ∀ c, (A c)ᴴ = A c) (hAA : ∀ c, A c * A c = A c) :
    (∑ c, m c * A c * (m c)ᴴ)ᴴ = ∑ c, m c * A c * (m c)ᴴ ∧
      (∑ c, m c * A c * (m c)ᴴ) * (∑ c, m c * A c * (m c)ᴴ) = ∑ c, m c * A c * (m c)ᴴ := by
  constructor
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA, Matrix.mul_assoc]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · have e : m c * A c * (m c)ᴴ * (m c * A c * (m c)ᴴ) = m c * (A c * ((m c)ᴴ * m c) * A c) * (m c)ᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e, horth, ite_eq_left rfl, Matrix.mul_one, hAA]
    · intro c' _ hc'
      have e : m c * A c * (m c)ᴴ * (m c' * A c' * (m c')ᴴ) =
          m c * A c * ((m c)ᴴ * m c') * A c' * (m c')ᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e, horth, ite_eq_right (Ne.symm hc'), Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    · intro h
      exact absurd (Finset.mem_univ c) h

/-- `1 ⊗ X` determines `X` over a nonempty factor. -/
theorem one_kron_cancel {Z A B : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] {M N : Matrix A B ℂ}
    (h : (1 : Matrix Z Z ℂ) ⊗ₖ M = (1 : Matrix Z Z ℂ) ⊗ₖ N) : M = N := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  ext a b
  have := congrFun (congrFun h (z, a)) (z, b)
  simpa [Matrix.kroneckerMap_apply] using this

/-- `X ⊗ 1` determines `X` over a nonempty factor. -/
theorem kron_one_cancel {Z A B : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] {M N : Matrix A B ℂ}
    (h : M ⊗ₖ (1 : Matrix Z Z ℂ) = N ⊗ₖ (1 : Matrix Z Z ℂ)) : M = N := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  ext a b
  have := congrFun (congrFun h (a, z)) (b, z)
  simpa [Matrix.kroneckerMap_apply] using this

end Generic

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **The matrix presenting the merged family of projections at the pairs outside `P` is a projection.** -/
theorem sortedMerged_proj [Nonempty (Fin O.k)] [Nonempty Y]
    (A : (J → PositionPair F O) → Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ)
    (hA : ∀ c, (A c)ᴴ = A c) (hAA : ∀ c, A c * A c = A c) (cB : {a // P a} → PositionPair F O)
    (Dm : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)
    (hD : ∑ cD, sortedTailMerge F O P W Y cD * A (sortedJoin F O P cB cD) * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ))) :
    Dmᴴ = Dm ∧ Dm * Dm = Dm := by
  obtain ⟨h1, h2⟩ := mergedSum_proj (fun cD => sortedTailMerge F O P W Y cD) (sortedTailMerge_adjoint_mul F O P)
    (fun cD => A (sortedJoin F O P cB cD)) (fun cD => hA _) (fun cD => hAA _)
  rw [hD] at h1 h2
  constructor
  · rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, conjTranspose_one] at h1
    exact kron_one_cancel (Z := Y) (one_kron_cancel (Z := Fin O.k) h1)
  · rw [← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul] at h2
    exact kron_one_cancel (Z := Y) (one_kron_cancel (Z := Fin O.k) h2)

end SymPlGH.Evaluation.Odd.Codes
