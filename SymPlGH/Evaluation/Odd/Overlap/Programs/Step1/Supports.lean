module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Level

/-!
# The supports of the one-site marginals

See Section 15.

* `exists_support`: the one-site marginal `M` of an actual density is `λ q` for a self-adjoint
  idempotent `q` with `q M = M` that is a member (zero admitted).
* `exists_descent`: a member `q` of the corner collection that is a self-adjoint idempotent of the
  corner `c` is, read in the base site, `V_c q V_c^*`, one of the actual projections of the base site
  read in the corner field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

section Support

variable {E : ExactFieldPresentation} {S : SiteAlphabet} {σ : E.K →+* E.K}

/-- The one-site block marginals are self-adjoint. -/
theorem marginal_herm (D : ActualCollection E S σ) (χs : SpinorList E S) (n : Fin χs.size)
    (j : Fin (χs.sites n).length) (a b : Fin (S.spin (χs.sites n)[j])) :
    blockMarginal χs σ n j (S.spin (χs.sites n)[j]) a b =
      σ (blockMarginal χs σ n j (S.spin (χs.sites n)[j]) b a) := by
  have hG := (isGram_marginal D χs n j).isHermitian
  apply E.complexEmbedding.injective
  rw [D.conj_embedding]
  have := congrFun (congrFun hG a) b
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at this
  exact this.symm

/-- A self-adjoint matrix with `M² = λ M` has a self-adjoint support projection, a multiple of `M`. -/
theorem support_of_matrix {k : ℕ} (M : Matrix (Fin k) (Fin k) E.K)
    (herm : ∀ a b, M a b = σ (M b a)) (lam : E.K) (hlam : M * M = lam • M) (hpos : M * M = 0 → M = 0) :
    ∃ q : Matrix (Fin k) (Fin k) E.K, q * M = M ∧ q * q = q ∧ (∀ a b, q a b = σ (q b a)) ∧
      (q = 0 ∨ ∃ c : E.K, c ≠ 0 ∧ q = c • M) ∧ ∃ lam' : E.K, M = lam' • q := by
  by_cases hM : M = 0
  · refine ⟨0, by rw [hM, Matrix.zero_mul], Matrix.zero_mul _, fun a b => by simp, Or.inl rfl, 1, ?_⟩
    rw [hM, smul_zero]
  · have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hlam
      exact hM (hpos hlam)
    obtain ⟨a0, b0, hab⟩ : ∃ a b, M a b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM (Matrix.ext hall)
    have hreal : σ lam = lam := by
      have e1 := congrFun (congrFun hlam a0) b0
      have e2 := congrFun (congrFun hlam b0) a0
      have hMM : (M * M) a0 b0 = σ ((M * M) b0 a0) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← herm, ← herm, mul_comm]
      rw [hMM, e2] at e1
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul] at e1
      rw [← herm] at e1
      exact mul_right_cancel₀ hab e1.symm.symm
    refine ⟨lam⁻¹ • M, ?_, ?_, ?_, Or.inr ⟨lam⁻¹, inv_ne_zero hlam0, rfl⟩, lam, ?_⟩
    · rw [Matrix.smul_mul, hlam, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hlam, smul_smul, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      field_simp
    · intro a b
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hreal]
      rw [← herm]
    · rw [smul_smul, mul_inv_cancel₀ hlam0, one_smul]

/-- **The support of a one-site marginal.** -/
theorem exists_support (D : ActualCollection E S σ) (χs : SpinorList E S) (h : D.SpinorsActual χs)
    (n : Fin χs.size) (j : Fin (χs.sites n).length) :
    ∃ q : Matrix (Fin (S.spin (χs.sites n)[j])) (Fin (S.spin (χs.sites n)[j])) E.K,
      q * blockMarginal χs σ n j (S.spin (χs.sites n)[j]) = blockMarginal χs σ n j (S.spin (χs.sites n)[j]) ∧
      q * q = q ∧ (∀ a b, q a b = σ (q b a)) ∧
      siteVec q ∈ (ActualCollection.withZero D).actual [] [(χs.sites n)[j]] ∧
      ∃ lam : E.K, blockMarginal χs σ n j (S.spin (χs.sites n)[j]) = lam • q := by
  obtain ⟨lam, hlam⟩ := marginal_mul_self D χs h n j
  have hpos : blockMarginal χs σ n j (S.spin (χs.sites n)[j]) * blockMarginal χs σ n j (S.spin (χs.sites n)[j]) = 0 →
      blockMarginal χs σ n j (S.spin (χs.sites n)[j]) = 0 := by
    intro h0
    have hH := (isGram_marginal D χs n j).isHermitian
    have h2 : ((blockMarginal χs σ n j (S.spin (χs.sites n)[j])).map E.complexEmbedding)ᴴ *
        (blockMarginal χs σ n j (S.spin (χs.sites n)[j])).map E.complexEmbedding = 0 := by
      rw [hH.eq, ← Matrix.map_mul, h0]
      simp
    have h3 := Matrix.conjTranspose_mul_self_eq_zero.mp h2
    ext a b
    have := congrFun (congrFun h3 a) b
    simpa using this
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := support_of_matrix _ (marginal_herm D χs n j) lam hlam hpos
  refine ⟨q, h1, h2, h3, ?_, h5⟩
  rcases h4 with rfl | ⟨c, hc, rfl⟩
  · right; ext y u; simp [siteVec]
  · have hv := (ActualCollection.withZero D).smul_mem _ _ hc (marginalVec_mem D χs h n j)
    convert hv using 1
    ext y u
    simp [siteVec]

end Support

end Step1

end SymPlGH.Evaluation.Odd.Overlap
