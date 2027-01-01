module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RefineHelpers

/-!
# The refinement data of the conditioned marginals

See Lemma 12.7.

For a block with actual homogeneous density and a slot `i`, the projected marginals `m_ζ`
(`projMarg`) over the products of points `ζ` of the code of the block satisfy the hypotheses of the
refinement test (`RefinementData`, Marginal.lean), read through the complex embedding:

* positivity: the Gram form (`isGram_projMarg`);
* the Gram kernel `Tr(m_ζ m_ζ')` has one nonzero value: Lemma 15.21 on the code of two copies of the
  block, fed to `Tr(M ⊗ M)` (`gram_oneValue`);
* the traces `Tr m_ζ` have one nonzero value: Lemma 13.1 on `Tr ∘ M` (`trace_oneValue`);
* `m_ζ m_ζ = μ m_ζ` with one `μ` in the record field: Lemma 13.1 on the right multiplication by `M`
  (`proj_common`);
* `∑_ζ m_ζ = c 1`: the scalar marginal (`sum_projMarg_of_scalar`).

Here `M = marginalMap` is the controlled marginal map, a member of the collection, with
`M e_ζ = κ m_ζ` for one positive `κ` (equal traces of the points, `tr_eq_of_resolution`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
variable {m : Fin S.types → ℕ} {C : ActualCollection L S conj}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The complex embedding of the trace of a product is the trace of the embedded product. -/
theorem map_trace_mul_emb {n : ℕ} (A B : Matrix (Fin n) (Fin n) L.K) :
    L.complexEmbedding (∑ x, ∑ y, A x y * B y x) =
      (A.map L.complexEmbedding * B.map L.complexEmbedding).trace := by
  simp [Matrix.trace, Matrix.mul_apply, map_sum, map_mul]

/-- The complex embedding of a trace is the trace of the embedded matrix. -/
theorem map_diag_emb {n : ℕ} (A : Matrix (Fin n) (Fin n) L.K) :
    L.complexEmbedding (∑ x, A x x) = (A.map L.complexEmbedding).trace := by
  simp [Matrix.trace, map_sum]

section Block

variable {τ : Fin S.types → L.K} {w : List (Fin S.types)} {f : List ℕ → L.K}

/-- The scale `κ = N_ζ T_ζ` of the controlled marginal map. -/
theorem kappa_const (hτ : EqualTraces r τ) (i : Fin w.length) (ζ ζ' : CodeIdx m w) :
    codeNorm r w ζ * traceCoeff r w i ζ = codeNorm r w ζ' * traceCoeff r w i ζ' := by
  rw [codeNorm_const hτ w ζ ζ', traceCoeff_const hτ w i ζ ζ']

/-- The product of the code norm and the trace coefficient is positive. -/
theorem kappa_pos (hr : ∀ t, IsResolution C t (m t) (r t)) (i : Fin w.length) (ζ : CodeIdx m w) :
    0 < L.complexEmbedding (codeNorm r w ζ * traceCoeff r w i ζ) := by
  rw [map_mul]
  exact mul_pos (codeNorm_pos hr w ζ) (traceCoeff_pos hr w i ζ)

/-- **(Lemma 15.21) on the Gram kernel.** -/
theorem gram_oneValue (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ) (hf : HomogeneousOn w f)
    (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length) (ζ0 : CodeIdx m w) :
    ∃ c : L.K, ∀ ζ ζ', (∑ x, ∑ y, projMarg r conj w i f ζ x y * projMarg r conj w i f ζ' y x) ≠ 0 →
      (∑ x, ∑ y, projMarg r conj w i f ζ x y * projMarg r conj w i f ζ' y x) = c := by
  set M := marginalMap r conj (Doubling.densityOf w f conj) i
  set κ := codeNorm r w ζ0 * traceCoeff r w i ζ0
  set K := fun ζ ζ' => ∑ x, ∑ y, projMarg r conj w i f ζ x y * projMarg r conj w i f ζ' y x
  have hM : M ∈ C.actual w [w[i]] := marginalMap_mem hr hρ i
  set A : SiteTensor L S (w ++ w) [] :=
    mulM (B := WordSiteIdx S [w[i], w[i]]) (pairT L w[i]) (siteKron M M)
  have hA : A ∈ C.actual (w ++ w) [] := C.comp_mem _ _ (C.tensor_mem _ _ hM hM) (pairT_mem C _)
  set F : CodeIdx m (w ++ w) → L.K := fun ξ => κ * κ * K (codeSplit w w ξ).1 (codeSplit w w ξ).2
  have hκ : ∀ ζ, codeNorm r w ζ * traceCoeff r w i ζ = κ := fun ζ => kappa_const hτ i ζ ζ0
  have hF : ∀ ξ, A * codePt r (w ++ w) ξ = F ξ • (1 : SiteTensor L S [] []) := by
    intro ξ
    conv_lhs => rw [← codeJoin_split w w ξ, codePt_join]
    unfold A mulM
    rw [Matrix.mul_assoc]
    erw [siteKron_mul_siteKron, marginalMap_mul_codePt hr hf, marginalMap_mul_codePt hr hf, hκ, hκ,
      kron_smul_left, kron_smul_right, smul_smul, Matrix.mul_smul]
    have h := pairT_kron (L := L) (siteVec (projMarg r conj w i f (codeSplit w w ξ).1))
      (siteVec (projMarg r conj w i f (codeSplit w w ξ).2))
    unfold mulM at h
    erw [h, smul_smul]
    rfl
  have hpos : ∀ ξ, 0 ≤ L.complexEmbedding (F ξ) := by
    intro ξ
    simp only [F, K, map_mul]
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact (hκ ζ0 ▸ kappa_pos hr i ζ0).le
    · exact (hκ ζ0 ▸ kappa_pos hr i ζ0).le
    · rw [map_trace_mul_emb]
      exact IsGram.trace_mul_nonneg (isGram_projMarg hr w i f _) (isGram_projMarg hr w i f _)
  obtain ⟨c, hc⟩ := controlled_scalar hr hA hF hpos
  have hκ0 : κ ≠ 0 := fun h0 => by
    have := kappa_pos hr i ζ0
    rw [show codeNorm r w ζ0 * traceCoeff r w i ζ0 = κ from rfl, h0, map_zero] at this
    exact lt_irrefl _ this
  refine ⟨c / (codeNorm r w ζ0 * codeNorm r w ζ0) / (κ * κ), fun ζ ζ' hK => ?_⟩
  have h := hc (codeJoin w w ζ ζ')
  simp only [F, codeSplit_join, codeNorm_join, codeNorm_const hτ w ζ ζ0, codeNorm_const hτ w ζ' ζ0] at h
  have hN := codeNorm_ne_zero hr w ζ0
  have hFne : κ * κ * K ζ ζ' ≠ 0 := mul_ne_zero (mul_ne_zero hκ0 hκ0) hK
  have : codeNorm r w ζ0 * codeNorm r w ζ0 * (κ * κ * K ζ ζ') = c := by
    apply mul_right_cancel₀ hFne
    linear_combination h
  field_simp
  linear_combination this

/-- **(Lemma 15.21) on the traces.** -/
theorem trace_oneValue (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ) (hf : HomogeneousOn w f)
    (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length) (ζ0 : CodeIdx m w) :
    ∃ c : L.K, ∀ ζ, (∑ x, projMarg r conj w i f ζ x x) ≠ 0 → (∑ x, projMarg r conj w i f ζ x x) = c := by
  set M := marginalMap r conj (Doubling.densityOf w f conj) i
  set κ := codeNorm r w ζ0 * traceCoeff r w i ζ0
  have hM : M ∈ C.actual w [w[i]] := marginalMap_mem hr hρ i
  have hA : mulM (B := WordSiteIdx S [w[i]]) (siteTrace w[i]) M ∈ C.actual w [] :=
    C.comp_mem _ _ hM (C.trace_mem _)
  have hκ : ∀ ζ, codeNorm r w ζ * traceCoeff r w i ζ = κ := fun ζ => kappa_const hτ i ζ ζ0
  set F : CodeIdx m w → L.K := fun ζ => κ * ∑ x, projMarg r conj w i f ζ x x
  have hF : ∀ ζ, mulM (B := WordSiteIdx S [w[i]]) (siteTrace w[i]) M * codePt r w ζ =
      F ζ • (1 : SiteTensor L S [] []) := by
    intro ζ
    unfold mulM
    rw [Matrix.mul_assoc]
    erw [marginalMap_mul_codePt hr hf, hκ, Matrix.mul_smul, trace_vec, smul_smul]
    rfl
  have hpos : ∀ ζ, 0 ≤ L.complexEmbedding (F ζ) := by
    intro ζ
    simp only [F, map_mul]
    refine mul_nonneg (hκ ζ0 ▸ kappa_pos hr i ζ0).le ?_
    rw [map_diag_emb]
    obtain ⟨k, X, hX⟩ := isGram_projMarg hr w i f ζ
    rw [hX]
    exact trace_conjTranspose_mul_self_nonneg' X
  obtain ⟨c, hc⟩ := controlled_scalar hr hA hF hpos
  have hκ0 : κ ≠ 0 := fun h0 => by
    have := kappa_pos hr i ζ0
    rw [show codeNorm r w ζ0 * traceCoeff r w i ζ0 = κ from rfl, h0, map_zero] at this
    exact lt_irrefl _ this
  refine ⟨c / codeNorm r w ζ0 / κ, fun ζ hT => ?_⟩
  have h := hc ζ
  simp only [F, codeNorm_const hτ w ζ ζ0] at h
  have hN := codeNorm_ne_zero hr w ζ0
  have hFne : κ * ∑ x, projMarg r conj w i f ζ x x ≠ 0 := mul_ne_zero hκ0 hT
  have : codeNorm r w ζ0 * (κ * ∑ x, projMarg r conj w i f ζ x x) = c := by
    apply mul_right_cancel₀ hFne
    linear_combination h
  field_simp
  linear_combination this

/-- Right multiplication by a matrix of one site, as an operator on that site. -/
def Rmat' {t : Fin S.types} (A : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) : SiteTensor L S [t] [t] :=
  Matrix.of fun y x => (if y.1.1 = x.1.1 then 1 else 0) * A x.1.2 y.1.2

/-- The right action matrix reverses products. -/
theorem Rmat'_mul {t : Fin S.types} (A B : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    Rmat' A * Rmat' B = Rmat' (B * A) := by
  ext y x
  obtain ⟨⟨a, b⟩, u⟩ := y
  obtain ⟨⟨c, d⟩, u'⟩ := x
  cases u; cases u'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Rmat', Matrix.of_apply, Fintype.univ_unit, Finset.sum_singleton, Fintype.sum_prod_type,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    by_cases h : a = c
    · subst h; simp only [↓reduceIte, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    · simp [h]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- The right action matrix is linear in scalars. -/
theorem Rmat'_smul {t : Fin S.types} (c : L.K) (A : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    Rmat' (c • A) = c • Rmat' A := by
  ext y x
  simp only [Rmat', Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The right action matrix is injective. -/
theorem Rmat'_injective {t : Fin S.types} {A B : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K}
    (h : Rmat' (L := L) A = Rmat' B) : A = B := by
  ext d b
  have e := congrFun (congrFun h ((d, b), ())) ((d, d), ())
  simpa [Rmat'] using e

/-- The site value of the conditioned marginal is a scalar multiple of the right action of the
    projected marginal. -/
theorem siteValue_eq (hr : ∀ t, IsResolution C t (m t) (r t)) (hf : HomogeneousOn w f)
    (i : Fin w.length) (ζ : CodeIdx m w) :
    siteValue w[i] w (mulM (B := WordSiteIdx S [w[i], w[i]]) (siteMul w[i])
        (siteKron (1 : SiteTensor L S [w[i]] [w[i]]) (marginalMap r conj (Doubling.densityOf w f conj) i)))
      (codePt r w ζ) =
      (codeNorm r w ζ * traceCoeff r w i ζ) • Rmat' (projMarg r conj w i f ζ) := by
  unfold siteValue mulM
  rw [Matrix.mul_assoc]
  erw [siteKron_mul_siteKron, Matrix.one_mul, marginalMap_mul_codePt hr hf]
  ext y x
  obtain ⟨⟨a, b⟩, u⟩ := y
  obtain ⟨⟨c, d⟩, u'⟩ := x
  cases u; cases u'
  have h := rightMul_entry ((codeNorm r w ζ * traceCoeff r w i ζ) • siteVec (projMarg r conj w i f ζ))
    a b c d
  unfold mulM at h
  erw [h]
  simp only [Rmat', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ent, siteVec]
  ring

/-- The right action of the projected marginal has positive semidefinite complex image. -/
theorem isGram_Rmat' (hr : ∀ t, IsResolution C t (m t) (r t)) (i : Fin w.length) (ζ : CodeIdx m w) :
    IsGram ((Rmat' (projMarg r conj w i f ζ)).map L.complexEmbedding) := by
  set V : Fin (S.spin w[i]) → OthIdx w i → L.K :=
    fun s Y => ∑ a : SpinIdx S w, f (idxList a) * gCoeff r w i ζ a s Y
  refine IsGram.of_exists ⟨OthIdx w i × Fin (S.spin w[i]), inferInstance,
    Matrix.of fun p x => if p.2 = x.1.1 then L.complexEmbedding (V x.1.2 p.1) else 0, ?_⟩
  ext y x
  rw [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Rmat', Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y.1.1]
  · by_cases h : y.1.1 = x.1.1
    · simp only [h, ↓reduceIte, one_mul]
      rw [projMarg_gram hr w i f ζ, map_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp only [map_mul, C.conj_embedding, V]
      exact mul_comm _ _
    · simp [h]
  · intro a _ ha
    simp [ha]
  · simp

/-- **(Lemma 15.21) on right multiplication**: one scale `μ` with `m_ζ m_ζ = μ m_ζ`. -/
theorem proj_common (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ) (hf : HomogeneousOn w f)
    (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length) (ζ0 : CodeIdx m w) :
    ∃ μ : L.K, ∀ ζ, projMarg r conj w i f ζ * projMarg r conj w i f ζ = μ • projMarg r conj w i f ζ := by
  have hM := marginalMap_mem (conj := conj) hr hρ i
  have hA : mulM (B := WordSiteIdx S [w[i], w[i]]) (siteMul w[i])
      (siteKron (1 : SiteTensor L S [w[i]] [w[i]]) (marginalMap r conj (Doubling.densityOf w f conj) i)) ∈
        C.actual (w[i] :: w) [w[i]] :=
    C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [w[i]]) hM) (C.mul_mem _)
  have hpos : ∀ ζ, IsGram ((siteValue w[i] w (mulM (B := WordSiteIdx S [w[i], w[i]]) (siteMul w[i])
      (siteKron (1 : SiteTensor L S [w[i]] [w[i]]) (marginalMap r conj (Doubling.densityOf w f conj) i)))
      (codePt r w ζ) : Matrix _ _ L.K).map L.complexEmbedding) := by
    intro ζ
    rw [siteValue_eq hr hf i ζ, map_smul_emb]
    exact IsGram.smul_nonneg (isGram_Rmat' hr i ζ) (kappa_pos hr i ζ).le
  obtain ⟨c, hc⟩ := controlled_site hr hA hpos
  set κ := codeNorm r w ζ0 * traceCoeff r w i ζ0
  have hκ : ∀ ζ, codeNorm r w ζ * traceCoeff r w i ζ = κ := fun ζ => kappa_const hτ i ζ ζ0
  have hκ0 : κ ≠ 0 := fun h0 => by
    have := kappa_pos hr i ζ0
    rw [show codeNorm r w ζ0 * traceCoeff r w i ζ0 = κ from rfl, h0, map_zero] at this
    exact lt_irrefl _ this
  have hN := codeNorm_ne_zero hr w ζ0
  refine ⟨c / (codeNorm r w ζ0 * κ), fun ζ => ?_⟩
  have h := hc ζ
  rw [siteValue_eq hr hf i ζ, hκ, codeNorm_const hτ w ζ ζ0] at h
  have e : (κ • Rmat' (projMarg r conj w i f ζ)) * (κ • Rmat' (projMarg r conj w i f ζ)) =
      (κ * κ) • Rmat' (projMarg r conj w i f ζ * projMarg r conj w i f ζ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Rmat'_mul, smul_smul]
  rw [e, smul_smul, smul_smul, ← Rmat'_smul, ← Rmat'_smul] at h
  have h2 := Rmat'_injective h
  have hne : codeNorm r w ζ0 * (κ * κ) ≠ 0 := mul_ne_zero hN (mul_ne_zero hκ0 hκ0)
  calc projMarg r conj w i f ζ * projMarg r conj w i f ζ
      = (codeNorm r w ζ0 * (κ * κ))⁻¹ • ((codeNorm r w ζ0 * (κ * κ)) •
          (projMarg r conj w i f ζ * projMarg r conj w i f ζ)) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (codeNorm r w ζ0 * (κ * κ))⁻¹ • ((c * κ) • projMarg r conj w i f ζ) := by rw [h2]
    _ = (c / (codeNorm r w ζ0 * κ)) • projMarg r conj w i f ζ := by
        rw [smul_smul]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        field_simp

end Block

end Refine

end SymPlGH.Evaluation.Odd.Overlap
