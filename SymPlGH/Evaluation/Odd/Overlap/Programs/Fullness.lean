module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Refinement

/-!
# Fullness after conditioning

See Lemma 12.7.

* `refined_isResolution`: the distinct nonzero conditioned marginals, divided by their common scale,
  form a resolution of the site in the collection itself; its COPY tensor is a nonzero multiple of
  `(M ⊗ M) copyW M^*` for the controlled marginal map `M` (`spider_supports`).
* `eq_smul_of_count`: when that resolution has at most as many terms as the resolution `r`, each
  support is the point of `r` above it.
* `condMarginal_eq_smul`: with maximal resolutions, every conditioned one-site marginal is a
  multiple of the point at its slot.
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
variable {τ : Fin S.types → L.K} {w : List (Fin S.types)} {f : List ℕ → L.K}

/-- The parity operator of the empty word is the identity. -/
theorem parityOp_nil : parityOp (𝕜 := L.K) (S := S) [] = 1 := by
  ext a b
  simp [parityOp, wordParity, sgn]

/-- Scalar multiples of even vectors are even. -/
theorem evenVec_smul {X : List (Fin S.types)} {v : SiteTensor L S [] X} (hv : EvenVec v) (c : L.K) :
    EvenVec (c • v) := fun y hy => hv y (fun h0 => hy (by simp [h0]))

/-- The site vector of the identity matrix is the site unit. -/
theorem siteVec_one {t : Fin S.types} :
    siteVec (1 : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) = (siteUnit t : SiteTensor L S [] [t]) := by
  ext y o
  simp [siteVec, siteUnit, Matrix.one_apply]

/-- Summing over `Fin D.card` through the enumeration of `D` is summing over `D`. -/
theorem sum_equivFin {α β : Type} [AddCommMonoid β] (D : Finset α) (g : α → β) :
    ∑ j : Fin D.card, g (D.equivFin.symm j).1 = ∑ M ∈ D, g M :=
  (Equiv.sum_comp D.equivFin.symm (fun x => g x.1)).trans (Finset.sum_coe_sort D g)

section Supports

variable (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ)
    (hf : HomogeneousOn w f) (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length)
    (ζ0 : CodeIdx m w) {c : L.K} (hc : margMat conj w i f = c • 1) (hc0 : c ≠ 0)
    {μ : L.K} (hμpos : 0 < L.complexEmbedding μ)
    (hμ : ∀ ζ, projMarg r conj w i f ζ * projMarg r conj w i f ζ = μ • projMarg r conj w i f ζ)

include hr hτ hf hρ ζ0 hc hc0 hμpos hμ

/-- **The COPY tensor of the refinement is actual** (Lemma 12.7). -/
theorem spider_supports :
    ∃ K : L.K, K ≠ 0 ∧ K • ∑ M ∈ supports r conj w i f, copyOf conj (siteVec (μ⁻¹ • M)) ∈
      C.actual [w[i]] [w[i], w[i]] := by
  classical
  set Mm := marginalMap r conj (Doubling.densityOf w f conj) i
  have hM : Mm ∈ C.actual w [w[i]] := marginalMap_mem hr hρ i
  set κ := codeNorm r w ζ0 * traceCoeff r w i ζ0
  have hκ : ∀ ζ, codeNorm r w ζ * traceCoeff r w i ζ = κ := fun ζ => kappa_const hτ i ζ ζ0
  have hκpos : 0 < L.complexEmbedding κ := kappa_pos hr i ζ0
  have hκ0 : κ ≠ 0 := fun h0 => by rw [h0, map_zero] at hκpos; exact lt_irrefl _ hκpos
  have hμ0 : μ ≠ 0 := mu_ne_zero hμpos
  have hδ : mulM (B := WordSiteIdx S (w ++ w)) (siteKron Mm Mm)
      (mulM (B := WordSiteIdx S w) (copyW r conj w) (siteAdj conj Mm)) ∈ C.actual [w[i]] [w[i], w[i]] :=
    C.comp_mem _ _ (C.comp_mem _ _ (C.adj_mem _ hM) (copyW_mem hr w)) (C.tensor_mem _ _ hM hM)
  rw [marginal_copy_eq] at hδ
  have hterm : ∀ ζ, copyOf conj (Mm * codePt r w ζ) =
      (κ * κ * κ * (μ * μ * μ)) • copyOf conj (siteVec (μ⁻¹ • projMarg r conj w i f ζ)) := by
    intro ζ
    rw [marginalMap_mul_codePt hr hf, hκ, copyOf_smul, conj_eq_of_pos C hκpos,
      show projMarg r conj w i f ζ = μ • (μ⁻¹ • projMarg r conj w i f ζ) by rw [smul_smul,
        mul_inv_cancel₀ hμ0, one_smul],
      siteVec_smul, copyOf_smul, conj_eq_of_pos C hμpos, smul_smul, smul_inv_smul₀ hμ0]
  simp_rw [hterm] at hδ
  rw [← Finset.smul_sum] at hδ
  -- the sum over the tuples is a multiple of the sum over the distinct supports
  set F := Finset.univ.filter fun ζ : CodeIdx m w => projMarg r conj w i f ζ ≠ 0
  have hsumF : ∑ ζ : CodeIdx m w, copyOf conj (siteVec (μ⁻¹ • projMarg r conj w i f ζ)) =
      ∑ ζ ∈ F, copyOf conj (siteVec (μ⁻¹ • projMarg r conj w i f ζ)) := by
    rw [Finset.sum_filter_of_ne]
    intro ζ _ hne h0
    apply hne
    rw [h0, smul_zero, siteVec_zero, copyOf_zero]
  let R := refinementData_projMarg hr hτ hf hρ i ζ0 hc hc0
  have hsq : ∀ z, (projMarg r conj w i f z).map L.complexEmbedding ≠ 0 →
      (projMarg r conj w i f z).map L.complexEmbedding * (projMarg r conj w i f z).map L.complexEmbedding =
        L.complexEmbedding μ • (projMarg r conj w i f z).map L.complexEmbedding := fun z _ => by
    rw [← mapF_mul, hμ z, mapF_smul]
  have hcard : ∀ M ∈ supports r conj w i f,
      (((F.filter fun ζ => projMarg r conj w i f ζ = M).card : ℕ) : L.K) = c / μ := by
    intro M hM'
    obtain ⟨ζ1, hζ1, rfl⟩ := (mem_supports i).mp hM'
    have hz : (projMarg r conj w i f ζ1).map L.complexEmbedding ≠ 0 :=
      fun h => hζ1 (mapF_injective (by simpa using h))
    have hm := R.multiplicity_mul_scale hsq hz
    have hset : (F.filter fun ζ => projMarg r conj w i f ζ = projMarg r conj w i f ζ1) =
        Finset.univ.filter fun ζ => (projMarg r conj w i f ζ).map L.complexEmbedding =
          (projMarg r conj w i f ζ1).map L.complexEmbedding := by
      ext ζ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; rw [h]
      · intro h
        have h' := mapF_injective h
        exact ⟨fun h0 => hζ1 (h'.symm.trans h0), h'⟩
    rw [hset]
    apply L.complexEmbedding.injective
    rw [map_div₀, map_natCast]
    have hμc : L.complexEmbedding μ ≠ 0 := ne_of_gt hμpos
    rw [eq_div_iff hμc]
    exact hm
  rw [hsumF, Finset.sum_comp (fun A => copyOf conj (siteVec (μ⁻¹ • A))) (projMarg r conj w i f)] at hδ
  have himg : F.image (projMarg r conj w i f) = supports r conj w i f := rfl
  rw [himg] at hδ
  rw [Finset.sum_congr rfl fun M hM' => by rw [← Nat.cast_smul_eq_nsmul L.K, hcard M hM'],
    ← Finset.smul_sum, smul_smul] at hδ
  refine ⟨κ * κ * κ * (μ * μ * μ) * (c / μ), ?_, hδ⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hκ0) hκ0)
    (mul_ne_zero (mul_ne_zero hμ0 hμ0) hμ0)) (div_ne_zero hc0 hμ0)

/-- **The refinement is a resolution of the site** in the collection itself. -/
theorem refined_isResolution :
    IsResolution C w[i] (supports r conj w i f).card
      (fun j => siteVec (μ⁻¹ • ((supports r conj w i f).equivFin.symm j).1)) := by
  classical
  set D := supports r conj w i f
  set e := D.equivFin.symm
  have hμ0 : μ ≠ 0 := mu_ne_zero hμpos
  have hmem : ∀ j, ∃ ζ, projMarg r conj w i f ζ ≠ 0 ∧ projMarg r conj w i f ζ = (e j).1 :=
    fun j => (mem_supports i).mp (e j).2
  have hsqD : ∀ j, (e j).1 * (e j).1 = μ • (e j).1 := fun j => by
    obtain ⟨ζ, _, h⟩ := hmem j
    rw [← h, hμ ζ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h0
    obtain ⟨ζ, hζ, h⟩ := hmem j
    apply hζ
    rw [h]
    have := siteVec_injective (h0.trans siteVec_zero.symm)
    rcases smul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (inv_ne_zero hμ0)
    · exact h1
  · intro j
    rw [siteMul_siteVec, smul_mul_smul_comm, hsqD, smul_smul, mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
  · intro j j' hjj
    rw [siteMul_siteVec, smul_mul_smul_comm,
      supports_orth hr hτ hf hρ i ζ0 hc hc0 (e j).2 (e j').2
        (fun h => hjj (e.injective (Subtype.ext h))), smul_zero, siteVec_zero]
  · rw [← siteVec_sum, ← Finset.smul_sum]
    have hs : ∑ j, (e j).1 = ∑ M ∈ D, M := sum_equivFin D (fun M => M)
    rw [hs, sum_supports hr hτ hf hρ i ζ0 hc hc0 hμpos hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      siteVec_one]
  · intro j a b
    obtain ⟨ζ, _, h⟩ := hmem j
    change μ⁻¹ * (e j).1 a b = conj (μ⁻¹ * (e j).1 b a)
    rw [map_mul, map_inv₀, conj_eq_of_pos C hμpos, ← h]
    congr 1
    apply L.complexEmbedding.injective
    rw [C.conj_embedding]
    have hH := (isGram_projMarg hr w i f ζ (conj := conj)).isHermitian
    have := congrFun (congrFun hH a) b
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at this
    rw [← this]
    rfl
  · intro j
    obtain ⟨ζ, _, h⟩ := hmem j
    have hv : EvenVec (siteVec (L := L) (t := w[i]) (μ⁻¹ • (e j).1)) := by
      have hκpos : 0 < L.complexEmbedding (codeNorm r w ζ * traceCoeff r w i ζ) := kappa_pos hr i ζ
      have hκ0 : codeNorm r w ζ * traceCoeff r w i ζ ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hκpos; exact lt_irrefl _ hκpos
      have he := evenVec_member (marginalMap_mem hr hρ i) (codePt_even hr w ζ)
      rw [marginalMap_mul_codePt hr hf] at he
      have he2 := evenVec_smul he (μ⁻¹ * (codeNorm r w ζ * traceCoeff r w i ζ)⁻¹)
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hκ0, mul_one, ← siteVec_smul, h] at he2
      exact he2
    exact (congrArg (fun P : Matrix (WordSiteIdx S []) (WordSiteIdx S []) L.K =>
      (siteVec (L := L) (t := w[i]) (μ⁻¹ • (e j).1) : Matrix _ _ L.K) * P) parityOp_nil).trans
        ((Matrix.mul_one _).trans ((evenVec_iff _).mp hv).symm)
  · obtain ⟨K, hK, hmemK⟩ := spider_supports hr hτ hf hρ i ζ0 hc hc0 hμpos hμ
    refine ⟨K, hK, ?_⟩
    have hs := sum_equivFin D (fun M => copyOf conj (siteVec (L := L) (t := w[i]) (μ⁻¹ • M)))
    unfold copyOf at hs hmemK
    rw [hs]
    exact hmemK

end Supports

end Refine

end SymPlGH.Evaluation.Odd.Overlap
