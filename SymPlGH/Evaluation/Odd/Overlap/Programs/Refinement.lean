module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RefineData

/-!
# The refinement of a resolution by the conditioned marginals

See Lemma 12.7.

With a nonzero scalar marginal `c`, the projected marginals `m_ζ` of a block at the slot `i`:

* form refinement data (`refinementData_projMarg`), with one scale `μ` in the record field,
  `μ ≠ 0` and `conj μ = μ` (`scale_facts`);
* their distinct nonzero values `M` give the projections `p_M = μ⁻¹ M`, a resolution of the site
  (`refinedResolution`). Its COPY tensor is, up to a nonzero scalar, `(M ⊗ M) copyW M^*` for the
  controlled marginal map `M`, a member of the collection itself. Each value occurs equally often,
  so the sum over the tuples is a multiple of the sum over the distinct values.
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

section MapFin

variable {n : ℕ}

/-- The complex embedding of matrices is multiplicative. -/
theorem mapF_mul (A B : Matrix (Fin n) (Fin n) L.K) :
    (A * B).map L.complexEmbedding = A.map L.complexEmbedding * B.map L.complexEmbedding :=
  Matrix.map_mul

/-- The complex embedding of `c • A` is the embedding of `c` times the embedding of `A`. -/
theorem mapF_smul (c : L.K) (A : Matrix (Fin n) (Fin n) L.K) :
    (c • A).map L.complexEmbedding = L.complexEmbedding c • A.map L.complexEmbedding := by
  ext; simp

/-- The complex image of the identity is the identity. -/
theorem mapF_one : (1 : Matrix (Fin n) (Fin n) L.K).map L.complexEmbedding = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The complex embedding of matrices is additive over finite sums. -/
theorem mapF_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) L.K) :
    (∑ x ∈ s, A x).map L.complexEmbedding = ∑ x ∈ s, (A x).map L.complexEmbedding := by
  ext; simp [Matrix.sum_apply]

/-- The complex embedding of matrices is injective. -/
theorem mapF_injective :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) L.K => A.map L.complexEmbedding) :=
  Matrix.map_injective L.complexEmbedding.injective

end MapFin

/-- **The refinement data of the projected marginals** (Lemma 12.7). -/
def refinementData_projMarg (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ)
    (hf : HomogeneousOn w f) (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length)
    (ζ0 : CodeIdx m w) {c : L.K} (hc : margMat conj w i f = c • 1) (hc0 : c ≠ 0) :
    RefinementData (fun ζ => (projMarg r conj w i f ζ).map L.complexEmbedding) where
  pos ζ := isGram_projMarg hr w i f ζ
  gram := by
    obtain ⟨c', hc'⟩ := gram_oneValue hr hτ hf hρ i ζ0
    refine ⟨L.complexEmbedding c', fun z z' hne => ?_⟩
    simp only at hne ⊢
    rw [← map_trace_mul_emb] at hne ⊢
    rw [hc' z z' fun h0 => hne (by rw [h0, map_zero])]
  trace := by
    obtain ⟨c', hc'⟩ := trace_oneValue hr hτ hf hρ i ζ0
    refine ⟨L.complexEmbedding c', fun z hne => ?_⟩
    rw [← map_diag_emb] at hne ⊢
    rw [hc' z fun h0 => hne (by rw [h0, map_zero])]
  proj ζ := by
    obtain ⟨μ, hμ⟩ := proj_common hr hτ hf hρ i ζ0
    exact ⟨L.complexEmbedding μ, by rw [← mapF_mul, hμ ζ, mapF_smul]⟩
  scalar := L.complexEmbedding c
  scalar_ne h := hc0 (L.complexEmbedding.injective (by rw [h, map_zero]))
  sum := by
    rw [← mapF_sum, sum_projMarg_of_scalar hr w i f hc, mapF_smul, mapF_one]

/-- If `x T = T₂` with `T, T₂` positive, then `x` is positive. -/
theorem pos_of_mul_eq {x T T2 : ℂ} (hT : 0 < T) (hT2 : 0 < T2) (h : x * T = T2) : 0 < x := by
  obtain ⟨hTr, hTi⟩ := Complex.pos_iff.mp hT
  obtain ⟨hT2r, hT2i⟩ := Complex.pos_iff.mp hT2
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, ← hTi] at hre him
  have hxi : x.im = 0 := by
    have : x.im * T.re = 0 := by rw [← hT2i] at him; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · linarith
  rw [hxi] at hre
  refine Complex.pos_iff.mpr ⟨?_, hxi.symm⟩
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **The common scale** `μ`: `m_ζ m_ζ = μ m_ζ`, `μ ≠ 0`, with positive complex image. -/
theorem scale_facts (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ)
    (hf : HomogeneousOn w f) (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length)
    (ζ0 : CodeIdx m w) {c : L.K} (hc : margMat conj w i f = c • 1) (hc0 : c ≠ 0)
    [Nonempty (Fin (S.spin w[i]))] :
    ∃ μ : L.K, 0 < L.complexEmbedding μ ∧
      ∀ ζ, projMarg r conj w i f ζ * projMarg r conj w i f ζ = μ • projMarg r conj w i f ζ := by
  obtain ⟨μ, hμ⟩ := proj_common hr hτ hf hρ i ζ0
  refine ⟨μ, ?_, hμ⟩
  set R := refinementData_projMarg hr hτ hf hρ i ζ0 hc hc0
  -- some marginal is nonzero
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (projMarg r conj w i f ζ).map L.complexEmbedding ≠ 0 := by
    by_contra hall
    push Not at hall
    apply R.scalar_ne
    have hs := R.sum
    simp only [hall, Finset.sum_const_zero] at hs
    have := congrFun (congrFun hs (Classical.arbitrary _)) (Classical.arbitrary _)
    simpa using this.symm
  have hg := isGram_projMarg hr w i f ζ (conj := conj)
  have e : (projMarg r conj w i f ζ).map L.complexEmbedding * (projMarg r conj w i f ζ).map L.complexEmbedding =
      L.complexEmbedding μ • (projMarg r conj w i f ζ).map L.complexEmbedding := by
    rw [← mapF_mul, hμ ζ, mapF_smul]
  have ht := congrArg Matrix.trace e
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  have hT : 0 < ((projMarg r conj w i f ζ).map L.complexEmbedding).trace := by
    refine lt_of_le_of_ne ?_ (Ne.symm (hg.trace_ne_zero hζ))
    obtain ⟨k, X, hX⟩ := hg
    rw [hX]
    exact trace_conjTranspose_mul_self_nonneg' X
  have hT2 : 0 < ((projMarg r conj w i f ζ).map L.complexEmbedding *
      (projMarg r conj w i f ζ).map L.complexEmbedding).trace :=
    lt_of_le_of_ne (hg.trace_mul_nonneg hg) (Ne.symm (hg.trace_mul_self_ne_zero hζ))
  exact pos_of_mul_eq hT hT2 ht.symm

/-! ### The distinct supports -/

open Classical in
/-- The distinct nonzero projected marginals. -/
def supports (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (conj : L.K →+* L.K)
    (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K) :
    Finset (Matrix (Fin (S.spin w[i])) (Fin (S.spin w[i])) L.K) :=
  (Finset.univ.filter fun ζ : CodeIdx m w => projMarg r conj w i f ζ ≠ 0).image (projMarg r conj w i f)

/-- The COPY tensor of a vector of one site: `(v ⊗ v) v^*`. -/
def copyOf (conj : L.K →+* L.K) {t : Fin S.types} (v : SiteTensor L S [] [t]) : SiteTensor L S [t] [t, t] :=
  mulT (B := Unit) (siteKron v v) (siteAdj conj v)

/-- The copy of `c • v` is `c * c * conj c` times the copy of `v`. -/
theorem copyOf_smul {t : Fin S.types} (c : L.K) (v : SiteTensor L S [] [t]) :
    copyOf conj (c • v) = (c * c * conj c) • copyOf conj v := by
  unfold copyOf mulT
  have h1 : siteKron (c • v) (c • v) = (c * c) • siteKron v v := by
    rw [kron_smul_left, kron_smul_right, smul_smul]
  rw [h1, siteAdj_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ring

/-- The site vector of zero is zero. -/
theorem siteVec_zero {t : Fin S.types} : siteVec (0 : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) =
    (0 : SiteTensor L S [] [t]) := by
  ext; rfl

/-- The site vector is additive over finite sums. -/
theorem siteVec_sum {t : Fin S.types} {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    siteVec (∑ x ∈ s, A x) = ∑ x ∈ s, siteVec (L := L) (A x) := by
  ext y o
  simp [siteVec, Matrix.sum_apply]

/-- The copy of zero is zero. -/
theorem copyOf_zero {t : Fin S.types} : copyOf conj (0 : SiteTensor L S [] [t]) = 0 := by
  unfold copyOf mulT
  ext y x
  simp [siteKron, siteAdj, Matrix.mul_apply]

/-- **The COPY of the controlled marginal map**: `(M ⊗ M) copyW M^* = ∑_ζ (M e_ζ ⊗ M e_ζ)(M e_ζ)^*`. -/
theorem marginal_copy_eq (i : Fin w.length)
    (Mm : SiteTensor L S w [w[i]]) :
    mulM (B := WordSiteIdx S (w ++ w)) (siteKron Mm Mm)
        (mulM (B := WordSiteIdx S w) (copyW r conj w) (siteAdj conj Mm)) =
      ∑ ζ : CodeIdx m w, copyOf conj (Mm * codePt r w ζ) := by
  unfold mulM copyW
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  unfold copyOf mulT
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (siteKron Mm Mm)]
  erw [siteKron_mul_siteKron, ← siteAdj_mul]

section Supports

variable (hr : ∀ t, IsResolution C t (m t) (r t)) (hτ : EqualTraces r τ)
    (hf : HomogeneousOn w f) (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length)
    (ζ0 : CodeIdx m w) {c : L.K} (hc : margMat conj w i f = c • 1) (hc0 : c ≠ 0)
    [Nonempty (Fin (S.spin w[i]))] {μ : L.K} (hμpos : 0 < L.complexEmbedding μ)
    (hμ : ∀ ζ, projMarg r conj w i f ζ * projMarg r conj w i f ζ = μ • projMarg r conj w i f ζ)

include hμpos in
omit [Nonempty (Fin (S.spin w[i]))] in
/-- The refinement scalar `μ` is nonzero. -/
theorem mu_ne_zero : μ ≠ 0 := fun h0 => by
  rw [h0, map_zero] at hμpos
  exact lt_irrefl _ hμpos

omit [Nonempty (Fin (S.spin w[i]))] in
/-- Membership in the supports of the conditioned marginals. -/
theorem mem_supports {M : Matrix (Fin (S.spin w[i])) (Fin (S.spin w[i])) L.K} :
    M ∈ supports r conj w i f ↔ ∃ ζ, projMarg r conj w i f ζ ≠ 0 ∧ projMarg r conj w i f ζ = M := by
  classical
  unfold supports
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

include hr hτ hf hρ ζ0 hc hc0 in
omit [Nonempty (Fin (S.spin w[i]))] in
/-- The distinct supports are orthogonal. -/
theorem supports_orth {M M' : Matrix (Fin (S.spin w[i])) (Fin (S.spin w[i])) L.K}
    (hM : M ∈ supports r conj w i f) (hM' : M' ∈ supports r conj w i f) (hne : M ≠ M') :
    M * M' = 0 := by
  obtain ⟨ζ, hζ, rfl⟩ := (mem_supports i).mp hM
  obtain ⟨ζ', hζ', rfl⟩ := (mem_supports i).mp hM'
  have R := refinementData_projMarg hr hτ hf hρ i ζ0 hc hc0
  apply mapF_injective
  simp only [mapF_mul, Matrix.map_zero _ (map_zero _)]
  exact R.orthogonal (fun h => hζ (mapF_injective (by simpa using h)))
    (fun h => hζ' (mapF_injective (by simpa using h))) (fun h => hne (mapF_injective h))

include hr hτ hf hρ ζ0 hc hc0 hμpos hμ in
omit [Nonempty (Fin (S.spin w[i]))] in
/-- The distinct supports, divided by `μ`, sum to the unit. -/
theorem sum_supports : ∑ M ∈ supports r conj w i f, M = μ • 1 := by
  classical
  have R := refinementData_projMarg hr hτ hf hρ i ζ0 hc hc0
  have hsq : ∀ z, (projMarg r conj w i f z).map L.complexEmbedding ≠ 0 →
      (projMarg r conj w i f z).map L.complexEmbedding * (projMarg r conj w i f z).map L.complexEmbedding =
        L.complexEmbedding μ • (projMarg r conj w i f z).map L.complexEmbedding := fun z _ => by
    rw [← mapF_mul, hμ z, mapF_smul]
  have hlam : L.complexEmbedding μ ≠ 0 := fun h => (mu_ne_zero hμpos) (L.complexEmbedding.injective
    (by rw [h, map_zero]))
  have hs := R.sum_distinct hlam hsq
  have hfilter : (Finset.univ.filter fun z => (projMarg r conj w i f z).map L.complexEmbedding ≠ 0) =
      Finset.univ.filter fun z => projMarg r conj w i f z ≠ 0 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h h0 => h (by rw [h0]; exact Matrix.map_zero _ (map_zero _))
    · exact fun h h0 => h (mapF_injective (by simpa using h0))
  have himg : (Finset.univ.filter fun z => projMarg r conj w i f z ≠ 0).image
      (fun ζ => (projMarg r conj w i f ζ).map L.complexEmbedding) =
      (supports r conj w i f).image (fun A => A.map L.complexEmbedding) := by
    unfold supports
    rw [Finset.image_image]
    rfl
  rw [hfilter, himg, Finset.sum_image (fun A _ B _ h => mapF_injective h), ← mapF_sum] at hs
  apply mapF_injective
  simp only
  rw [hs, mapF_smul, mapF_one]

end Supports

end Refine

end SymPlGH.Evaluation.Odd.Overlap
