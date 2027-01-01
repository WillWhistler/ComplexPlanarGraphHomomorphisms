module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CodeCopy
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ActualPositive

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.21 on code tensors

See Lemmas 15.21 and 12.7.

Let `A` be an actual tensor fed by the product code of a word `v`, with value `F_ζ` at the product
of points `e_ζ`. The controlled operator `Â = (A ⊗ 1_v) ∘ (1_X ⊗ copyW v)` is actual and equals
`∑_ζ F_ζ ⊗ e_ζ e_ζ^*`. When every `F_ζ` is positive, Lemma 15.21 (`mul_self_of_gram`) applied to
`Â` gives one scale: `N_ζ F_ζ F_ζ = c F_ζ` with `N_ζ = ‖e_ζ‖²`.

* `controlled_scalar`: `A : v → []`, scalars `F_ζ ≥ 0`;
* `controlled_site`: `A : t v → t`, operators `F_ζ = A (1_t ⊗ e_ζ)` of one site, positive;
* `tr_eq_of_resolution`: the points of a resolution have one trace (the ranks are equal,
  Theorem 15.22: the ranks in an available resolution are equal, by the actual diagonal norm
  test on the code and Lemma 13.1).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder Kronecker

/-! ### Gram matrices -/

section Gram

/-- Every matrix `Zᴴ Z` is a Gram matrix. -/
theorem isGram_of_fintype {n ι : Type} [Fintype ι] (Z : Matrix ι n ℂ) : IsGram (Zᴴ * Z) := by
  classical
  refine ⟨Fintype.card ι, Z.submatrix (Fintype.equivFin ι).symm id, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => star (Z j a) * Z j b)).symm

/-- A matrix of the form `Zᴴ Z` is a Gram matrix. -/
theorem IsGram.of_exists {n : Type} {M : Matrix n n ℂ}
    (h : ∃ (ι : Type) (_ : Fintype ι) (Z : Matrix ι n ℂ), M = Zᴴ * Z) : IsGram M := by
  obtain ⟨ι, _, Z, rfl⟩ := h
  exact isGram_of_fintype Z

/-- Every Gram matrix has the form `Zᴴ Z` with finitely many rows. -/
theorem IsGram.exists {n : Type} {M : Matrix n n ℂ} (h : IsGram M) :
    ∃ (k : ℕ) (Z : Matrix (Fin k) n ℂ), M = Zᴴ * Z := h

/-- Finite sums of Gram matrices are Gram matrices. -/
theorem IsGram.sum {n ι : Type} (s : Finset ι) {M : ι → Matrix n n ℂ} (h : ∀ i ∈ s, IsGram (M i)) :
    IsGram (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGram.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Principal reindexings of Gram matrices are Gram matrices. -/
theorem IsGram.submatrix {n n' : Type} {M : Matrix n n ℂ} (h : IsGram M) (e : n' → n) :
    IsGram (M.submatrix e e) := by
  obtain ⟨k, Z, rfl⟩ := h
  refine ⟨k, Z.submatrix id e, ?_⟩
  ext a b
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Kronecker products of Gram matrices are Gram matrices. -/
theorem IsGram.kronecker {n n' : Type} [Fintype n] [Fintype n'] {M : Matrix n n ℂ} {M' : Matrix n' n' ℂ}
    (h : IsGram M) (h' : IsGram M') : IsGram (M ⊗ₖ M') := by
  obtain ⟨k, Z, rfl⟩ := h
  obtain ⟨k', Z', rfl⟩ := h'
  refine IsGram.of_exists ⟨Fin k × Fin k', inferInstance, Z ⊗ₖ Z', ?_⟩
  rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- Nonnegative multiples of Gram matrices are Gram matrices. -/
theorem IsGram.smul_nonneg {n : Type} {M : Matrix n n ℂ} (h : IsGram M) {c : ℂ} (hc : 0 ≤ c) :
    IsGram (c • M) := by
  have hc' : c = ((c.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(Complex.nonneg_iff.mp hc).2.symm]
  rw [hc']
  exact h.smul (Complex.nonneg_iff.mp hc).1

end Gram

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Embed

variable {X Y X' Y' : List (Fin S.types)}

/-- The complex embedding commutes with site Kronecker products. -/
theorem map_siteKron_emb (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    (siteKron A B).map L.complexEmbedding =
      siteKron (A.map L.complexEmbedding) (B.map L.complexEmbedding) := by
  ext y x
  simp [siteKron, map_mul]

/-- The site Kronecker product of Gram matrices is a Gram matrix. -/
theorem isGram_siteKron {A : SiteMatrix ℂ S X X} {B : SiteMatrix ℂ S X' X'} (hA : IsGram A)
    (hB : IsGram B) : IsGram (siteKron A B) :=
  IsGram.submatrix (IsGram.kronecker hA hB) _

/-- For a vector tensor `e`, the embedding of `e e*` is a Gram matrix. -/
theorem isGram_vec_adj (C : ActualCollection L S conj) (e : SiteTensor L S [] X) :
    IsGram ((e * siteAdj conj e).map L.complexEmbedding) := by
  refine IsGram.of_exists ⟨Unit, inferInstance, (e.map L.complexEmbedding)ᴴ, ?_⟩
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteAdj,
    Matrix.transpose_apply, map_sum, map_mul, C.conj_embedding, star_star]
  rfl

/-- The complex embedding commutes with finite sums. -/
theorem map_sum_emb {ι : Type} (s : Finset ι) (A : ι → SiteTensor L S X Y) :
    (∑ i ∈ s, A i).map L.complexEmbedding = ∑ i ∈ s, (A i).map L.complexEmbedding := by
  ext y x
  simp [Matrix.sum_apply, map_sum]

/-- The complex embedding of `c • A` is the embedding of `c` times the embedding of `A`. -/
theorem map_smul_emb (c : L.K) (A : SiteTensor L S X Y) :
    (c • A).map L.complexEmbedding = L.complexEmbedding c • A.map L.complexEmbedding := by
  ext y x
  simp

end Embed

/-- The site Kronecker product is associative when the first factor is on one letter. -/
theorem kron_assoc_site {t t' : Fin S.types} {Y Y' Z Z' : List (Fin S.types)} (A : SiteTensor L S [t] [t'])
    (B : SiteTensor L S Y Y') (C' : SiteTensor L S Z Z') :
    siteKron (siteKron A B) C' = siteKron A (siteKron B C') := by
  have h := siteKron_assoc A B C'
  have e1 : reassoc (S := S) [t'] Y' Z' = id :=
    funext fun w => (reassoc_eq_cast _ _ _ w).trans (cast_eq _ _)
  have e2 : reassoc (S := S) [t] Y Z = id :=
    funext fun w => (reassoc_eq_cast _ _ _ w).trans (cast_eq _ _)
  rw [e1, e2, Matrix.submatrix_id_id] at h
  exact h

/-- The site Kronecker product with the identity on the empty word is the identity operation. -/
theorem kron_nil_right_site {t t' : Fin S.types} (F : SiteTensor L S [t] [t']) :
    siteKron F (1 : SiteTensor L S [] []) = F := by
  ext y x
  change F (y.1, ()) (x.1, ()) * (1 : Matrix Unit Unit L.K) () () = F y x
  simp only [Matrix.one_apply_eq, mul_one]
  rfl

/-- The site Kronecker product with a scalar is scalar multiplication. -/
theorem scalar_kron (c : L.K) {X Y : List (Fin S.types)} (e : SiteTensor L S X Y) :
    siteKron (c • (1 : SiteTensor L S [] [])) e = c • e := by
  rw [kron_smul_left, siteKron_nil_left]

variable {m : Fin S.types → ℕ} {C : ActualCollection L S conj}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- Given resolutions at every type, each code point is nonzero. -/
theorem codePt_ne_zero (hr : ∀ t, IsResolution C t (m t) (r t)) (v : List (Fin S.types))
    (ζ : CodeIdx m v) : codePt r v ζ ≠ 0 := by
  intro h0
  have := codeAdj_mul (conj := conj) hr v ζ ζ
  rw [h0, Matrix.mul_zero] at this
  simp only [↓reduceIte] at this
  have h1 := congrFun (congrFun this ()) ()
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact codeNorm_ne_zero hr v ζ h1.symm

/-- `X ↦ X ⊗ e` is injective for a nonzero product of points. -/
theorem smul_codePt_cancel (hr : ∀ t, IsResolution C t (m t) (r t)) (v : List (Fin S.types))
    (ζ : CodeIdx m v) {a b : L.K} (h : a • codePt r v ζ = b • codePt r v ζ) : a = b := by
  by_contra hab
  have : (a - b) • codePt r v ζ = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact hab (sub_eq_zero.mp h1)
  · exact codePt_ne_zero hr v ζ h1

/-! ### The scalar form -/

/-- The controlled operator of a scalar code tensor. -/
def ctrlScalar (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (conj : L.K →+* L.K)
    (v : List (Fin S.types)) (A : SiteTensor L S v []) : SiteTensor L S v v :=
  mulM (B := WordSiteIdx S (v ++ v)) (siteKron A (1 : SiteTensor L S v v)) (copyW r conj v)

/-- Given resolutions at every type, the scalar-controlled map of an actual `A` is actual. -/
theorem ctrlScalar_mem (hr : ∀ t, IsResolution C t (m t) (r t)) {v : List (Fin S.types)}
    {A : SiteTensor L S v []} (hA : A ∈ C.actual v []) : ctrlScalar r conj v A ∈ C.actual v v :=
  C.comp_mem _ _ (copyW_mem hr v) (C.tensor_mem _ _ hA (C.id_mem v))

/-- When `A` sends each code point to the scalar `F ζ`, the scalar-controlled map sends each code
    point to `F ζ` times it. -/
theorem ctrlScalar_mul_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) {v : List (Fin S.types)}
    {A : SiteTensor L S v []} {F : CodeIdx m v → L.K} (hF : ∀ ζ, A * codePt r v ζ = F ζ • 1)
    (ζ : CodeIdx m v) :
    ctrlScalar r conj v A * codePt r v ζ = (codeNorm r v ζ * F ζ) • codePt r v ζ := by
  unfold ctrlScalar mulM
  rw [Matrix.mul_assoc, copyW_mul_codePt hr, Matrix.mul_smul]
  erw [siteKron_mul_siteKron, Matrix.one_mul, hF ζ, scalar_kron, smul_smul]

/-- When `A` sends each code point to the scalar `F ζ`, the scalar-controlled map is the sum of the
    code point projections weighted by `F ζ`. -/
theorem ctrlScalar_eq {v : List (Fin S.types)}
    {A : SiteTensor L S v []} {F : CodeIdx m v → L.K} (hF : ∀ ζ, A * codePt r v ζ = F ζ • 1) :
    ctrlScalar r conj v A = ∑ ζ, F ζ • (codePt r v ζ * siteAdj conj (codePt r v ζ)) := by
  unfold ctrlScalar mulM copyW mulT
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [← Matrix.mul_assoc]
  erw [siteKron_mul_siteKron, Matrix.one_mul, hF ζ, scalar_kron, Matrix.smul_mul]

/-- **(Lemma 15.21) on a nonnegative scalar code tensor**: one scale for all points. -/
theorem controlled_scalar (hr : ∀ t, IsResolution C t (m t) (r t)) {v : List (Fin S.types)}
    {A : SiteTensor L S v []} (hA : A ∈ C.actual v []) {F : CodeIdx m v → L.K}
    (hF : ∀ ζ, A * codePt r v ζ = F ζ • 1) (hpos : ∀ ζ, 0 ≤ L.complexEmbedding (F ζ)) :
    ∃ c : L.K, ∀ ζ, codeNorm r v ζ * F ζ * F ζ = c * F ζ := by
  have hgram : IsGram ((ctrlScalar r conj v A : Matrix _ _ L.K).map L.complexEmbedding) := by
    rw [ctrlScalar_eq hF, map_sum_emb]
    refine IsGram.sum _ fun ζ _ => ?_
    rw [map_smul_emb]
    exact IsGram.smul_nonneg (isGram_vec_adj C _) (hpos ζ)
  obtain ⟨c, hc⟩ := C.mul_self_of_gram (ctrlScalar_mem hr hA) hgram
  refine ⟨c, fun ζ => ?_⟩
  have e := congrArg (fun M => M * codePt r v ζ) hc
  rw [Matrix.mul_assoc, ctrlScalar_mul_codePt hr hF, Matrix.mul_smul, ctrlScalar_mul_codePt hr hF,
    Matrix.smul_mul, ctrlScalar_mul_codePt hr hF, smul_smul, smul_smul] at e
  have e2 := smul_codePt_cancel hr v ζ e
  have hN := codeNorm_ne_zero hr v ζ
  have : codeNorm r v ζ * (codeNorm r v ζ * F ζ * F ζ - c * F ζ) = 0 := by
    linear_combination e2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hN
  · exact sub_eq_zero.mp h

/-- **The points of a resolution have one trace.** -/
theorem tr_eq_of_resolution (hr : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types) :
    ∃ τ : L.K, ∀ d, tr (r t d) = τ := by
  have hF : ∀ ζ : CodeIdx m [t], siteTrace t * codePt r [t] ζ = tr (r t ζ.1) • (1 : SiteTensor L S [] []) := by
    intro ζ
    rw [codePt_cons]
    erw [kron_one_nil (v := r t ζ.1)]
    exact trace_mul (r := r t) ζ.1
  have hpos : ∀ ζ : CodeIdx m [t], 0 ≤ L.complexEmbedding (tr (r t ζ.1)) := by
    intro ζ
    have hip := ip_eq (conj := conj) (hr t) ζ.1 ζ.1
    simp only [↓reduceIte] at hip
    rw [← hip, ip, map_sum]
    refine Finset.sum_nonneg fun E _ => ?_
    rw [map_mul, C.conj_embedding]
    exact star_mul_self_nonneg _
  obtain ⟨c, hc⟩ := controlled_scalar hr (C.trace_mem t) hF hpos
  -- `τ_d ^ 2 = c` with `τ_d > 0`
  by_cases hm : Nonempty (Fin (m t))
  · obtain ⟨d0⟩ := hm
    refine ⟨tr (r t d0), fun d => ?_⟩
    have hsq : ∀ d, tr (r t d) * tr (r t d) = c := by
      intro d
      have h := hc (d, ())
      simp only [codeNorm, mul_one] at h
      have hz := tr_ne_zero (hr t) d
      exact mul_right_cancel₀ hz (by linear_combination h)
    have e : L.complexEmbedding (tr (r t d)) = L.complexEmbedding (tr (r t d0)) := by
      have h1 := hpos (d, ())
      have h2 := hpos (d0, ())
      have s : L.complexEmbedding (tr (r t d)) ^ 2 = L.complexEmbedding (tr (r t d0)) ^ 2 := by
        rw [← map_pow, ← map_pow, pow_two, pow_two, hsq d, hsq d0]
      obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ L.complexEmbedding (tr (r t d)) = x :=
        ⟨_, (Complex.nonneg_iff.mp h1).1, Complex.ext rfl (Complex.nonneg_iff.mp h1).2.symm⟩
      obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ L.complexEmbedding (tr (r t d0)) = y :=
        ⟨_, (Complex.nonneg_iff.mp h2).1, Complex.ext rfl (Complex.nonneg_iff.mp h2).2.symm⟩
      rw [hx, hy] at s ⊢
      have s' : x ^ 2 = y ^ 2 := by exact_mod_cast s
      rw [(pow_left_inj₀ hx0 hy0 two_ne_zero).mp s']
    exact L.complexEmbedding.injective e
  · exact ⟨0, fun d => absurd ⟨d⟩ hm⟩

/-! ### The site form -/

/-- The controlled operator of a code tensor with values on one site `t`. -/
def ctrlSite (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (conj : L.K →+* L.K)
    (t : Fin S.types) (v : List (Fin S.types)) (A : SiteTensor L S (t :: v) [t]) :
    SiteTensor L S (t :: v) (t :: v) :=
  mulM (B := WordSiteIdx S (t :: (v ++ v))) (siteKron A (1 : SiteTensor L S v v))
    (siteKron (1 : SiteTensor L S [t] [t]) (copyW r conj v))

/-- The value of a site code tensor at a product of points. -/
def siteValue (t : Fin S.types) (v : List (Fin S.types)) (A : SiteTensor L S (t :: v) [t])
    (e : SiteTensor L S [] v) : SiteTensor L S [t] [t] :=
  mulM (B := WordSiteIdx S (t :: v)) A (siteKron (1 : SiteTensor L S [t] [t]) e)

/-- Given resolutions at every type, the site-controlled map of an actual `A` is actual. -/
theorem ctrlSite_mem (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} {v : List (Fin S.types)}
    {A : SiteTensor L S (t :: v) [t]} (hA : A ∈ C.actual (t :: v) [t]) :
    ctrlSite r conj t v A ∈ C.actual (t :: v) (t :: v) :=
  C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [t]) (copyW_mem hr v)) (C.tensor_mem _ _ hA (C.id_mem v))

/-- Given resolutions at every type, the site-controlled map acts on a Kronecker product with a
    code point by the site value of `A` at that code point. -/
theorem ctrlSite_mul_kron (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types}
    {v : List (Fin S.types)} (A : SiteTensor L S (t :: v) [t]) (ζ : CodeIdx m v) :
    mulM (B := WordSiteIdx S (t :: v)) (ctrlSite r conj t v A)
        (siteKron (1 : SiteTensor L S [t] [t]) (codePt r v ζ)) =
      codeNorm r v ζ • siteKron (siteValue t v A (codePt r v ζ)) (codePt r v ζ) := by
  unfold ctrlSite siteValue mulM
  rw [Matrix.mul_assoc]
  erw [siteKron_mul_siteKron, Matrix.one_mul, copyW_mul_codePt hr, kron_smul_right, Matrix.mul_smul,
    ← kron_assoc_site, siteKron_mul_siteKron, Matrix.one_mul]

/-- The site-controlled map is the sum over code points of the site value tensored with the code
    point projection. -/
theorem ctrlSite_eq {t : Fin S.types} {v : List (Fin S.types)}
    (A : SiteTensor L S (t :: v) [t]) :
    ctrlSite r conj t v A =
      ∑ ζ, siteKron (siteValue t v A (codePt r v ζ)) (codePt r v ζ * siteAdj conj (codePt r v ζ)) := by
  unfold ctrlSite siteValue copyW
  rw [kron_sum_right]
  unfold mulM
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have hsplit : siteKron (1 : SiteTensor L S [t] [t])
      (mulT (B := Unit) (siteKron (codePt r v ζ) (codePt r v ζ)) (siteAdj conj (codePt r v ζ))) =
      mulM (B := WordSiteIdx S [t])
        (siteKron (siteKron (1 : SiteTensor L S [t] [t]) (codePt r v ζ)) (codePt r v ζ))
        (siteKron (1 : SiteTensor L S [t] [t]) (siteAdj conj (codePt r v ζ))) := by
    rw [kron_assoc_site]
    unfold mulM mulT
    erw [siteKron_mul_siteKron, Matrix.one_mul]
  erw [hsplit]
  unfold mulM
  erw [← Matrix.mul_assoc, siteKron_mul_siteKron, Matrix.one_mul, siteKron_mul_siteKron,
    Matrix.mul_one]

/-- **(Lemma 15.21) on a positive site code tensor**: one scale for all points. -/
theorem controlled_site (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types}
    {v : List (Fin S.types)} {A : SiteTensor L S (t :: v) [t]} (hA : A ∈ C.actual (t :: v) [t])
    (hpos : ∀ ζ, IsGram ((siteValue t v A (codePt r v ζ) : Matrix _ _ L.K).map L.complexEmbedding)) :
    ∃ c : L.K, ∀ ζ, codeNorm r v ζ • (siteValue t v A (codePt r v ζ) * siteValue t v A (codePt r v ζ)) =
      c • siteValue t v A (codePt r v ζ) := by
  have hgram : IsGram ((ctrlSite r conj t v A : Matrix _ _ L.K).map L.complexEmbedding) := by
    rw [ctrlSite_eq A, map_sum_emb]
    refine IsGram.sum _ fun ζ _ => ?_
    rw [map_siteKron_emb]
    exact isGram_siteKron (hpos ζ) (isGram_vec_adj C _)
  obtain ⟨c, hc⟩ := C.mul_self_of_gram (ctrlSite_mem hr hA) hgram
  refine ⟨c, fun ζ => ?_⟩
  set F := siteValue t v A (codePt r v ζ)
  set E : SiteTensor L S [t] (t :: v) := siteKron (1 : SiteTensor L S [t] [t]) (codePt r v ζ)
  have hE : ∀ G : SiteTensor L S [t] [t], siteKron G (codePt r v ζ) =
      mulM (B := WordSiteIdx S [t]) E G := by
    intro G
    unfold mulM
    conv_rhs => rw [← kron_nil_right_site G]
    erw [siteKron_mul_siteKron, Matrix.one_mul, Matrix.mul_one]
  have e := congrArg (fun M => mulM (B := WordSiteIdx S (t :: v)) M E) hc
  have h1' : ctrlSite r conj t v A * E = codeNorm r v ζ • (E * F) := by
    have h := ctrlSite_mul_kron (conj := conj) hr A ζ
    exact h.trans (by rw [hE F]; rfl)
  unfold mulM at e
  have lhs : ctrlSite r conj t v A * ctrlSite r conj t v A * E =
      (codeNorm r v ζ * codeNorm r v ζ) • (E * (F * F)) := by
    rw [Matrix.mul_assoc, h1', Matrix.mul_smul, ← Matrix.mul_assoc, h1', Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc]
  have rhs : c • ctrlSite r conj t v A * E = (c * codeNorm r v ζ) • (E * F) := by
    rw [Matrix.smul_mul, h1', smul_smul]
  rw [lhs, rhs] at e
  -- cancel `E` on the left by `1 ⊗ e^*`
  set E' : SiteTensor L S (t :: v) [t] :=
    siteKron (1 : SiteTensor L S [t] [t]) (siteAdj conj (codePt r v ζ))
  have hEE : E' * E = codeNorm r v ζ • (1 : SiteTensor L S [t] [t]) := by
    erw [siteKron_mul_siteKron, Matrix.one_mul, codeAdj_mul hr v ζ ζ]
    simp only [↓reduceIte]
    rw [kron_smul_right, kron_nil_right_site]
  have hcancel : ∀ G G' : SiteTensor L S [t] [t], E * G = E * G' → G = G' := by
    intro G G' h
    have h' := congrArg (fun M => E' * M) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul] at h'
    exact smul_right_injective _ (codeNorm_ne_zero hr v ζ) h'
  have e' : E * ((codeNorm r v ζ * codeNorm r v ζ) • (F * F)) = E * ((c * codeNorm r v ζ) • F) := by
    rw [Matrix.mul_smul, Matrix.mul_smul]
    exact e
  have e2 := hcancel _ _ e'
  have hN := codeNorm_ne_zero hr v ζ
  have : codeNorm r v ζ • (codeNorm r v ζ • (F * F) - c • F) = 0 := by
    rw [smul_sub, smul_smul, smul_smul, e2, mul_comm, sub_self]
  rcases smul_eq_zero.mp this with h | h
  · exact absurd h hN
  · exact sub_eq_zero.mp h

end Refine

end SymPlGH.Evaluation.Odd.Overlap
