module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CentreProjection

/-!
# Equal block ranks and the actual block spider (Theorem 15.22)

See Lemma 15.21.

With `Z = ∑ |ẑ_d⟩⟨ẑ_d|` the actual centre projection (`centre_actual`):

* `m (Z ⊗ 1) m^*` is the left multiplication by `∑_d ρ_d⁻¹ z_d`; Lemma 13.1 makes the block ranks
  `ρ_d = Tr z_d` equal (`blockRank_eq`);
* `(Z ⊗ Z) m^* Z = ∑_d ρ_d^{-1/2} (ẑ_d ⊗ ẑ_d) ẑ_d^*` (`spider_eq`), so the transported COPY tensor
  `∑_d (z_d ⊗ z_d) z_d^*` of a resolution is actual (`blockSpider_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- The transported COPY tensor `∑_d (z_d ⊗ z_d) z_d^*` of a family of elements of the site. -/
def blockSpider {t : Fin S.types} {r : ℕ} (z : Fin r → SiteMat S t) : SiteMatrix ℂ S [t] [t, t] :=
  ∑ d, mulW (B := WordSiteIdx S []) (siteKron (ofEnd (z d)) (ofEnd (z d))) (ofEnd (z d))ᴴ

/-- The product of the adjoint of `p` with `q` through the site multiplication is the trace of the
    adjoint endomorphism of `p` times that of `q`. -/
theorem inner_toEnd {t : Fin S.types} (p q : SiteMatrix ℂ S [] [t]) :
    (mulW (B := WordSiteIdx S [t]) pᴴ q) () () = ((toEnd p)ᴴ * toEnd q).trace := by
  rw [trace_eq_dot]
  simp only [mulW, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, vecOf, toEnd,
    Matrix.of_apply]

/-- A scalar inserted between a column and a row factors out. -/
theorem mul_scalar_mul {X Y : List (Fin S.types)} (k : SiteMatrix ℂ S [] X)
    (N : Matrix Unit Unit ℂ) (w : SiteMatrix ℂ S Y []) :
    mulW (B := Unit) (mulW (B := Unit) k N) w = N () () • mulW (B := Unit) k w := by
  ext a b
  simp [mulW, Matrix.mul_apply, mul_comm, mul_left_comm]

section

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
  {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)} {Q : SiteMatrix ℂ S [t] [t]}
  {r : ℕ} {z : Fin r → SiteMat S t}

/-- The centre projection of a block family is idempotent. -/
theorem centre_idem (hz : IsBlocks U z) :
    (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))) *
        (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))) =
      ∑ e, vecMulVec (unitVec z e) (star (unitVec z e)) :=
  sum_vecMulVec_idem _ hz.unitVec_orth

/-- **The block ranks are equal** (R1 on the left frame of the centre projection). -/
theorem blockRank_eq (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hz : IsBlocks U z) (d e : Fin r) :
    blockRank z d = blockRank z e := by
  classical
  set Z := ∑ e, vecMulVec (unitVec z e) (star (unitVec z e)) with hZ
  have hZm : Z ∈ CActual C [t] [t] := centre_actual C hQ hP hz
  have hZi : Z * Z = Z := centre_idem hz
  have hZh : Zᴴ = Z := sum_vecMulVec_herm _
  obtain ⟨c, p, hp, hM⟩ := r1_of_mult C (leftFrame_mem C hZm)
    (by rw [leftFrame_eq]; exact frame2_posSemidef hZi hZh (Matrix.one_mul 1) conjTranspose_one)
    (ptraceL Z) (Or.inl fun m => actOn_leftFrame Z m)
  have hpt : ptraceL Z = ∑ e, ((blockRank z e : ℂ)⁻¹) • z e := by
    have := ptraceL_vecMulVec (fun _ => (1 : ℂ)) (unitVec z)
    simp only [one_smul] at this
    rw [hZ, this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [matOf_unitVec, conjTranspose_smul, star_sqrt_inv, Matrix.smul_mul, Matrix.mul_smul,
      hz.herm, hz.idem, smul_smul, ← mul_inv, sqrt_mul_self' (hz.rank_pos e)]
  set M := ptraceL Z with hMdef
  have hMM : M * M = c • M := by
    rw [hM, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  have key : ∀ e, (blockRank z e : ℂ)⁻¹ = c := by
    intro e
    have h1 : z e * (M * M) = ((blockRank z e : ℂ)⁻¹ * (blockRank z e : ℂ)⁻¹) • z e := by
      rw [← Matrix.mul_assoc, hpt, hz.mul_sum, Matrix.smul_mul, hz.mul_sum, smul_smul]
    have h2 : z e * (c • M) = (c * (blockRank z e : ℂ)⁻¹) • z e := by
      rw [Matrix.mul_smul, hpt, hz.mul_sum, smul_smul]
    rw [hMM] at h1
    have h3 := h1.symm.trans h2
    have hne := hz.ne e
    have hi : (blockRank z e : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (hz.rank_pos e).ne')
    by_contra hc
    apply hne
    have : ((blockRank z e : ℂ)⁻¹ * (blockRank z e : ℂ)⁻¹ - c * (blockRank z e : ℂ)⁻¹) • z e = 0 := by
      rw [sub_smul, h3, sub_self]
    rw [smul_eq_zero] at this
    rcases this with h | h
    · exfalso; apply hc
      have : ((blockRank z e : ℂ)⁻¹ - c) * (blockRank z e : ℂ)⁻¹ = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hi
    · exact h
  have := (key d).trans (key e).symm
  have h' : (blockRank z d : ℂ) = blockRank z e := inv_injective this
  exact_mod_cast h'

set_option linter.unusedSimpArgs false in
/-- The block spider computed on the normalized block units. -/
theorem spider_eq (hz : IsBlocks U z) :
    mulW (B := WordSiteIdx S [t, t])
        (siteKron (∑ e, vecMulVec (unitVec z e) (star (unitVec z e)))
          (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))))
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ
          (∑ e, vecMulVec (unitVec z e) (star (unitVec z e)))) =
      ∑ d, ((Real.sqrt (blockRank z d) : ℂ)⁻¹) •
        mulW (B := WordSiteIdx S []) (siteKron (colOf (unitVec z d)) (colOf (unitVec z d)))
          (colOf (unitVec z d))ᴴ := by
  classical
  set c : Fin r → SiteMatrix ℂ S [] [t] := fun d => colOf (unitVec z d) with hc
  have hZ : (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))) = ∑ e, rankOne (c e) := by
    simp only [hc, rankOne_colOf]
  rw [hZ]
  have hk : ∀ d, siteKron (rankOne (c d)) (∑ e, rankOne (c e)) =
      ∑ e, rankOne (siteKron (c d) (c e)) := fun d => by
    rw [siteKron_sum_right]
    exact Finset.sum_congr rfl fun e _ => siteKron_rankOne _ _
  rw [siteKron_sum_left, Finset.sum_congr rfl fun d _ => hk d]
  -- the scalar products
  have inner : ∀ d d' e,
      mulW (B := WordSiteIdx S [t])
        (mulW (B := WordSiteIdx S [t, t]) (siteKron (c d) (c d'))ᴴ (siteMul (𝕜 := ℂ) t)ᴴ) (c e) () () =
        if d = d' ∧ d = e then ((Real.sqrt (blockRank z d) : ℂ)⁻¹) else 0 := by
    intro d d' e
    have h1 : mulW (B := WordSiteIdx S [t, t]) (siteKron (c d) (c d'))ᴴ (siteMul (𝕜 := ℂ) t)ᴴ =
        (siteProd (c d) (c d'))ᴴ := by
      unfold siteProd mulW; rw [conjTranspose_mul]
    rw [h1, inner_toEnd, toEnd_siteProd, hc]
    simp only [toEnd_colOf, matOf_unitVec, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul,
      star_sqrt_inv, trace_smul, smul_eq_mul, smul_smul]
    by_cases h : d = d'
    · subst h
      rw [hz.idem, hz.herm]
      by_cases h' : d = e
      · subst h'
        simp only [and_self, ↓reduceIte]
        rw [hz.idem, hz.trace_eq]
        have hp := hz.rank_pos d
        have hs := sqrt_mul_self' hp
        have hσ := sqrt_ne hp
        simp only [star_pow, star_mul', star_sqrt_inv]
        field_simp
        rw [← hs]; ring
      · rw [hz.orth d e h', trace_zero, mul_zero]
        simp [h']
    · rw [hz.orth d d' h, conjTranspose_zero, Matrix.zero_mul, trace_zero, mul_zero]
      simp [h]
  have term : ∀ d d' e,
      mulW (B := WordSiteIdx S [t, t]) (rankOne (siteKron (c d) (c d')))
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ (rankOne (c e))) =
      (if d = d' ∧ d = e then ((Real.sqrt (blockRank z d) : ℂ)⁻¹) else 0) •
        mulW (B := WordSiteIdx S []) (siteKron (c d) (c d')) (c e)ᴴ := by
    intro d d' e
    rw [← inner d d' e, ← mul_scalar_mul]
    unfold rankOne mulW
    simp only [Matrix.mul_assoc]
  have expand : mulW (B := WordSiteIdx S [t, t])
      (∑ d, ∑ d', rankOne (siteKron (c d) (c d')))
      (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ (∑ e, rankOne (c e))) =
      ∑ d, ∑ d', ∑ e, mulW (B := WordSiteIdx S [t, t]) (rankOne (siteKron (c d) (c d')))
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ (rankOne (c e))) := by
    unfold mulW
    simp only [Matrix.sum_mul, Matrix.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  rw [expand]
  simp only [term, ite_smul, zero_smul, ite_and]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single d]
  · simp [hc]
  · intro d' _ hd'; simp [Ne.symm hd']
  · simp

/-- The column of the normalized unit vector of a block is the vector of the block unit divided by
    the square root of the block rank. -/
theorem colOf_unitVec (d : Fin r) :
    colOf (unitVec z d) = ((Real.sqrt (blockRank z d) : ℂ)⁻¹) • ofEnd (z d) := by
  ext ⟨⟨a, b⟩, u⟩ v; cases u; cases v
  simp [colOf, unitVec, vecOf, ofEnd]

/-- **The transported COPY tensor of the block units is actual.** -/
theorem blockSpider_actual (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hz : IsBlocks U z) (hr : 0 < r) :
    blockSpider z ∈ CActual C [t] [t, t] := by
  classical
  set Z := ∑ e, vecMulVec (unitVec z e) (star (unitVec z e)) with hZ
  have hZm : Z ∈ CActual C [t] [t] := centre_actual C hQ hP hz
  have hS := CActual.mul_mem C (CActual.kron_mem C hZm hZm)
    (CActual.mul_mem C (CActual.adj_mem C (CActual.siteMul_mem C t)) hZm)
  have heq := spider_eq hz
  have d0 : Fin r := ⟨0, hr⟩
  set σ : ℂ := ((Real.sqrt (blockRank z d0) : ℝ) : ℂ) with hσ
  have hσ0 : σ ≠ 0 := sqrt_ne (hz.rank_pos d0)
  have hrk : ∀ d, ((Real.sqrt (blockRank z d) : ℝ) : ℂ) = σ := by
    intro d; rw [hσ, blockRank_eq C hQ hP hz d d0]
  have hstar : star σ⁻¹ = σ⁻¹ := by rw [hσ]; exact star_sqrt_inv _
  have key : blockSpider z = σ ^ 4 •
      mulW (B := WordSiteIdx S [t, t]) (siteKron Z Z)
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ Z) := by
    rw [hZ, heq, Finset.smul_sum, blockSpider]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [colOf_unitVec, hrk d, siteKron_smul_left, siteKron_smul_right, conjTranspose_smul, hstar]
    unfold mulW
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : σ ^ 4 * (σ⁻¹ * (σ⁻¹ * (σ⁻¹ * σ⁻¹))) = 1 := by
      calc σ ^ 4 * (σ⁻¹ * (σ⁻¹ * (σ⁻¹ * σ⁻¹))) = (σ * σ⁻¹) ^ 4 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hσ0, one_pow]
    rw [hc, one_smul]
  rw [key]
  exact CActual.smul_mem C hS (pow_ne_zero 4 hσ0)

end

end Structure

end SymPlGH.Evaluation.Odd.Overlap
