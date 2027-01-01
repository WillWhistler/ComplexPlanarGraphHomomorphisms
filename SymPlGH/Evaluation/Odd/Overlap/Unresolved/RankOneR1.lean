module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CommutantProjection

/-!
# (R1) on a positive combination of orthogonal rank-one projections

Lemmas 13.1 and 15.21 (every actual nonzero positive operator is a positive
multiple of a projection), in the form used in Theorem 15.22.

`eq_of_r1`: if an actual operator is `∑_d λ_d |e_d⟩⟨e_d|` with orthonormal `e_d` and positive
`λ_d`, all `λ_d` are equal.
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

/-- A combination of orthogonal rank-one projections acts on `e d` by `c d`. -/
theorem sum_rankOne_mulVec {ι W : Type} [Fintype ι] [Fintype W] [DecidableEq ι] (e : ι → W → ℂ)
    (orth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) (c : ι → ℂ) (d : ι) :
    (∑ i, c i • vecMulVec (e i) (star (e i))) *ᵥ e d = c d • e d := by
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, vecMulVec_mulVec, orth, op_smul_eq_smul, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq']

/-- Orthonormal vectors are nonzero. -/
theorem unit_ne_zero {ι W : Type} [Fintype W] [DecidableEq ι] (e : ι → W → ℂ)
    (orth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) (d : ι) : e d ≠ 0 := by
  intro h
  have := orth d d
  rw [h] at this
  simp at this

/-- **(R1) on orthogonal rank-one projections**: the positive weights of an actual combination are
equal. -/
theorem eq_of_r1 {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {X : List (Fin S.types)} {M : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ}
    (hM : M ∈ CActual C X X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → WordSiteIdx S X → ℂ) (orth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (lam : ι → ℝ) (pos : ∀ d, 0 < lam d)
    (hMe : M = ∑ d, ((lam d : ℝ) : ℂ) • vecMulVec (e d) (star (e d))) (d d' : ι) :
    lam d = lam d' := by
  have psd : M.PosSemidef := by
    rw [hMe]
    refine posSemidef_sum _ fun i _ => ?_
    exact (posSemidef_vecMulVec_self_star (e i)).smul (by exact_mod_cast (pos i).le)
  obtain ⟨δ, p, -, idem, -, eq⟩ := CActual.r1 C hM psd
  have key : ∀ d, lam d = δ := by
    intro d
    have h1 : M *ᵥ e d = ((lam d : ℝ) : ℂ) • e d := by
      rw [hMe]; exact sum_rankOne_mulVec e orth _ d
    have hδ : (δ : ℂ) ≠ 0 := by
      intro h0
      rw [eq, h0, zero_smul, Matrix.zero_mulVec] at h1
      have := unit_ne_zero e orth d
      have hl : ((lam d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pos d).ne'
      exact this (by
        have := h1.symm
        rwa [smul_eq_zero, or_iff_right hl] at this)
    set μ : ℂ := ((lam d : ℝ) : ℂ) / δ with hμ
    have hp : p *ᵥ e d = μ • e d := by
      rw [eq, Matrix.smul_mulVec] at h1
      have : p *ᵥ e d = (δ : ℂ)⁻¹ • (((lam d : ℝ) : ℂ) • e d) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hδ, one_smul]
      rw [this, smul_smul, hμ, div_eq_inv_mul]
    have hpp : p *ᵥ (p *ᵥ e d) = p *ᵥ e d := by rw [Matrix.mulVec_mulVec, idem]
    rw [hp, Matrix.mulVec_smul, hp, smul_smul] at hpp
    have hne := unit_ne_zero e orth d
    have hμμ : μ * μ = μ := by
      by_contra hc
      apply hne
      have : (μ * μ - μ) • e d = 0 := by rw [sub_smul, hpp, sub_self]
      rwa [smul_eq_zero, or_iff_right (sub_ne_zero.mpr hc)] at this
    have hμ0 : μ ≠ 0 := by
      rw [hμ]; exact div_ne_zero (by exact_mod_cast (pos d).ne') hδ
    have hμ1 : μ = 1 := by
      have := mul_left_cancel₀ hμ0 (hμμ.trans (mul_one μ).symm)
      exact this
    rw [hμ, div_eq_one_iff_eq hδ] at hμ1
    exact_mod_cast hμ1
  rw [key d, key d']

end Structure

end SymPlGH.Evaluation.Odd.Overlap
