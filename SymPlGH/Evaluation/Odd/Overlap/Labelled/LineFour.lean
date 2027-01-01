module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineNorm

/-!
# The fourth-power identity of the normalised lines and the group law

Lemma 15.21 (Lemma 13.1 makes the weights of the controlled trace equal, so every
product of two line unitaries lies on a line: exactly one `c` occurs at each `(a,b)`, written
`c=ab`).

For lines `w_a` with `Tr(w_a^* w_a) = n` the weight of the controlled trace is
`λ_a = n^{-6} ∑_{b,c} |Tr(w_b^* w_a w_c)|⁴` (`lamR_four`); at the unit line it is `d n^{-2}`. Lemma 13.1
makes them equal, so `∑_{b,c} |Tr(w_b^* w_a w_c)|⁴ = d n⁴` and every product of two line unitaries
lies on a line (`line_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet} {t : Fin S.types} {d : ℕ} (w : Fin d → SiteMat S t)
  (pd : Fin d → ZMod 2)

/-- Vectorization is homogeneous. -/
theorem vecOf_smul (c : ℂ) (X : SiteMat S t) : vecOf (c • X) = c • vecOf X := by
  funext y; rfl

variable (hne : ∀ a, w a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((w a)ᴴ * w b) = 0)
  (hhom : ∀ a, Algebra.Super.IsHom (sitePar S t) (pd a) (w a))
include hne horth hhom

/-- The controlled line operator at `a` sends the code vector of `c` to `(sq c)⁻¹` times the tensor
    of vectorised `w a * w c` and `(w c)ᴴ * (w a)ᴴ`. -/
theorem W_wv (a c : Fin d) : Wop w pd a *ᵥ wv w c =
    (sq w c)⁻¹ • vkron (X := [t]) (X' := [t]) (vecOf (w a * w c)) (vecOf ((w c)ᴴ * (w a)ᴴ)) := by
  rw [wv, lineVec_eq, mulVec_smul, Wop_apply, gconj_hom (hhom c), gconj_hom (hhom c).conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, vecOf_smul, vecOf_smul, vkron_smul_left, vkron_smul_right,
    smul_smul, smul_smul, mul_assoc, Algebra.Super.sgn_mul_self, mul_one]

/-- The matrix element of the full operator of line `a` between line vectors `b` and `c` is a
    scaled squared modulus of `tr (u_bᴴ u_a u_c)`. -/
theorem inner_W (a b c : Fin d) :
    star (wv w b) ⬝ᵥ (Wop w pd a *ᵥ wv w c) =
      (star (sq w b)⁻¹ * (sq w c)⁻¹) * (trace ((w b)ᴴ * (w a * w c)) *
        star (trace ((w b)ᴴ * (w a * w c)))) := by
  rw [W_wv w pd hne horth hhom, wv, lineVec_eq, star_smul, smul_dotProduct, dotProduct_smul,
    dot_vkron, dot_vecOf, dot_vecOf, conjTranspose_conjTranspose,
    show (w c)ᴴ * (w a)ᴴ = (w a * w c)ᴴ by rw [conjTranspose_mul], trace_mul_adj_comm,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The squared norm of the code projection of `y` is the sum of the squared overlaps of `y` with
    the line vectors. -/
theorem nsq_codeProj (y : WordSiteIdx S [t, t] → ℂ) :
    nsq (codeProj w *ᵥ y) = ∑ c, Complex.normSq (star (wv w c) ⬝ᵥ y) := by
  have h : ((nsq (codeProj w *ᵥ y) : ℝ) : ℂ) = ((∑ c, Complex.normSq (star (wv w c) ⬝ᵥ y) : ℝ) : ℂ) := by
    rw [← dot_self_nsq, codeProj_mulVec w hne horth, star_sum, sum_dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single c]
    · rw [star_smul, smul_dotProduct, dotProduct_smul, wv_orth w hne horth, if_true_of' rfl,
        smul_eq_mul, smul_eq_mul, mul_one, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    · intro c' _ hc'
      rw [star_smul, smul_dotProduct, dotProduct_smul, wv_orth w hne horth, if_false_of' hc'.symm]
      simp
    · simp
  exact_mod_cast h

/-- When all lines have squared norm `nR t`, the weight `lamR` of line `a` is the scaled sum of the
    fourth powers of `|tr (u_bᴴ u_a u_c)|`. -/
theorem lamR_four (hsq : ∀ a, sq w a = (nR t : ℂ)) (a : Fin d) :
    lamR w pd a = (nR t)⁻¹ ^ 6 * ∑ b, ∑ c,
      Complex.normSq (trace ((w b)ᴴ * (w a * w c))) ^ 2 := by
  have hQh := codeProj_herm w hne horth
  rw [lamR, hsq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hX : (Xa w pd a)ᴴ *ᵥ wv w b = codeProj w *ᵥ ((Wop w pd a)ᴴ *ᵥ wv w b) := by
    rw [Xa, conjTranspose_mul, conjTranspose_mul, hQh, ← mulVec_mulVec, ← mulVec_mulVec,
      codeProj_w w hne horth]
  rw [hX, nsq_codeProj w pd hne horth hhom, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : star (wv w c) ⬝ᵥ ((Wop w pd a)ᴴ *ᵥ wv w b) =
      star (star (wv w b) ⬝ᵥ (Wop w pd a *ᵥ wv w c)) := by
    rw [dot_adj_mulVec]
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
  rw [e1, Complex.star_def, Complex.normSq_conj, inner_W w pd hne horth hhom, hsq, hsq]
  simp only [Complex.normSq_mul, Complex.normSq_inv, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Complex.normSq_ofReal, Complex.normSq_conj]
  ring

/-- When all lines have squared norm `nR t` and line `a₀` is the identity, its weight `lamR` is `nR
    t⁻⁶ · d · (nR t)⁴`. -/
theorem lamR_unit (hsq : ∀ a, sq w a = (nR t : ℂ)) {a₀ : Fin d} (hunit : w a₀ = 1) :
    lamR w pd a₀ = (nR t)⁻¹ ^ 6 * ((d : ℝ) * (nR t) ^ 4) := by
  rw [lamR_four w pd hne horth hhom hsq, hunit]
  congr 1
  have : ∀ b c : Fin d, Complex.normSq (trace ((w b)ᴴ * (1 * w c))) ^ 2 =
      if b = c then (nR t) ^ 4 else 0 := by
    intro b c
    rw [Matrix.one_mul]
    split_ifs with h
    · subst h
      rw [show trace ((w b)ᴴ * w b) = sq w b from rfl, hsq, Complex.normSq_ofReal]
      ring
    · rw [horth b c h]; simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The group law of the lines** (Lemma 15.21). -/
theorem line_law {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (hQ : codeProj w ∈ CActual C [t, t] [t, t]) (hsq : ∀ a, sq w a = (nR t : ℂ))
    {a₀ : Fin d} (hunit : w a₀ = 1) (unitary : ∀ a, (w a)ᴴ * w a = 1)
    (closed : ∀ a c, w a * w c ∈ Submodule.span ℂ (Set.range w)) (a c : Fin d) :
    ∃ b, ∃ l : ℂ, w a * w c = l • w b := by
  have ne : Nonempty (Fin (S.spin t)) := by
    have := hne a₀; rw [hunit] at this
    by_contra h
    apply this; ext i; exact ((not_nonempty_iff.mp h).false i).elim
  have orth : ∀ a b, trace ((w a)ᴴ * w b) =
      if a = b then (Fintype.card (Fin (S.spin t)) : ℂ) else 0 := by
    intro a b
    split_ifs with h
    · subst h; rw [show trace ((w a)ᴴ * w a) = sq w a from rfl, hsq]; simp [nR]
    · exact horth a b h
  refine mul_mem_line_sub w orth unitary closed (fun a' => ?_) a c
  have h1 := lam_const w pd hne horth hhom C hQ hunit a'
  rw [lamR_four w pd hne horth hhom hsq, lamR_unit w pd hne horth hhom hsq hunit] at h1
  have hn : (nR t)⁻¹ ^ 6 ≠ 0 := pow_ne_zero _ (inv_ne_zero (nR_pos w hne horth a').ne')
  have h2 := mul_left_cancel₀ hn h1
  rw [Finset.sum_comm] at h2
  rw [h2, Fintype.card_fin]
end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
