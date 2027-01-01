module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineGroupR1
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.SubLines

/-!
# Normalised line unitaries and the fourth-power identity

See Lemma 15.21.

The lines `u_a` are rescaled by `(n / Tr(u_a^* u_a))^{1/2}` to unitaries `v_a`
(`normLine_unitary`), with the same code (`codeProj_normLine`). For them the line weight of the
controlled trace is `n^{-6} ∑_{b,c} |Tr(v_b^* v_a v_c)|⁴` (`lamR_normLine`), and Lemma 13.1 gives
`∑_{b,c} |Tr(v_b^* v_a v_c)|⁴ = d n⁴` (`four_normLine`).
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

variable {S : SiteAlphabet} {t : Fin S.types} {d : ℕ} (u : Fin d → SiteMat S t)

/-- The squared Hilbert–Schmidt norm of a matrix, as a real number. -/
def hsR (X : SiteMat S t) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

/-- The squared norm of a line is its real Hilbert-Schmidt norm. -/
theorem sq_eq_hsR (a : Fin d) : sq u a = ((hsR (u a) : ℝ) : ℂ) := by
  rw [sq, hsR, trace, Complex.ofReal_sum]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- The Hilbert-Schmidt norm of a nonzero line is positive. -/
theorem hsR_pos {a : Fin d} (h : u a ≠ 0) : 0 < hsR (u a) := by
  have hs := sq_ne_zero u h
  rw [sq_eq_hsR] at hs
  have nn : 0 ≤ hsR (u a) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  exact lt_of_le_of_ne nn (fun e => hs (by rw [← e, Complex.ofReal_zero]))

/-- The number of spin states. -/
abbrev nR (t : Fin S.types) : ℝ := (Fintype.card (Fin (S.spin t)) : ℝ)

/-- The rescaling factor `(n / Tr(u^* u))^{1/2}`. -/
def cfac (a : Fin d) : ℂ := ((Real.sqrt (nR t / hsR (u a)) : ℝ) : ℂ)

/-- The normalised line unitaries. -/
def normLine (a : Fin d) : SiteMat S t := cfac u a • u a

/-- Each code factor is real. -/
theorem star_cfac (a : Fin d) : star (cfac u a) = cfac u a := by
  rw [cfac, Complex.star_def, Complex.conj_ofReal]


omit u in
/-- Graded conjugation of a homogeneous matrix is multiplication by a sign. -/
theorem gconj_hom {e p : ZMod 2} {X : SiteMat S t} (h : Algebra.Super.IsHom (sitePar S t) p X) :
    gconj e X = Algebra.Super.sgn (e * p) • X := by
  ext i j
  simp only [gconj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : X i j = 0
  · rw [hx]; ring
  · rw [show siteParity S (i, j) = p from h i j hx]

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
include hne horth

/-- The normalization `nR` is positive. -/
theorem nR_pos (a : Fin d) : 0 < nR t := by
  have := hne a
  by_contra h
  apply this
  have h0 : Fintype.card (Fin (S.spin t)) = 0 := by
    have : (Fintype.card (Fin (S.spin t)) : ℝ) ≤ 0 := not_lt.mp h
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at h0
  ext i; exact absurd i.isLt (by omega)

/-- The square of the code factor of line `a` is `nR t` divided by its squared norm. -/
theorem cfac_sq (a : Fin d) : cfac u a * cfac u a = (nR t : ℂ) / sq u a := by
  rw [cfac, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (nR_pos u hne horth a).le
    (hsR_pos u (hne a)).le), sq_eq_hsR, Complex.ofReal_div]

/-- The normalizing factors are nonzero. -/
theorem cfac_ne_zero (a : Fin d) : cfac u a ≠ 0 := by
  rw [cfac, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (div_pos (nR_pos u hne horth a) (hsR_pos u (hne a)))).ne'

/-- The normalized lines are nonzero. -/
theorem normLine_ne (a : Fin d) : normLine u a ≠ 0 := by
  rw [normLine]
  exact smul_ne_zero (cfac_ne_zero u hne horth a) (hne a)

/-- Distinct normalized lines are orthogonal. -/
theorem normLine_orth (a b : Fin d) (h : a ≠ b) : trace ((normLine u a)ᴴ * normLine u b) = 0 := by
  rw [normLine, normLine, conjTranspose_smul, smul_mul_smul_comm, trace_smul, horth a b h,
    smul_zero]

/-- Each normalized line has squared norm `nR`. -/
theorem sq_normLine (a : Fin d) : sq (normLine u) a = (nR t : ℂ) := by
  rw [sq, normLine, conjTranspose_smul, smul_mul_smul_comm, trace_smul, star_cfac,
    show trace ((u a)ᴴ * u a) = sq u a from rfl, smul_eq_mul, cfac_sq u hne horth,
    div_mul_cancel₀ _ (sq_ne_zero u (hne a))]

/-- Normalizing the lines does not change the code projection. -/
theorem codeProj_normLine : codeProj (normLine u) = codeProj u := by
  ext y z
  simp only [codeProj, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := cfac_ne_zero u hne horth a
  have hl : lineVec (normLine u a) = (cfac u a * cfac u a) • lineVec (u a) := by
    funext w
    simp only [lineVec, normLine, Matrix.smul_apply, smul_eq_mul, star_mul, star_cfac,
      Pi.smul_apply]
    ring
  have htr : trace ((normLine u a)ᴴ * normLine u a) = (cfac u a * cfac u a) * sq u a := by
    rw [normLine, conjTranspose_smul, smul_mul_smul_comm, trace_smul, star_cfac, smul_eq_mul]
    rfl
  rw [hl, htr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul, star_mul,
    star_cfac, show trace ((u a)ᴴ * u a) = sq u a from rfl]
  have := sq_ne_zero u (hne a)
  field_simp

/-- If the code projection is actual and one line is the identity, the normalized lines are
    unitary. -/
theorem normLine_unitary {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (hQ : codeProj u ∈ CActual C [t, t] [t, t]) {a₀ : Fin d}
    (hunit : u a₀ = 1) (a : Fin d) : (normLine u a)ᴴ * normLine u a = 1 := by
  apply mul_eq_one_comm.mp
  rw [normLine, conjTranspose_smul, smul_mul_smul_comm, star_cfac, cfac_sq u hne horth,
    lines_unitary u hne horth C hQ hunit a, smul_smul]
  have := sq_ne_zero u (hne a)
  have hn : (Fintype.card (Fin (S.spin t)) : ℂ) ≠ 0 := by
    have := nR_pos u hne horth a
    exact_mod_cast this.ne'
  rw [show (nR t : ℂ) = (Fintype.card (Fin (S.spin t)) : ℂ) by simp [nR]]
  rw [show (Fintype.card (Fin (S.spin t)) : ℂ) / sq u a * (sq u a / (Fintype.card (Fin (S.spin t)) : ℂ))
    = 1 by field_simp, one_smul]

/-- The normalized identity line is the identity. -/
theorem normLine_one {a₀ : Fin d} (hunit : u a₀ = 1) : normLine u a₀ = 1 := by
  have h1 : hsR (1 : SiteMat S t) = nR t := by
    have := sq_eq_hsR u a₀
    rw [sq, hunit, conjTranspose_one, Matrix.mul_one, trace_one] at this
    exact_mod_cast this.symm
  rw [normLine, cfac, hunit, h1, div_self (nR_pos u hne horth a₀).ne', Real.sqrt_one, Complex.ofReal_one,
    one_smul]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
