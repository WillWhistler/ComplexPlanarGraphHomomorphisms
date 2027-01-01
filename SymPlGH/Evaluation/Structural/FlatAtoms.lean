module

public import SymPlGH.Evaluation.Structural.Fusion

/-!
# Flat atoms

Theorem 17.5. The two adjacent readings of the expectation
`E_D`, closing an input leg with an output leg by COPY or the two inputs and the two outputs,
are the actual binaries
`Bm(x, y) = ∑_a P_a(x, x) P_a(y, y) / d` and `F(x, y) = ∑_a |P_a(x, y)|² / d`.
If their pointwise powers lie on finitely many rays, then `P_a(x, x) = 1 / s` for all `a, x`
(`Bm` is positive and stochastic, so constant, and equality in Cauchy–Schwarz follows), and
`P_0 ∘ P_b = P_b / s` (the positive entries of `F` are equal; on the `s` points of the support
of a row the vacuum row has sum one and square sum `1 / s`, so it is constant `1 / s`, and every
atom vanishes off that support).

The route differs from the text in one place: the equivalence relation `E` and the form
`P_0 = J_E / s` are not needed; the row computation gives `P_0 ∘ P_b = P_b / s` directly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace CodeAtoms

variable (C : CodeAtoms ι)

/-- The adjacent reading `Bm(x, y) = ∑_a P_a(x, x) P_a(y, y) / d`. -/
def bm (p : ι × ι) : ℂ := ∑ a, C.P a p.1 p.1 * C.P a p.2 p.2 / C.d

/-- The adjacent reading `F(x, y) = ∑_a |P_a(x, y)|² / d`. -/
def fm (p : ι × ι) : ℂ := ∑ a, (Complex.normSq (C.P a p.1 p.2) : ℂ) / C.d

/-- **Finite type of the two adjacent readings of `E_D`** (Theorem 17.5). -/
structure FlatInput : Prop where
  rays_bm : FinitePointwiseRays C.bm
  rays_fm : FinitePointwiseRays C.fm

/-- Each atom satisfies `P Pᴴ = P`. -/
theorem atom_gram' (a : C.A) : C.P a * (C.P a)ᴴ = C.P a := by rw [C.herm, C.idem]

/-- Row square sums: `∑_y |P_a(x, y)|² = P_a(x, x)`. -/
theorem sum_normSq_row (a : C.A) (x : ι) :
    ((∑ y, Complex.normSq (C.P a x y) : ℝ) : ℂ) = C.P a x x := by
  have h := congrFun (congrFun (C.atom_gram' a) x) x
  rw [Matrix.mul_apply] at h
  rw [← h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply]
  exact (Complex.mul_conj _).symm

/-- The diagonal entries of an atom are real. -/
theorem diag_eq_re (a : C.A) (x : ι) : C.P a x x = ((C.P a x x).re : ℂ) := by
  rw [← sum_normSq_row]; simp

/-- The diagonal entries of an atom are nonnegative. -/
theorem diag_re_nonneg (a : C.A) (x : ι) : 0 ≤ (C.P a x x).re := by
  have h := C.sum_normSq_row a x
  have : (C.P a x x).re = ∑ y, Complex.normSq (C.P a x y) := by
    rw [← h, Complex.ofReal_re]
  rw [this]; exact Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _

/-- The diagonal entries of the atoms at a point sum to `1`. -/
theorem sum_diag_re (x : ι) : ∑ a, (C.P a x x).re = 1 := by
  have h : (∑ a, C.P a) x x = 1 := by rw [C.total, one_apply_eq]
  rw [Matrix.sum_apply] at h
  have := congrArg Complex.re h
  rwa [Complex.re_sum, Complex.one_re] at this

/-- The diagonal entries of the vacuum atom are positive. -/
theorem vac_diag_pos (x : ι) : 0 < (C.P C.vac x x).re := by
  rcases (C.diag_re_nonneg C.vac x).lt_or_eq with h | h
  · exact h
  · exfalso
    have hs : ∑ y, Complex.normSq (C.P C.vac x y) = 0 := by
      have := C.sum_normSq_row C.vac x
      rw [C.diag_eq_re C.vac x, ← h] at this
      exact_mod_cast this
    have zero : ∀ y, C.P C.vac x y = 0 := fun y => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).mp hs y
        (Finset.mem_univ y))
    have u := congrFun C.unit x
    simp only [mulVec, dotProduct, zero, zero_mul, Finset.sum_const_zero] at u
    exact zero_ne_one u

/-- The size `s` of the flat atoms is positive. -/
theorem s_pos : 0 < C.s := Fintype.card_pos_iff.mpr ⟨C.vac⟩

/-- The number of colours is `s * d`. -/
theorem card_eq : (Fintype.card ι : ℝ) = C.s * C.d := by exact_mod_cast C.dim.symm

/-- **Flat diagonal** (Theorems 13.6 and 17.5): `P_a(x, x) = 1 / s`. -/
theorem diag_eq (h : C.FlatInput) (a : C.A) (x : ι) : C.P a x x = 1 / C.s := by
  have hd : (0 : ℝ) < C.d := by exact_mod_cast C.d_pos
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  -- `Bm` is positive
  set r : C.A → ι → ℝ := fun a x => (C.P a x x).re with hr
  have bm_eq : ∀ p : ι × ι, C.bm p = ((∑ a, r a p.1 * r a p.2 / C.d : ℝ) : ℂ) := by
    intro p
    simp only [bm, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast, hr]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← C.diag_eq_re, ← C.diag_eq_re]
  have bm_pos : ∀ p, 0 < C.bm p := by
    intro p
    rw [bm_eq, Complex.zero_lt_real]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C.vac)]
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun a _ => ?_)
    · exact div_pos (mul_pos (C.vac_diag_pos _) (C.vac_diag_pos _)) hd
    · exact div_nonneg (mul_nonneg (C.diag_re_nonneg _ _) (C.diag_re_nonneg _ _)) hd.le
  -- `Bm` is constant, and its rows sum to one
  have const : ∀ y, C.bm (x, y) = C.bm (x, x) := fun y =>
    eq_of_finitePointwiseRays h.rays_bm (bm_pos _) (bm_pos _)
  have e2 : ∑ a, r a x = 1 := by simpa [hr] using C.sum_diag_re x
  have tr : ∀ a, ∑ y, r a y = C.d := by
    intro a
    have := C.rank a
    simp only [trace, diag] at this
    have := congrArg Complex.re this
    rw [Complex.re_sum] at this
    simpa [hr] using this
  have rowsum : ∑ y, (∑ a, r a x * r a y / C.d) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, tr]
    rw [← Finset.sum_mul, e2, one_mul, div_self (by positivity)]
  set S2 := ∑ a, r a x * r a x with hS2
  have hconst : ∀ y, (∑ a, r a x * r a y / C.d) = S2 / C.d := by
    intro y
    have := const y
    rw [bm_eq, bm_eq] at this
    have e : (∑ a, r a x * r a y / C.d) = ∑ a, r a x * r a x / C.d := by exact_mod_cast this
    rw [e, Finset.sum_div]
  simp_rw [hconst] at rowsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C.card_eq] at rowsum
  have e1 : S2 = 1 / C.s := by
    field_simp at rowsum ⊢
    nlinarith [rowsum]
  -- equality in Cauchy–Schwarz
  have sq : ∑ a, (r a x - 1 / C.s) ^ 2 = 0 := by
    have expand : ∑ a, (r a x - 1 / C.s) ^ 2 =
        S2 - 2 / C.s * ∑ a, r a x + C.s * (1 / C.s) ^ 2 := by
      rw [hS2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [show (C.s : ℝ) * (1 / C.s) ^ 2 = ∑ _a : C.A, (1 / (C.s : ℝ)) ^ 2 by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [expand, e1, e2]
    field_simp
    ring
  have ra : r a x = 1 / C.s := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (r b x - 1 / C.s)).mp sq a
      (Finset.mem_univ a)
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
    linarith
  rw [C.diag_eq_re, show (C.P a x x).re = r a x from rfl, ra]
  push_cast; ring

/-- The fusion measure of a pair as a sum of squared moduli of atom entries. -/
theorem fm_eq (p : ι × ι) :
    C.fm p = ((∑ a, Complex.normSq (C.P a p.1 p.2) / C.d : ℝ) : ℂ) := by
  simp [fm, Complex.ofReal_sum, Complex.ofReal_div]

/-- **The vacuum product** (Theorems 13.6 and 17.5): `P_0 ∘ P_b = P_b / s`. -/
theorem vacuum_schur (h : C.FlatInput) (b : C.A) :
    C.P C.vac ⊙ C.P b = (1 / C.s : ℂ) • C.P b := by
  have hd : (0 : ℝ) < C.d := by exact_mod_cast C.d_pos
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have diagRe : ∀ a x, (C.P a x x).re = 1 / C.s := by
    intro a x; rw [C.diag_eq h]; simp
  have rowSq : ∀ a x, ∑ y, Complex.normSq (C.P a x y) = 1 / C.s := by
    intro a x
    have := congrArg Complex.re (C.sum_normSq_row a x)
    rw [Complex.ofReal_re] at this
    rw [this, diagRe]
  set f : ι × ι → ℝ := fun p => ∑ a, Complex.normSq (C.P a p.1 p.2) / C.d with hf
  have f_nonneg : ∀ p, 0 ≤ f p := fun p =>
    Finset.sum_nonneg fun a _ => div_nonneg (Complex.normSq_nonneg _) hd.le
  have f_diag : ∀ x, f (x, x) = 1 / (C.s * C.d) := by
    intro x
    simp only [hf]
    have e : ∀ a, Complex.normSq (C.P a x x) = (1 / C.s) ^ 2 := by
      intro a; rw [C.diag_eq h]; simp [Complex.normSq_apply, sq]
    simp_rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have f_two : ∀ x y, f (x, y) ≠ 0 → f (x, y) = f (x, x) := by
    intro x y hne
    have p1 : 0 < C.fm (x, y) := by
      rw [fm_eq, Complex.zero_lt_real]; exact lt_of_le_of_ne (f_nonneg _) (Ne.symm hne)
    have p2 : 0 < C.fm (x, x) := by
      rw [fm_eq, Complex.zero_lt_real, show (∑ a, Complex.normSq (C.P a (x, x).1 (x, x).2) / C.d)
        = f (x, x) from rfl, f_diag]; positivity
    have := eq_of_finitePointwiseRays h.rays_fm p1 p2
    rw [fm_eq, fm_eq] at this
    exact_mod_cast this
  have f_zero : ∀ x y, f (x, y) = 0 → ∀ a, C.P a x y = 0 := by
    intro x y h0 a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      div_nonneg (Complex.normSq_nonneg (C.P a x y)) hd.le).mp h0 a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hd.ne')
  -- the support of a row has `s` points
  have support : ∀ x, ((Finset.univ.filter fun y => f (x, y) ≠ 0).card : ℝ) = C.s := by
    intro x
    have rowF : ∑ y, f (x, y) = 1 / C.d := by
      simp only [hf]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_div, rowSq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [← Finset.sum_filter_ne_zero] at rowF
    rw [Finset.sum_congr rfl fun y hy => f_two x y (Finset.mem_filter.mp hy).2, f_diag,
      Finset.sum_const, nsmul_eq_mul] at rowF
    field_simp at rowF
    nlinarith [rowF]
  -- the vacuum row is constant on the support
  have vacRow : ∀ x y, f (x, y) ≠ 0 → C.P C.vac x y = 1 / C.s := by
    intro x
    set S := Finset.univ.filter fun y => f (x, y) ≠ 0 with hSdef
    have offS : ∀ y, y ∉ S → C.P C.vac x y = 0 := fun y hy =>
      f_zero x y (by simpa [hSdef] using hy) C.vac
    have sumP : ∑ y ∈ S, C.P C.vac x y = 1 := by
      have u := congrFun C.unit x
      simp only [mulVec, dotProduct, mul_one] at u
      rw [← u, Finset.sum_subset (Finset.subset_univ S) fun y _ hy => offS y hy]
    have sumSq : ∑ y ∈ S, Complex.normSq (C.P C.vac x y) = 1 / C.s := by
      rw [← rowSq C.vac x, Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by
        rw [offS y hy, map_zero]]
    have zero : ∑ y ∈ S, Complex.normSq (C.P C.vac x y - (1 / C.s : ℝ)) = 0 := by
      have e : ∀ y, Complex.normSq (C.P C.vac x y - (1 / C.s : ℝ)) =
          Complex.normSq (C.P C.vac x y) - 2 / C.s * (C.P C.vac x y).re + (1 / C.s) ^ 2 := by
        intro y
        rw [Complex.normSq_sub, Complex.normSq_ofReal, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      have hcard : (S.card : ℝ) = C.s := support x
      simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumSq,
        Finset.sum_const, nsmul_eq_mul, hcard]
      have : ∑ y ∈ S, (C.P C.vac x y).re = 1 := by
        rw [← Complex.re_sum, sumP, Complex.one_re]
      rw [this]
      field_simp
      ring
    intro y hy
    have hyS : y ∈ S := by simp [hSdef, hy]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).mp zero y hyS
    have := sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
    rw [this]; push_cast; ring
  ext x y
  simp only [hadamard_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hxy : f (x, y) = 0
  · rw [f_zero x y hxy b]; ring
  · rw [vacRow x y hxy]

end CodeAtoms

end SymPlGH.Evaluation.Structural
