module

public import SymPlGH.Evaluation.Structural.FlatAtoms
public import SymPlGH.Evaluation.Ordinary.ClassCodeAtoms

/-!
# The absolute values of the entries of the labels of a wire

The minimal projections `P_a` of the commutant of the least realisable expectation of a wire
(`CodeAtoms`) are flat once the two adjacent readings of the expectation,
`Bm(x, y) = ∑_a P_a(x, x) P_a(y, y) / d` and `F(x, y) = ∑_a |P_a(x, y)|² / d`, have finitely many
rays of pointwise powers (`CodeAtoms.FlatInput`; this is how the torsion of the two-terminal values
enters). The library proves `P_a(x, x) = 1 / s` (`CodeAtoms.diag_eq`) and `P_0 ∘ P_a = P_a / s`
(`CodeAtoms.vacuum_schur`), `s` the number of atoms. This file adds the clause on absolute values
for every such family of atoms:

* `CodeAtoms.normSq_eq_of_fm_ne_zero`, `CodeAtoms.eq_zero_of_fm_eq_zero`: where `F(x, y) ≠ 0` every
  atom has `|P_a(x, y)|² = 1 / s²`, and where `F(x, y) = 0` every atom vanishes;
* `CodeAtoms.ne_zero_iff_vac_ne_zero`: all atoms have the support of the vacuum atom;
* `CodeAtoms.norm_eq_of_ne_zero`: **every nonzero entry of every atom has absolute value `1 / s`**;
* `classCodeAtoms_norm_eq_of_ne_zero`: the same for the atoms of the code of the class library of an
  ordinary sheet of finite raw type.

The argument: `F` is constant on its support (finitely many rays), equal there to `F(x, x) =
1 / (s d)`; so `∑_a |P_a(x, y)|² = 1 / s` there, while `|P_a(x, y)|² ≤ P_a(x, x) P_a(y, y) = 1 / s²`
for each of the `s` atoms (Cauchy–Schwarz for an orthogonal projection); hence equality everywhere.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Structural

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace CodeAtoms

variable (C : CodeAtoms ι)

/-- Cauchy–Schwarz for an atom: `|P_a(x, y)|² ≤ P_a(x, x) P_a(y, y)`. -/
theorem normSq_le_diag (a : C.A) (x y : ι) :
    Complex.normSq (C.P a x y) ≤ (C.P a x x).re * (C.P a y y).re := by
  -- `P_a(x, y) = ∑_z P_a(x, z) conj P_a(y, z)`
  have hxy : C.P a x y = ∑ z, C.P a x z * (starRingEnd ℂ) (C.P a y z) := by
    have h := congrFun (congrFun (C.atom_gram' a) x) y
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_apply]; rfl
  have hx : (C.P a x x).re = ∑ z, ‖C.P a x z‖ ^ 2 := by
    have := congrArg Complex.re (C.sum_normSq_row a x)
    rw [Complex.ofReal_re] at this
    rw [← this]
    exact Finset.sum_congr rfl fun z _ => Complex.normSq_eq_norm_sq _
  have hy : (C.P a y y).re = ∑ z, ‖C.P a y z‖ ^ 2 := by
    have := congrArg Complex.re (C.sum_normSq_row a y)
    rw [Complex.ofReal_re] at this
    rw [← this]
    exact Finset.sum_congr rfl fun z _ => Complex.normSq_eq_norm_sq _
  have tri : ‖C.P a x y‖ ≤ ∑ z, ‖C.P a x z‖ * ‖C.P a y z‖ := by
    rw [hxy]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    rw [norm_mul, Complex.norm_conj]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖C.P a x z‖)
    (fun z => ‖C.P a y z‖)
  rw [Complex.normSq_eq_norm_sq, hx, hy]
  calc ‖C.P a x y‖ ^ 2 ≤ (∑ z, ‖C.P a x z‖ * ‖C.P a y z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) tri 2
    _ ≤ _ := cs

/-- The real form of the reading `F`: `F(x, y) = ∑_a |P_a(x, y)|² / d`. -/
def fmRe (x y : ι) : ℝ := ∑ a, Complex.normSq (C.P a x y) / C.d

theorem fmRe_nonneg (x y : ι) : 0 ≤ C.fmRe x y :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem fm_eq_fmRe (x y : ι) : C.fm (x, y) = (C.fmRe x y : ℂ) := C.fm_eq (x, y)

/-- Where `F` vanishes, every atom vanishes. -/
theorem eq_zero_of_fm_eq_zero {x y : ι} (h0 : C.fmRe x y = 0) (a : C.A) : C.P a x y = 0 := by
  have hd : (0 : ℝ) < C.d := by exact_mod_cast C.d_pos
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    div_nonneg (Complex.normSq_nonneg (C.P a x y)) hd.le).mp h0 a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hd.ne')

/-- On the diagonal, `F(x, x) = 1 / (s d)`. -/
theorem fmRe_diag (h : C.FlatInput) (x : ι) : C.fmRe x x = 1 / (C.s * C.d) := by
  have hd : (0 : ℝ) < C.d := by exact_mod_cast C.d_pos
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have e : ∀ a, Complex.normSq (C.P a x x) = (1 / C.s) ^ 2 := by
    intro a; rw [C.diag_eq h]; simp [Complex.normSq_apply, sq]
  simp only [fmRe]
  simp_rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Where `F` does not vanish, every atom has `|P_a(x, y)|² = 1 / s²`. -/
theorem normSq_eq_of_fm_ne_zero (h : C.FlatInput) {x y : ι} (hne : C.fmRe x y ≠ 0) (a : C.A) :
    Complex.normSq (C.P a x y) = (1 / C.s : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < C.d := by exact_mod_cast C.d_pos
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  -- `F(x, y) = F(x, x)`: finitely many rays of a positive function
  have p1 : 0 < C.fm (x, y) := by
    rw [fm_eq_fmRe, Complex.zero_lt_real]
    exact lt_of_le_of_ne (C.fmRe_nonneg x y) (Ne.symm hne)
  have p2 : 0 < C.fm (x, x) := by
    rw [fm_eq_fmRe, Complex.zero_lt_real, C.fmRe_diag h]; positivity
  have heq : C.fmRe x y = C.fmRe x x := by
    have := eq_of_finitePointwiseRays h.rays_fm p1 p2
    rw [fm_eq_fmRe, fm_eq_fmRe] at this
    exact_mod_cast this
  rw [C.fmRe_diag h] at heq
  -- the sum of the `s` numbers `|P_b(x, y)|²` is `1 / s`
  have hsum : ∑ b, Complex.normSq (C.P b x y) = 1 / C.s := by
    have e : C.fmRe x y = (∑ b, Complex.normSq (C.P b x y)) / C.d := by
      simp only [fmRe, Finset.sum_div]
    rw [e] at heq
    field_simp at heq
    field_simp
    linarith
  -- each is at most `1 / s²`
  have hle : ∀ b, Complex.normSq (C.P b x y) ≤ (1 / C.s : ℝ) ^ 2 := by
    intro b
    refine (C.normSq_le_diag b x y).trans (le_of_eq ?_)
    rw [C.diag_eq h, C.diag_eq h]
    simp [sq]
  -- so each is equal to `1 / s²`
  have htot : ∑ b, ((1 / C.s : ℝ) ^ 2 - Complex.normSq (C.P b x y)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.mpr (hle b)).mp htot a
    (Finset.mem_univ a)
  linarith

/-- **All atoms have the support of the vacuum atom.** -/
theorem ne_zero_iff_vac_ne_zero (h : C.FlatInput) (a : C.A) (x y : ι) :
    C.P a x y ≠ 0 ↔ C.P C.vac x y ≠ 0 := by
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have key : ∀ b, C.P b x y ≠ 0 ↔ C.fmRe x y ≠ 0 := by
    intro b
    constructor
    · intro hb h0; exact hb (C.eq_zero_of_fm_eq_zero h0 b)
    · intro hne hb
      have := C.normSq_eq_of_fm_ne_zero h hne b
      rw [hb, map_zero] at this
      have : (0 : ℝ) < (1 / C.s : ℝ) ^ 2 := by positivity
      linarith
  rw [key a, key C.vac]

/-- **The absolute values of the labels** (the theorem on the labels of a wire, last clause): under
the flat inputs, every nonzero entry of every minimal projection `P_a` has absolute value `1 / s`,
`s` the number of minimal projections. -/
theorem norm_eq_of_ne_zero (h : C.FlatInput) (a : C.A) {x y : ι} (hne : C.P a x y ≠ 0) :
    ‖C.P a x y‖ = 1 / C.s := by
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have hF : C.fmRe x y ≠ 0 := fun h0 => hne (C.eq_zero_of_fm_eq_zero h0 a)
  have hn := C.normSq_eq_of_fm_ne_zero h hF a
  rw [Complex.normSq_eq_norm_sq] at hn
  have h1 : (0 : ℝ) ≤ 1 / C.s := by positivity
  exact (pow_left_inj₀ (norm_nonneg _) h1 two_ne_zero).mp hn

/-- The nonzero entries of each minimal projection have one absolute value. -/
theorem norm_eq_norm_of_ne_zero (h : C.FlatInput) (a : C.A) {x y x' y' : ι}
    (hne : C.P a x y ≠ 0) (hne' : C.P a x' y' ≠ 0) : ‖C.P a x y‖ = ‖C.P a x' y'‖ := by
  rw [C.norm_eq_of_ne_zero h a hne, C.norm_eq_of_ne_zero h a hne']

end CodeAtoms

end SymPlGH.Evaluation.Structural

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The absolute values of the labels of the colour wire of an ordinary sheet** (the theorem on
the labels of a wire, last clause): at finite raw type, every nonzero entry of every atom of the
code of the class library has absolute value `1 / s`, `s` the number of atoms. -/
theorem classCodeAtoms_norm_eq_of_ne_zero (frt : OrdinaryFRT M)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) (a : (codeAtomsOf S).A)
    {x y : Fin L.order} (hne : (codeAtomsOf S).P a x y ≠ 0) :
    ‖(codeAtomsOf S).P a x y‖ = 1 / (codeAtomsOf S).s :=
  (codeAtomsOf S).norm_eq_of_ne_zero (classFlatInput L frt S) a hne

end SymPlGH.Evaluation.Ordinary
