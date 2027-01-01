module

public import SymPlGH.Paper.IsotropicDiamond
public import SymPlGH.Hardness.Ordinary.Chart.FactorChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diamond of the isotropic pump from the factor form

The display of Lemma 35.4,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`
for every real `z`, derived from the data of Lemma 35.3 alone, with no
separated chart and no hypothesis on the complexity of the problem.

The indices are labelled `a = (g, p, s, k)` (outer label, residual label,
bit vector, hidden label), and the isotropic pump `N^{(z)}` is
`h⁻¹ [g = g', p = p'] z^{|s + s'|}` (`labelIsoPump`).

* `realOppositeDiamond_labelIsoPump_of_saturatedForm`: let `H` be a matrix
  of the saturated form in the proof of Lemma 35.3, that is
  `H((g, X, k), (g', X', k')) = C_{gg'}(X, X') u_{gX;g'}(k) u_{g'X';g}(k')`
  with `X = (p, s)`, where the middle matrices `C_{gg'}` have entries of
  absolute value one and `C_{g'g} = C_{gg'}ᵀ`, and every `u_{gX}` is a
  square matrix with entries of absolute value one and orthogonal rows.
  Suppose that the middle matrices are graded in the bits: for all
  `X = (p, s)`, `X'= (p', s')` and every residual label `p₁`, the function
  `w ↦ C_{gg''}(X, (p₁, w)) conj C_{gg''}(X', (p₁, w))` has its Walsh
  support among the vectors of weight `|s + s'|`. Then the display holds.
  The proof: the sums over the hidden labels give `h [g = g']` twice, by
  the orthogonality of the columns of `u`; the remaining factors cancel
  except the middle matrices; and for a function `F` of absolute value one
  whose Walsh support lies in one weight `n`,
  `Σ_{w, w'} z^{|w + w'|} F(w) conj F(w') = 2^e (1 + z)^{e − n} (1 − z)^n`.
* `realOppositeDiamond_labelIsoPump_of_factorForm`: the display for the
  factor form of Lemma 35.3 (`FactorForm`), whose matrices `B_{gg'}` are
  graded; here the middle matrices are `γ A B γ`.
* `isoPump_eq_labelIsoPump`: for a separated chart the pump `labelIsoPump`
  is the isotropic pump `isoPump` of the chart.
-/

noncomputable section

namespace SymPlGH.Paper.IsotropicDiamondFactorForm

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators ComplexConjugate Matrix

/-! ### Isotropic sums of homogeneous functions of absolute value one -/

section Cube

variable {e : ℕ}

theorem hamming_eq_zero_iff (x : Cube e) : hamming x = 0 ↔ x = 0 := by
  unfold hamming
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext c
    by_contra hc
    exact h (Finset.mem_univ c) hc
  · rintro rfl c _ hc
    exact hc rfl

theorem zero_pow_hamming (y y' : Cube e) :
    (0 : ℂ) ^ hamming (y + y') = if y = y' then 1 else 0 := by
  by_cases h : y = y'
  · subst h
    rw [cube_add_self, (hamming_eq_zero_iff 0).mpr rfl, ite_eq_left rfl, pow_zero]
  · rw [ite_eq_right h]
    apply zero_pow
    rw [Ne, hamming_eq_zero_iff, cube_add_eq_zero_iff]
    exact h

theorem lam_zero (r : ℕ) : lam e r 0 = 1 := by
  simp [lam]

/-- **Parseval**: `Σ_v |f̂(v)|² = 2^e Σ_y |f(y)|²`. -/
theorem sum_wcoef_mul_star (w : Cube e → ℂ) :
    ∑ v, wcoef w v * star (wcoef w v) = (2 : ℂ) ^ e * ∑ y, w y * star (w y) := by
  have h := quad_walsh w 0
  simp only [zero_pow_hamming, lam_zero, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ two_pow_ne_zero, one_mul]

/-- For a function `F` of absolute value one whose Walsh support consists of
vectors of weight `n`,
`Σ_{w, w'} z^{|w + w'|} F(w) conj F(w') = 2^e (1 + z)^{e − n} (1 − z)^n`. -/
theorem isotropic_sum_of_isHom {n : ℕ} (w : Cube e → ℂ) (hw : IsHom n w)
    (hunit : ∀ y, w y * star (w y) = 1) (z : ℂ) :
    ∑ y, ∑ y', z ^ hamming (y + y') * (w y * star (w y')) = (2 : ℂ) ^ e * lam e n z := by
  rw [quad_walsh]
  have hv : ∀ v : Cube e, lam e (hamming v) z * (wcoef w v * star (wcoef w v)) =
      lam e n z * (wcoef w v * star (wcoef w v)) := by
    intro v
    by_cases hn : hamming v = n
    · rw [hn]
    · rw [hw v hn]; simp
  simp only [hv, ← Finset.mul_sum, sum_wcoef_mul_star, hunit, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (Cube e) : ℂ) = (2 : ℂ) ^ e := by
    simp [Cube, ZMod.card]
  rw [hc]
  field_simp [two_pow_ne_zero]

end Cube

/-! ### The isotropic pump in a labelling of the indices -/

section Labelled

variable {n h s e : ℕ} (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h)

/-- **The isotropic pump** `N^{(z)}` in a labelling `a = (g, p, s, k)` of the
indices: `N^{(z)}(a, a') = h⁻¹ [g = g', p = p'] z^{|s + s'|}`. -/
def labelIsoPump (z : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun a a' =>
  if (label a).1 = (label a').1 ∧ (label a).2.1 = (label a').2.1 then
    (h : ℝ)⁻¹ * z ^ hamming ((label a).2.2.1 + (label a').2.2.1) else 0

theorem labelIsoPump_symm (z : ℝ) (g : Fin h) (p : Fin s) (x : Cube e) (k : Fin h)
    (g' : Fin h) (p' : Fin s) (x' : Cube e) (k' : Fin h) :
    labelIsoPump label z (label.symm (g, p, x, k)) (label.symm (g', p', x', k')) =
      if g = g' ∧ p = p' then (h : ℝ)⁻¹ * z ^ hamming (x + x') else 0 := by
  simp only [labelIsoPump, Equiv.apply_symm_apply]

theorem sum_label (f : Fin n → ℂ) :
    ∑ a, f a = ∑ g, ∑ p, ∑ x, ∑ k, f (label.symm (g, p, x, k)) := by
  rw [← Equiv.sum_comp label.symm]
  simp only [Fintype.sum_prod_type]

theorem card_eq_of_label (lab : Fin n ≃ Fin h × Fin s × Cube e × Fin h) :
    n = h * h * s * 2 ^ e := by
  have := Fintype.card_congr lab
  simp only [Fintype.card_fin, Fintype.card_prod, Cube, Fintype.card_fun, ZMod.card] at this
  rw [this]
  ring

/-- **The saturated form of the proof of Lemma 35.3**, at the two saturated
partitions: in the labelling `a = (g, X, k)` with `X = (p, s)`,
`H((g, X, k), (g', X', k')) = C_{gg'}(X, X') u_{gX;g'}(k) u_{g'X';g}(k')`,
where the middle matrices `C_{gg'}` have entries of absolute value one and
`C_{g'g} = C_{gg'}ᵀ`, and each `u_{gX}` (rows `k`, columns `g'`) has entries
of absolute value one and orthogonal rows. -/
structure SaturatedForm (H : Matrix (Fin n) (Fin n) ℂ) where
  C : Fin h → Fin h → Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ
  u : Fin h → Fin s × Cube e → Matrix (Fin h) (Fin h) ℂ
  form : ∀ a a', H a a' =
    C (label a).1 (label a').1 ((label a).2.1, (label a).2.2.1) ((label a').2.1, (label a').2.2.1) *
      u (label a).1 ((label a).2.1, (label a).2.2.1) (label a).2.2.2 (label a').1 *
      u (label a').1 ((label a').2.1, (label a').2.2.1) (label a').2.2.2 (label a).1
  C_unit : ∀ g g' X X', star (C g g' X X') * C g g' X X' = 1
  C_transpose : ∀ g g', C g' g = (C g g')ᵀ
  u_unit : ∀ g X k g', star (u g X k g') * u g X k g' = 1
  u_hadamard : ∀ g X, u g X * (u g X)ᴴ = (h : ℂ) • 1

variable {label} {H : Matrix (Fin n) (Fin n) ℂ}

/-- The middle matrices are **graded in the bits**: for all `X = (p, s)`,
`X' = (p', s')` and every residual label `p₁`, the Walsh support of
`w ↦ C_{gg''}(X, (p₁, w)) conj C_{gg''}(X', (p₁, w))` consists of vectors of
weight `|s + s'|`. -/
def SaturatedForm.Graded (F : SaturatedForm label H) : Prop :=
  ∀ g g'' (X X' : Fin s × Cube e) (p₁ : Fin s),
    IsHom (hamming (X.2 + X'.2)) fun w => F.C g g'' X (p₁, w) * star (F.C g g'' X' (p₁, w))

namespace SaturatedForm

variable (F : SaturatedForm label H)

theorem form_symm (g : Fin h) (p : Fin s) (x : Cube e) (k : Fin h)
    (g' : Fin h) (p' : Fin s) (x' : Cube e) (k' : Fin h) :
    H (label.symm (g, p, x, k)) (label.symm (g', p', x', k')) =
      F.C g g' (p, x) (p', x') * F.u g (p, x) k g' * F.u g' (p', x') k' g := by
  rw [F.form]
  simp only [Equiv.apply_symm_apply]

/-- The columns of each `u_{gX}` are orthogonal. -/
theorem u_col_orth (g : Fin h) (X : Fin s × Cube e) (a b : Fin h) :
    ∑ k, conj (F.u g X k a) * F.u g X k b = if a = b then (h : ℂ) else 0 := by
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos g).ne'
  have h1 : (((h : ℂ)⁻¹) • F.u g X) * (F.u g X)ᴴ = 1 := by
    rw [Matrix.smul_mul, F.u_hadamard, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.mul_smul] at h2
  have h3 : (F.u g X)ᴴ * F.u g X = (h : ℂ) • 1 := by
    have := congrArg (fun M => (h : ℂ) • M) h2
    simp only [smul_smul, mul_inv_cancel₀ hh, one_smul] at this
    exact this
  have := congrFun (congrFun h3 a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [← this]
  rfl

/-- One term of the diamond. -/
def term (j l a b : Fin n) : ℂ := H a j * star (H b j) * star (H a l * star (H b l))

/-- The diamond of `N^{(z)}` as a sum over the components. -/
theorem diamond_sum (z : ℝ) (j l : Fin n) :
    oppositeDiamond H (labelIsoPump label z) j l =
      ∑ g₁, ∑ p₁, ∑ y, ∑ y', ∑ c, ∑ c', ((h : ℂ)⁻¹ * (z : ℂ) ^ hamming (y + y')) *
        term (H := H) j l (label.symm (g₁, p₁, y, c)) (label.symm (g₁, p₁, y', c')) := by
  rw [oppositeDiamond_apply, sum_label label]
  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun p₁ _ =>
    Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_label label]
  rw [Finset.sum_eq_single g₁]
  · rw [Finset.sum_eq_single p₁]
    · refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [labelIsoPump_symm, ite_eq_left ⟨rfl, rfl⟩]
      simp only [term]
      push_cast
      ring
    · intro p₂ _ hp
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun c' _ => ?_
      rw [labelIsoPump_symm, ite_eq_right (fun h => hp h.2.symm)]
      simp
    · simp
  · intro g₂ _ hg
    refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    rw [labelIsoPump_symm, ite_eq_right (fun h => hg h.1.symm)]
    simp
  · simp

theorem term_symm (g₁ : Fin h) (p₁ : Fin s) (y y' : Cube e) (c c' : Fin h)
    (g : Fin h) (p : Fin s) (x : Cube e) (k : Fin h)
    (g' : Fin h) (p' : Fin s) (x' : Cube e) (k' : Fin h) :
    term (H := H) (label.symm (g, p, x, k)) (label.symm (g', p', x', k'))
        (label.symm (g₁, p₁, y, c)) (label.symm (g₁, p₁, y', c')) =
      (F.u g₁ (p₁, y) c g * conj (F.u g₁ (p₁, y) c g')) *
        (conj (F.u g₁ (p₁, y') c' g) * F.u g₁ (p₁, y') c' g') *
        (F.C g₁ g (p₁, y) (p, x) * conj (F.C g₁ g (p₁, y') (p, x)) *
          conj (F.C g₁ g' (p₁, y) (p', x')) * F.C g₁ g' (p₁, y') (p', x') *
          (F.u g (p, x) k g₁ * conj (F.u g (p, x) k g₁)) *
          (conj (F.u g' (p', x') k' g₁) * F.u g' (p', x') k' g₁)) := by
  simp only [term, F.form_symm, Complex.star_def, map_mul, Complex.conj_conj]
  ring

theorem u_mul_conj (g : Fin h) (X : Fin s × Cube e) (k g' : Fin h) :
    F.u g X k g' * conj (F.u g X k g') = 1 := by
  rw [mul_comm, ← Complex.star_def, F.u_unit]

theorem conj_mul_u (g : Fin h) (X : Fin s × Cube e) (k g' : Fin h) :
    conj (F.u g X k g') * F.u g X k g' = 1 := by
  rw [← Complex.star_def, F.u_unit]

theorem sum_sum_factor (κ Z : ℂ) (Xf Yf : Fin h → ℂ) :
    ∑ c, ∑ c', κ * (Xf c * Yf c' * Z) = κ * Z * (∑ c, Xf c) * (∑ c', Yf c') := by
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The diamond of `N^{(z)}`**, complex form, at labelled indices. -/
theorem oppositeDiamond_labelIsoPump (hF : F.Graded) (z : ℝ)
    (g : Fin h) (p : Fin s) (x : Cube e) (k : Fin h)
    (g' : Fin h) (p' : Fin s) (x' : Cube e) (k' : Fin h) :
    oppositeDiamond H (labelIsoPump label z) (label.symm (g, p, x, k))
        (label.symm (g', p', x', k')) =
      if g = g' then (n : ℂ) * lam e (hamming (x + x')) z else 0 := by
  rw [diamond_sum]
  simp only [term_symm F, sum_sum_factor]
  have hX : ∀ g₁ (Y : Fin s × Cube e), ∑ c, F.u g₁ Y c g * conj (F.u g₁ Y c g') =
      if g' = g then (h : ℂ) else 0 := by
    intro g₁ Y
    rw [← u_col_orth F g₁ Y g' g]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hY : ∀ g₁ (Y : Fin s × Cube e), ∑ c', conj (F.u g₁ Y c' g) * F.u g₁ Y c' g' =
      if g = g' then (h : ℂ) else 0 := fun g₁ Y => u_col_orth F g₁ Y g g'
  simp only [hX, hY]
  by_cases hg : g = g'
  · subst hg
    simp only [ite_true, u_mul_conj, conj_mul_u, mul_one]
    set W : Fin h → Fin s → Cube e → ℂ := fun g₁ p₁ w =>
      F.C g g₁ (p, x) (p₁, w) * star (F.C g g₁ (p', x') (p₁, w)) with hW
    have hT : ∀ g₁ p₁ y y', F.C g₁ g (p₁, y) (p, x) * conj (F.C g₁ g (p₁, y') (p, x)) *
        conj (F.C g₁ g (p₁, y) (p', x')) * F.C g₁ g (p₁, y') (p', x') =
        W g₁ p₁ y * star (W g₁ p₁ y') := by
      intro g₁ p₁ y y'
      simp only [hW, F.C_transpose g g₁, Matrix.transpose_apply, Complex.star_def, map_mul,
        Complex.conj_conj]
      ring
    have hunit : ∀ g₁ p₁ w, W g₁ p₁ w * star (W g₁ p₁ w) = 1 := by
      intro g₁ p₁ w
      have e1 : W g₁ p₁ w * star (W g₁ p₁ w) =
          (star (F.C g g₁ (p, x) (p₁, w)) * F.C g g₁ (p, x) (p₁, w)) *
            (star (F.C g g₁ (p', x') (p₁, w)) * F.C g g₁ (p', x') (p₁, w)) := by
        simp only [hW, star_mul, star_star]
        ring
      rw [e1, F.C_unit, F.C_unit, one_mul]
    have hl : ∀ g₁ p₁, ∑ y, ∑ y', (h : ℂ)⁻¹ * (z : ℂ) ^ hamming (y + y') *
        (F.C g₁ g (p₁, y) (p, x) * conj (F.C g₁ g (p₁, y') (p, x)) *
          conj (F.C g₁ g (p₁, y) (p', x')) * F.C g₁ g (p₁, y') (p', x')) *
        (h : ℂ) * (h : ℂ) = (h : ℂ) * ((2 : ℂ) ^ e * lam e (hamming (x + x')) z) := by
      intro g₁ p₁
      rw [← isotropic_sum_of_isHom (W g₁ p₁) (hF g g₁ (p, x) (p', x') p₁) (hunit g₁ p₁)
        (z : ℂ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [hT]
      have := (Fin.pos g).ne'
      field_simp
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hord : (n : ℂ) = (h : ℂ) * h * s * 2 ^ e := by
      exact_mod_cast card_eq_of_label label
    rw [hord]
    ring
  · simp only [ite_eq_right hg, ite_eq_right (Ne.symm hg), mul_zero, Finset.sum_const_zero]

/-- **The diamond of the isotropic pump from the saturated form** (real form):
if the middle matrices are graded, then for every real `z` and all indices
`a = (g, p, s, k)`, `a' = (g', p', s', k')`,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`,
with `m` the number of indices. -/
theorem realOppositeDiamond_labelIsoPump_of_saturatedForm (hF : F.Graded) (z : ℝ)
    (a a' : Fin n) :
    realOppositeDiamond H (labelIsoPump label z) a a' =
      if (label a).1 = (label a').1 then
        (n : ℝ) * ((1 + z) ^ (e - hamming ((label a).2.2.1 + (label a').2.2.1)) *
          (1 - z) ^ hamming ((label a).2.2.1 + (label a').2.2.1))
      else 0 := by
  obtain ⟨⟨g, p, x, k⟩, rfl⟩ : ∃ t, label.symm t = a := ⟨label a, by simp⟩
  obtain ⟨⟨g', p', x', k'⟩, rfl⟩ : ∃ t, label.symm t = a' := ⟨label a', by simp⟩
  unfold realOppositeDiamond
  rw [oppositeDiamond_labelIsoPump F hF, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  split_ifs
  · simp only [lam]
    rw [show (n : ℂ) * ((1 + (z : ℂ)) ^ (e - hamming (x + x')) * (1 - (z : ℂ)) ^
        hamming (x + x')) = ((n * ((1 + z) ^ (e - hamming (x + x')) *
          (1 - z) ^ hamming (x + x')) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · simp

end SaturatedForm

end Labelled

/-! ### The factor form of Lemma 35.3 -/

section FactorForm

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem star_mul_four (a b c d : ℂ) :
    star (a * b * c * d) * (a * b * c * d) =
      (star a * a) * (star b * b) * (star c * c) * (star d * d) := by
  simp only [star_mul]
  ring

/-- The factor form of Lemma 35.3 gives the saturated form, with the middle
matrices `C_{gg'}(X, X') = γ_{gg'}(X) A_{gg'}(p, p') B_{gg'}(s, s') γ_{g'g}(X')`
and the matrices `u_{gX} = U_{gX}`. -/
def saturatedFormOfFactorForm (F : FactorForm P L X) : SaturatedForm F.label L.core where
  C g g' Y Y' := F.γ g g' Y * F.A g g' Y.1 Y'.1 * F.B g g' Y.2 Y'.2 * F.γ g' g Y'
  u := F.U
  form a a' := F.factor a a'
  C_unit g g' Y Y' := by
    show star (F.γ g g' Y * F.A g g' Y.1 Y'.1 * F.B g g' Y.2 Y'.2 * F.γ g' g Y') *
      (F.γ g g' Y * F.A g g' Y.1 Y'.1 * F.B g g' Y.2 Y'.2 * F.γ g' g Y') = 1
    rw [star_mul_four, F.γ_unit, F.A_unit, F.B_unit, F.γ_unit]
    ring
  C_transpose g g' := by
    funext Y' Y
    show F.γ g' g Y' * F.A g' g Y'.1 Y.1 * F.B g' g Y'.2 Y.2 * F.γ g g' Y =
      F.γ g g' Y * F.A g g' Y.1 Y'.1 * F.B g g' Y.2 Y'.2 * F.γ g' g Y'
    rw [F.A_transpose g g', F.B_transpose g g']
    simp only [Matrix.transpose_apply]
    ring
  u_unit := F.U_unit
  u_hadamard := F.U_hadamard

/-- The middle matrices of the factor form are graded, because the matrices
`B_{gg'}` are. -/
theorem saturatedFormOfFactorForm_graded (F : FactorForm P L X) :
    (saturatedFormOfFactorForm F).Graded := by
  intro g g'' Y Y' p₁
  set S := saturatedFormOfFactorForm F with hS
  have hfun : (fun w => S.C g g'' Y (p₁, w) * star (S.C g g'' Y' (p₁, w))) = fun w =>
      (F.γ g g'' Y * F.A g g'' Y.1 p₁ * star (F.γ g g'' Y' * F.A g g'' Y'.1 p₁)) *
        (F.B g g'' Y.2 w * star (F.B g g'' Y'.2 w)) := by
    funext w
    have hu := F.γ_unit g'' g (p₁, w)
    simp only [hS, saturatedFormOfFactorForm, star_mul]
    linear_combination (F.γ g g'' Y * F.A g g'' Y.1 p₁ * F.B g g'' Y.2 w *
      star (F.B g g'' Y'.2 w) * star (F.A g g'' Y'.1 p₁) * star (F.γ g g'' Y')) * hu
  rw [hfun]
  intro v hv
  rw [wcoef_smul, F.B_graded g g'' Y.2 Y'.2 v hv, mul_zero]

/-- **The diamond of the isotropic pump from the factor form of Lemma 35.3**:
for every real `z` and all indices `a = (g, p, s, k)`, `a' = (g', p', s', k')`
in the labelling of the factor form,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem realOppositeDiamond_labelIsoPump_of_factorForm (F : FactorForm P L X) (z : ℝ)
    (a a' : Fin L.order) :
    realOppositeDiamond L.core (labelIsoPump F.label z) a a' =
      if (F.label a).1 = (F.label a').1 then
        (L.order : ℝ) * ((1 + z) ^ (F.e - hamming ((F.label a).2.2.1 + (F.label a').2.2.1)) *
          (1 - z) ^ hamming ((F.label a).2.2.1 + (F.label a').2.2.1))
      else 0 :=
  (saturatedFormOfFactorForm F).realOppositeDiamond_labelIsoPump_of_saturatedForm
    (saturatedFormOfFactorForm_graded F) z a a'

/-- For a separated chart, `labelIsoPump` in the labelling of the chart is the
isotropic pump of the chart. -/
theorem isoPump_eq_labelIsoPump (C : SeparatedChart P L X) (z : ℝ) :
    IsotropicDiamond.isoPump C z = labelIsoPump C.label z := rfl

end FactorForm

end SymPlGH.Paper.IsotropicDiamondFactorForm
