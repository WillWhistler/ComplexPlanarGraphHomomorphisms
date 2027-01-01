module

public import SymPlGH.Paper.IsotropicDiamond
public import SymPlGH.Paper.Averaging.LimitAlgebra

/-!
# The diamond of `N^{(z)}` at every complex `z` (Lemma 35.4)

In the coordinates `(g, p, s, k)` of a separated chart of an extremal pump, the isotropic pump at a
complex number `z` is `N^{(z)}(a, a') = h⁻¹ [g = g', p = p'] z^{|s + s'|}` (`isoPumpC`), and its
diamond is `[g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}` (`complexDiamond_isoPumpC`).
For `z ≠ −1` it is, on each outer part, `m (1 + z)^e` times the Ising product in the bit vectors
all of whose couplings are `(1 − z)/(1 + z)`, and for every `z` it depends on the two bit vectors
only through the number of bits in which they differ.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.IsotropicDiamond

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Paper.SignGauge SymPlGH.Paper.Averaging
open scoped BigOperators ComplexConjugate

theorem complexDiamond_apply' {n : ℕ} (H S : Matrix (Fin n) (Fin n) ℂ) (j l : Fin n) :
    complexDiamond H S j l =
      ∑ a, ∑ b, S a b * (H a j * star (H b j)) * star (H a l * star (H b l)) := by
  simp only [complexDiamond, star_mul', Complex.star_def, Complex.conj_conj]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem complexDiamond_signGauge {n : ℕ} {γ : Fin n → ℂ} (hγ : IsSignVector γ)
    (H S : Matrix (Fin n) (Fin n) ℂ) :
    complexDiamond (signGaugeMatrix γ H) S = complexDiamond H S := by
  ext j l
  rw [complexDiamond_apply', complexDiamond_apply']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [signGaugeMatrix]
  rcases hγ a with ha | ha <;> rcases hγ b with hb | hb <;> rcases hγ j with hj | hj <;>
    rcases hγ l with hl | hl <;> simp only [ha, hb, hj, hl, star_mul', star_neg, star_one] <;> ring

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The isotropic pump at a complex number** `z`: `N^{(z)}(a, a') = h⁻¹ [g = g', p = p']
z^{|s + s'|}` in the coordinates of the chart. -/
def isoPumpC (z : ℂ) : Matrix (Fin L.order) (Fin L.order) ℂ := fun u v =>
  if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 then
    (C.h : ℂ)⁻¹ * z ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1) else 0

/-- At a real number the complex isotropic pump is the real one. -/
theorem isoPumpC_ofReal (z : ℝ) : isoPumpC C (z : ℂ) = (isoPump C z).map Complex.ofRealHom := by
  ext u v
  simp only [isoPumpC, isoPump, Matrix.map_apply]
  split_ifs <;> simp

theorem isoPumpC_colour (z : ℂ) (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (c : Fin C.h)
    (l' : Fin C.h) (r' : Fin C.s) (y' : Cube C.e) (c' : Fin C.h) :
    isoPumpC C z (colour C l r y c) (colour C l' r' y' c') =
      if l = l' ∧ r = r' then (C.h : ℂ)⁻¹ * z ^ hamming (y + y') else 0 := by
  simp only [isoPumpC, label_colour]

/-- The complex diamond of `N^{(z)}` as a sum over the components. -/
theorem complexDiamond_sum (z : ℂ) (u v : Fin L.order) :
    complexDiamond (gcoreM C) (isoPumpC C z) u v =
      ∑ l, ∑ r, ∑ y, ∑ y', ∑ c, ∑ c', ((C.h : ℂ)⁻¹ * z ^ hamming (y + y')) *
        term C u v (colour C l r y c) (colour C l r y' c') := by
  rw [complexDiamond_apply', sum_label C]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_label C]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [isoPumpC_colour, ite_eq_left ⟨rfl, rfl⟩]
      simp only [term, gcoreM]
      ring
    · intro r' _ hr
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun c' _ => ?_
      rw [isoPumpC_colour, ite_eq_right (fun h => hr h.2.symm)]
      simp
    · simp
  · intro l' _ hl
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    rw [isoPumpC_colour, ite_eq_right (fun h => hl h.1.symm)]
    simp
  · simp

/-- **The diamond of `N^{(z)}` at every complex `z`**, at chart labels. -/
theorem complexDiamond_isoPumpC_colour (z : ℂ) (g : Fin C.h) (p : Fin C.s) (s : Cube C.e)
    (k : Fin C.h) (g' : Fin C.h) (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) :
    complexDiamond L.core (isoPumpC C z) (colour C g p s k) (colour C g' p' s' k') =
      if g = g' then (L.order : ℂ) * lam C.e (hamming (s + s')) z else 0 := by
  rw [← complexDiamond_signGauge (gauge_isSignVector C) L.core, gcoreM_eq, complexDiamond_sum]
  simp only [term_colour, sum_sum_factor]
  have hX : ∀ l, ∑ c, C.U l c g * conj (C.U l c g') = if g' = g then (C.h : ℂ) else 0 := by
    intro l
    rw [← U_col_orth C l g' g]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hY : ∀ l, ∑ c', conj (C.U l c' g) * C.U l c' g' = if g = g' then (C.h : ℂ) else 0 :=
    fun l => U_col_orth C l g g'
  simp only [hX, hY]
  by_cases hg : g = g'
  · subst hg
    simp only [ite_true, rest_same]
    have hl : ∀ l, ∑ y, ∑ y', (C.h : ℂ)⁻¹ * z ^ hamming (y + y') *
        sgn (permPairing (C.perm l g) (y + y') (s + s')) * (C.h : ℂ) * (C.h : ℂ) =
        (C.h : ℂ) * ((2 : ℂ) ^ C.e * lam C.e (hamming (s + s')) z) := by
      intro l
      rw [← sum_sum_kernel_sgn (C.perm l g) (s + s') z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have := h_ne_zero C
      field_simp
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hord : (L.order : ℂ) = (C.h : ℂ) * C.h * C.s * 2 ^ C.e := by
      exact_mod_cast C.order_eq
    rw [hord]
    ring
  · simp only [ite_eq_right hg, ite_eq_right (Ne.symm hg), mul_zero, Finset.sum_const_zero]

/-- **The diamond of `N^{(z)}`** for every complex `z` and all indices
`a = (g, p, s, k)`, `a' = (g', p', s', k')`:
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem complexDiamond_isoPumpC (z : ℂ) (u v : Fin L.order) :
    complexDiamond L.core (isoPumpC C z) u v =
      if (C.label u).1 = (C.label v).1 then
        (L.order : ℂ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
          (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
      else 0 := by
  obtain ⟨⟨g, p, s, k⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨g', p', s', k'⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  have hu : C.label.symm (g, p, s, k) = colour C g p s k := rfl
  have hv : C.label.symm (g', p', s', k') = colour C g' p' s' k' := rfl
  rw [hu, hv, complexDiamond_isoPumpC_colour, label_colour, label_colour]
  rfl

/-- **Lemma 35.4 (the diamond of `N^{(z)}`).** If the problem is not `#P`-hard (with unit
diagonal and order `m ≥ 2`), an extremal pump has a separated chart in whose coordinates, for
every complex number `z` and all indices `a = (g, p, s, k)`, `a' = (g', p', s', k')`,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`; so that for `z ≠ −1`
the diamond is, on each outer part, `m (1 + z)^e` times the Ising product in the bit vectors all
of whose couplings are `(1 − z)/(1 + z)`, and for every `z` it depends on the two bit vectors only
through the number of bits in which they differ. -/
theorem lemma_35_4 (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    ∃ C : SeparatedChart P L X, ∀ z : ℂ,
      (∀ u v, complexDiamond L.core (isoPumpC C z) u v =
        if (C.label u).1 = (C.label v).1 then
          (L.order : ℂ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
            (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
        else 0) ∧
      (z ≠ -1 → ∀ u v, (C.label u).1 = (C.label v).1 →
        complexDiamond L.core (isoPumpC C z) u v =
          (L.order : ℂ) * (1 + z) ^ C.e *
            ∏ i, (if (C.label u).2.2.1 i = (C.label v).2.2.1 i then 1 else (1 - z) / (1 + z))) ∧
      (∀ u v u' v', (C.label u).1 = (C.label v).1 → (C.label u').1 = (C.label v').1 →
        hamming ((C.label u).2.2.1 + (C.label v).2.2.1) =
          hamming ((C.label u').2.2.1 + (C.label v').2.2.1) →
        complexDiamond L.core (isoPumpC C z) u v = complexDiamond L.core (isoPumpC C z) u' v') := by
  obtain ⟨C⟩ := separatedChartTheorem P L hdiag hord nh X hX
  refine ⟨C, fun z => ⟨complexDiamond_isoPumpC C z, fun hz u v huv => ?_,
    fun u v u' v' huv huv' hd => ?_⟩⟩
  · rw [complexDiamond_isoPumpC, ite_eq_left huv]
    set x := (C.label u).2.2.1
    set y := (C.label v).2.2.1
    have hz1 : (1 + z) ≠ 0 := fun h => hz (by linear_combination h)
    have hd := hamming_le (x + y)
    have hI : ∏ i, (if x i = y i then (1 : ℂ) else (1 - z) / (1 + z)) =
        ((1 - z) / (1 + z)) ^ hamming (x + y) := by
      simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        card_ne_eq_hamming]
    rw [hI, div_pow]
    have hsplit : (1 + z) ^ C.e = (1 + z) ^ (C.e - hamming (x + y)) * (1 + z) ^ hamming (x + y) := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hsplit]
    field_simp
  · rw [complexDiamond_isoPumpC, complexDiamond_isoPumpC, ite_eq_left huv, ite_eq_left huv', hd]

end SymPlGH.Paper.IsotropicDiamond
