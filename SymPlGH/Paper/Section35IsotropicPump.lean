module

public import SymPlGH.Paper.IsotropicDiamond

/-!
# The diamond of the isotropic pump at every complex number (Lemma 35.4)

Lemma 35.4 of the paper at every complex `z`. For a matrix `S` on indices with complex entries,
the diamond is `◇(S)(a, a') = ∑_{y, y'} S(y, y') H(y, a) conj H(y', a) conj H(y, a') H(y', a')`
(`diamondC`; for a real `S` it is `oppositeDiamond`, `diamondC_ofReal`). In the coordinates of a
separated chart the isotropic pump `N^{(z)}(a, a') = h⁻¹ [g = g', p = p'] z^{|s + s'|}` is
defined for every complex `z` (`isoPumpC`; at real `z` it is `IsotropicDiamond.isoPump`), and

* `diamondC_isoPumpC`: for every complex `z` and all indices `a = (g, p, s, k)`,
  `a' = (g', p', s', k')`, `◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`;
* `diamondC_isoPumpC_ising`: for `z ≠ −1`, on each outer part, it is `m (1 + z)^e` times the
  Ising product in the bit vectors all of whose couplings are `(1 − z)/(1 + z)`;
* `diamondC_isoPumpC_hamming`: for every `z` it depends on two indices of one outer part only
  through the number of bits in which their bit vectors differ;
* `isotropicDiamondC`: the statement with its hypotheses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsotropicComplex

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Paper.SignGauge SymPlGH.Paper.IsotropicDiamond
open scoped BigOperators ComplexConjugate

section Diamond

variable {C : Type} [Fintype C]

/-- **The diamond of a complex matrix on indices.** -/
def diamondC (H : Matrix C C ℂ) (S : Matrix C C ℂ) : Matrix C C ℂ := fun j l =>
  ∑ a, ∑ b, S a b * (H a j * star (H b j)) * star (H a l * star (H b l))

/-- At a real matrix the diamond is `oppositeDiamond`. -/
theorem diamondC_ofReal (H : Matrix C C ℂ) (S : Matrix C C ℝ) :
    diamondC H (S.map (↑)) = oppositeDiamond H S := by
  ext j l
  rw [oppositeDiamond_apply]
  rfl

theorem diamondC_signGauge {γ : C → ℂ} (hγ : IsSignVector γ) (H : Matrix C C ℂ)
    (S : Matrix C C ℂ) : diamondC (signGaugeMatrix γ H) S = diamondC H S := by
  ext j l
  simp only [diamondC]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [signGaugeMatrix]
  rcases hγ a with ha | ha <;> rcases hγ b with hb | hb <;> rcases hγ j with hj | hj <;>
    rcases hγ l with hl | hl <;> simp only [ha, hb, hj, hl, star_mul', star_neg, star_one] <;> ring

end Diamond

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The isotropic pump at a complex number** in the coordinates of the chart. -/
def isoPumpC (z : ℂ) : Matrix (Fin L.order) (Fin L.order) ℂ := fun u v =>
  if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 then
    (C.h : ℂ)⁻¹ * z ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1) else 0

/-- At a real number it is the isotropic pump. -/
theorem isoPumpC_ofReal (z : ℝ) : isoPumpC C z = (isoPump C z).map (↑) := by
  ext u v
  simp only [isoPumpC, isoPump, Matrix.map_apply]
  split_ifs <;> push_cast <;> rfl

theorem isoPumpC_colour (z : ℂ) (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (c : Fin C.h)
    (l' : Fin C.h) (r' : Fin C.s) (y' : Cube C.e) (c' : Fin C.h) :
    isoPumpC C z (colour C l r y c) (colour C l' r' y' c') =
      if l = l' ∧ r = r' then (C.h : ℂ)⁻¹ * z ^ hamming (y + y') else 0 := by
  simp only [isoPumpC, label_colour]

/-- The diamond of `N^{(z)}` as a sum over the components. -/
theorem diamondC_sum (z : ℂ) (u v : Fin L.order) :
    diamondC (gcoreM C) (isoPumpC C z) u v =
      ∑ l, ∑ r, ∑ y, ∑ y', ∑ c, ∑ c', ((C.h : ℂ)⁻¹ * z ^ hamming (y + y')) *
        term C u v (colour C l r y c) (colour C l r y' c') := by
  simp only [diamondC]
  rw [sum_label C]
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

/-- **The diamond of `N^{(z)}` at chart labels, for every complex `z`.** -/
theorem diamondC_isoPumpC_colour (z : ℂ) (g : Fin C.h) (p : Fin C.s) (s : Cube C.e)
    (k : Fin C.h) (g' : Fin C.h) (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) :
    diamondC L.core (isoPumpC C z) (colour C g p s k) (colour C g' p' s' k') =
      if g = g' then (L.order : ℂ) * lam C.e (hamming (s + s')) z else 0 := by
  rw [← diamondC_signGauge (gauge_isSignVector C) L.core, gcoreM_eq, diamondC_sum]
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

/-- **Lemma 35.4, the display, at every complex `z`**: for all indices `a = (g, p, s, k)` and
`a' = (g', p', s', k')`, `◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem diamondC_isoPumpC (z : ℂ) (u v : Fin L.order) :
    diamondC L.core (isoPumpC C z) u v =
      if (C.label u).1 = (C.label v).1 then
        (L.order : ℂ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
          (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
      else 0 := by
  obtain ⟨⟨g, p, s, k⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨g', p', s', k'⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  have hu : C.label.symm (g, p, s, k) = colour C g p s k := rfl
  have hv : C.label.symm (g', p', s', k') = colour C g' p' s' k' := rfl
  rw [hu, hv, diamondC_isoPumpC_colour, label_colour, label_colour]
  rfl

/-- For `z ≠ −1`, on each outer part, the diamond of `N^{(z)}` is `m (1 + z)^e` times the Ising
product in the bit vectors with all couplings `(1 − z)/(1 + z)`. -/
theorem diamondC_isoPumpC_ising {z : ℂ} (hz : z ≠ -1) (u v : Fin L.order)
    (huv : (C.label u).1 = (C.label v).1) :
    diamondC L.core (isoPumpC C z) u v =
      (L.order : ℂ) * (1 + z) ^ C.e *
        ((1 - z) / (1 + z)) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1) := by
  rw [diamondC_isoPumpC, ite_eq_left huv]
  set n := hamming ((C.label u).2.2.1 + (C.label v).2.2.1)
  have hz1 : (1 + z) ≠ 0 := by
    intro h; apply hz; linear_combination h
  have hd : n ≤ C.e := hamming_le _
  have hsplit : (1 + z) ^ C.e = (1 + z) ^ (C.e - n) * (1 + z) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit, div_pow]
  field_simp

/-- For every complex `z`, the diamond of `N^{(z)}` depends on two indices of one outer part only
through the number of bits in which their bit vectors differ. -/
theorem diamondC_isoPumpC_hamming (z : ℂ) {u v u' v' : Fin L.order}
    (huv : (C.label u).1 = (C.label v).1) (huv' : (C.label u').1 = (C.label v').1)
    (hd : hamming ((C.label u).2.2.1 + (C.label v).2.2.1) =
      hamming ((C.label u').2.2.1 + (C.label v').2.2.1)) :
    diamondC L.core (isoPumpC C z) u v = diamondC L.core (isoPumpC C z) u' v' := by
  rw [diamondC_isoPumpC, diamondC_isoPumpC, ite_eq_left huv, ite_eq_left huv', hd]

/-- **Lemma 35.4 at every complex number.** At a sheet that is not hard, with unit diagonal and
order `m ≥ 2`, an extremal pump `X` has a separated chart, and for every complex `z` and all
indices `a = (g, p, s, k)`, `a' = (g', p', s', k')` in its coordinates,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem isotropicDiamondC (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    ∃ C : SeparatedChart P L X, ∀ (z : ℂ) (u v : Fin L.order),
      diamondC L.core (isoPumpC C z) u v =
        if (C.label u).1 = (C.label v).1 then
          (L.order : ℂ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
            (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
        else 0 := by
  obtain ⟨C⟩ := separatedChartTheorem P L hdiag hord nh X hX
  exact ⟨C, fun z u v => diamondC_isoPumpC C z u v⟩

end SymPlGH.Paper.IsotropicComplex
