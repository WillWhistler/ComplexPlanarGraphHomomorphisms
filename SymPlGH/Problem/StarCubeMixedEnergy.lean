module

public import SymPlGH.Problem.StarCubeMixedValue
public import SymPlGH.Problem.Flat.FlatPowerSums

/-!
# Saturation of the star-cube mixed energy

A double difference of unit phases has unit modulus. Its sum along
a third side attains the full norm precisely when all its terms
coincide. The zero increments provide a positive term at every
pair of pinned side colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {side₁ side₂ side₃ : AddSubgroup A}

omit [Fintype A] in
private theorem norm_mixedDifference_eq_one (w : A → ℂ) (unit : ∀ u, ‖w u‖ = 1) (a b u : A) :
    ‖mixedDifference w a b u‖ = 1 := by
  simp [mixedDifference, unit]

omit [Fintype A] in
private theorem mixedDifference_zero_zero (w : A → ℂ) (unit : ∀ u, ‖w u‖ = 1) (u : A) :
    mixedDifference w 0 0 u = 1 := by
  have normOne : w u * conj (w u) = 1 := by
    rw [Complex.mul_conj', unit]
    norm_num
  calc
    _ = (w u * conj (w u)) ^ 2 := by simp only [mixedDifference, add_zero]; ring
    _ = _ := by rw [normOne, one_pow]

/-- The term with both increments zero makes the energy positive. -/
theorem mixedEnergy_positive (w : A → ℂ) (unit : ∀ u, ‖w u‖ = 1) (a : side₁) (b : side₂) :
    0 < mixedEnergy side₁ side₂ side₃ w a b := by
  let f (p : side₁ × side₂) : ℝ := ‖∑ z : side₃,
    mixedDifference w (a.val - p.1.val) (2 • (p.2.val - b.val)) (2 • b.val - a.val - z.val)‖ ^ 2
  have bound : f (a, b) ≤ ∑ p, f p := Finset.single_le_sum (f := f)
    (fun p _ => sq_nonneg _) (Finset.mem_univ (a, b))
  have positive : 0 < f (a, b) := by
    simp only [f, sub_self, nsmul_zero, mixedDifference_zero_zero w unit, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have size : (0 : ℝ) < Fintype.card side₃ := by exact_mod_cast Fintype.card_pos (α := side₃)
    exact pow_pos size _
  exact (lt_of_lt_of_le positive bound).trans_eq (Fintype.sum_prod_type f)

/-- Full energy forces the double difference to be constant on
each third-side coset of the given pair of pinned positions. -/
theorem mixedDifference_eq_of_full_energy (w : A → ℂ) (unit : ∀ u, ‖w u‖ = 1)
    (card₁ : Fintype.card side₁ = Fintype.card side₃) (card₂ : Fintype.card side₂ = Fintype.card side₃)
    (a : side₁) (b : side₂)
    (energy : mixedEnergy side₁ side₂ side₃ w a b = (Fintype.card side₃ : ℝ) ^ 4)
    (u : side₁) (v : side₂) (z z' : side₃) :
    mixedDifference w (a.val - u.val) (2 • (v.val - b.val)) (2 • b.val - a.val - z.val) =
      mixedDifference w (a.val - u.val) (2 • (v.val - b.val)) (2 • b.val - a.val - z'.val) := by
  let term (p : side₁ × side₂) (t : side₃) :=
    mixedDifference w (a.val - p.1.val) (2 • (p.2.val - b.val)) (2 • b.val - a.val - t.val)
  let size := (Fintype.card side₃ : ℝ)
  let f (p : side₁ × side₂) := ‖∑ t, term p t‖ ^ 2
  have bound (p : side₁ × side₂) : f p ≤ size ^ 2 := by
    have normBound : ‖∑ t, term p t‖ ≤ size := calc
      _ ≤ ∑ t, ‖term p t‖ := norm_sum_le _ _
      _ = _ := by simp [term, size, norm_mixedDifference_eq_one w unit]
    exact pow_le_pow_left₀ (norm_nonneg _) normBound _
  have total : (∑ p, f p) = ∑ _ : side₁ × side₂, size ^ 2 := by
    rw [Fintype.sum_prod_type f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Nat.cast_mul, card₁, card₂]
    change mixedEnergy side₁ side₂ side₃ w a b = _
    rw [energy]
    dsimp only [size]
    ring
  have equal := (Finset.sum_eq_sum_iff_of_le (fun p _ => bound p)).mp total (u, v) (Finset.mem_univ _)
  have full : ‖∑ t, term (u, v) t‖ = size :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp equal
  exact eq_of_norm_sum_eq_card _ (fun _ => norm_mixedDifference_eq_one w unit _ _ _) full z z'

end SymPlGH.TwoSorted.StarCube
