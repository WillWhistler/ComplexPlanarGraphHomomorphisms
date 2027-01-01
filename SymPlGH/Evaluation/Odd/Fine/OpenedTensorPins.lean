module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The opened tensor product of two pin-diagonal maps, entry by entry

Lemma 13.19 (the opened tensor product: the reference passes the first factor before the second map
acts), Lemma 15.17.

For pin-diagonal readings `g` (of the second factor) and `r` (of the first), the entry of `ltensorMat c g * rtensorMat r
Y` between the pins `p`, `p'` is a sum over the pins `x` reached after the passage `c` of the first factor:
`Σ_x (K_(p p' x) r_(p')) (a, s) · g_x (b, y)`, with `K_(p p' x)(a, a₁) = Σ_z conj c((z, x), (p, a)) c((z, x), (p', a₁))`
(`ltensorMat_mul_rtensorMat_apply`). At `p = p'` this is a sum of Kronecker products over `x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z Zs : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [Fintype Zs]

/-- The pin kernel of a passage of the reference past the first factor:
`Σ_z conj c((z, x), (p, a)) c((z, x), (p', a₁))`. -/
def pinKernel (c : Matrix (Z × X) (X × Z) ℂ) (p p' x : X) : Matrix Z Z ℂ :=
  fun a a₁ => ∑ z, star (c (z, x) (p, a)) * c (z, x) (p', a₁)

set_option linter.unusedSimpArgs false in
/-- The entry of the opened left tensor product of a pin-diagonal map. -/
theorem ltensorMat_apply_pinDiag (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) (p p' : X) (a a₁ : Z) (b : Y') (y : Y) :
    ltensorMat c g (p, (a, b)) (p', (a₁, y)) = ∑ x, pinKernel c p p' x a a₁ * g (x, b) (x, y) := by
  unfold ltensorMat passInMat pinKernel
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun x₂ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
  rw [Finset.sum_eq_single x₁ (fun x₃ _ h => by rw [hg x₃ x₁ b y h, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  ring

/-- **The opened tensor product of two pin-diagonal maps, entry by entry.** -/
theorem ltensorMat_mul_rtensorMat_apply (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (r : Matrix (X × Z) (X × Zs) ℂ) (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0)
    (hr : ∀ x x' u w, x ≠ x' → r (x, u) (x', w) = 0) (p p' : X) (a : Z) (b : Y') (s : Zs) (y : Y) :
    (ltensorMat c g * rtensorMat r Y) (p, (a, b)) (p', (s, y)) =
      ∑ x, (pinKernel c p p' x * Matrix.of fun a₁ s' => r (p', a₁) (p', s')) a s * g (x, b) (x, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p'
    (fun x₁ _ h => Finset.sum_eq_zero fun w _ => by
      simp only [rtensorMat, Matrix.of_apply, hr x₁ p' w.1 s h, zero_mul, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_prod_type]
  simp only [rtensorMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ltensorMat_apply_pinDiag c g hg, Finset.sum_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a₁ _ => ?_
  ring

end SymPlGH.Evaluation.Odd.Fine
