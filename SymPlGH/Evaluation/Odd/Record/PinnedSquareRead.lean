module

public import SymPlGH.Evaluation.Odd.Fine.BankTransport

/-!
# A square with a whiskered side read at the pins (Lemmas 13.19 and 15.17)

Lemma 13.19 (for a word the passages are taken letter by letter), Lemma 13.25 (the tensor rule: the second branch
is moved past `F(Y)` by `χ_Y`), Lemma 15.17.

A map `Z ◁ θ` is read at the pins as `ltensorMat c Θ = Πᴴ (1_Z ⊗ Θ) Π`, the reading `Θ` of `θ` carried past `Z` by
the passage `c` of the pins through `Z`. For a unitary passage `Π Πᴴ = 1`, so a square
`G · ltensorMat c Θ = R` becomes `(G Πᴴ)(1_Z ⊗ Θ) = R Πᴴ` (`mul_ltensorMat_eq_moved`). When `G`, `Θ` and `R` are
block diagonal in the pins, this is the law at every
pin `s`, every coordinate `z` of `Z` and every pin `t` of `Θ` (`pinned_square_blocks`):

  `∑ h, c̄((z, t), (s, h)) • (G_(s, h) Θ_t) = ∑ h, c̄((z, t), (s, h)) • R_(s, h)`,

with `G_(s, h)` and `R_(s, h)` the blocks of `G` and `R` at the pin `s` and the coordinate `h` of `Z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z W : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The reading carried past `Z`, followed by the inverse passage**, is the inverse passage followed by
`1_Z ⊗ g`. -/
theorem ltensorMat_mul_passInMat_adj (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (g : Matrix (X × Y') (X × Y) ℂ) :
    ltensorMat c g * (passInMat c Y)ᴴ = (passInMat c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ g) := by
  unfold ltensorMat
  rw [Matrix.mul_assoc, passInMat_mul_adj c hc, Matrix.mul_one]

/-- **A square with a side carried past `Z`, with the passage moved to the other side.** -/
theorem mul_ltensorMat_eq_moved (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (G : Matrix (X × W) (X × (Z × Y')) ℂ) (Θ : Matrix (X × Y') (X × Y) ℂ) (R : Matrix (X × W) (X × (Z × Y)) ℂ)
    (h : G * ltensorMat c Θ = R) :
    G * (passInMat c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Θ) = R * (passInMat c Y)ᴴ := by
  rw [← h, Matrix.mul_assoc G (ltensorMat c Θ), ltensorMat_mul_passInMat_adj c hc, ← Matrix.mul_assoc]

/-- **A square with a side carried past `Z`, read at the pins** (Lemmas 13.19 and 15.17): for block diagonal `G`, `Θ`,
`R` with `G · ltensorMat c Θ = R` and a unitary passage `c`, at every pin `s`, coordinate `z` of `Z` and pin `t`,
`∑ h, c̄((z, t), (s, h)) • (G_(s, h) Θ_t) = ∑ h, c̄((z, t), (s, h)) • R_(s, h)`. -/
theorem pinned_square_blocks (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (G : Matrix (X × W) (X × (Z × Y')) ℂ) (Θ : Matrix (X × Y') (X × Y) ℂ) (R : Matrix (X × W) (X × (Z × Y)) ℂ)
    (hG : ∀ s s' w u, s ≠ s' → G (s, w) (s', u) = 0) (hΘ : ∀ s s' w u, s ≠ s' → Θ (s, w) (s', u) = 0)
    (hR : ∀ s s' w u, s ≠ s' → R (s, w) (s', u) = 0) (h : G * ltensorMat c Θ = R) (s : X) (z : Z) (t : X) :
    ∑ k, star (c (z, t) (s, k)) • ((Matrix.of fun w y' => G (s, w) (s, (k, y'))) *
        Matrix.of fun y' y => Θ (t, y') (t, y) : Matrix W Y ℂ) =
      ∑ k, star (c (z, t) (s, k)) • Matrix.of fun w y => R (s, w) (s, (k, y)) := by
  have hm := mul_ltensorMat_eq_moved c hc G Θ R h
  ext w y
  have e := congrFun (congrFun hm (s, w)) (z, (t, y))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, passInMat, of_apply,
    kroneckerMap_apply, Matrix.one_apply] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, of_apply, smul_eq_mul]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, star_zero, apply_ite star,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  rw [Fintype.sum_eq_single z (fun x hx => by simp [hx]), Fintype.sum_eq_single t
    (fun x hx => Finset.sum_eq_zero fun x₂ _ => by simp [hΘ x t x₂ y hx]), Fintype.sum_eq_single s
    (fun x hx => Finset.sum_eq_zero fun k _ => by rw [hR s x w _ (Ne.symm hx), zero_mul])] at e
  simp only [ite_true] at e
  have hin : ∀ x₂, (∑ x₃, ∑ x₄, G (s, w) (x₃, x₄, x₂) * star (c (z, t) (x₃, x₄))) =
      ∑ x₄, G (s, w) (s, x₄, x₂) * star (c (z, t) (s, x₄)) := fun x₂ =>
    Fintype.sum_eq_single s fun x hx => Finset.sum_eq_zero fun k _ => by rw [hG s x w _ (Ne.symm hx), zero_mul]
  simp only [hin] at e
  calc _ = ∑ x₂, (∑ k, G (s, w) (s, k, x₂) * star (c (z, t) (s, k))) * Θ (t, x₂) (t, y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [e]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Evaluation.Odd.Fine
