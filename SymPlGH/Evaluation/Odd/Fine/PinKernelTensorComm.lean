module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins

/-!
# A pin-diagonal map natural for the pin kernels commutes with the opened left tensor product (Lemma 13.19)

Lemma 13.19 (a map of the opening is natural for the passages), Lemma 13.25 (the tensor rule: the second
factor moved past the first by the passage of the reference), Lemma 15.17 (old naturality of the reading).

For a pin-diagonal `r` on the pins and the coordinates of a word `Z` whose blocks commute with the pin kernels of the
passage `c` of the pins through `Z`, and a pin-diagonal `g`, the right tensor product of `r` commutes with the opened
left tensor product of `g`: `rtensorMat r Y' · ltensorMat c g = ltensorMat c g · rtensorMat r Y`
(`rtensorMat_mul_ltensorMat_comm`). A side `G` that absorbs `rtensorMat r` then carries the square
`G · ltensorMat c g · rtensorMat r = R` to `G · ltensorMat c g = R` (`mul_eq_of_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- **A pin-diagonal map natural for the pin kernels commutes with the opened left tensor product**:
`rtensorMat r Y' · ltensorMat c g = ltensorMat c g · rtensorMat r Y`. -/
theorem rtensorMat_mul_ltensorMat_comm (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (r : Matrix (X × Z) (X × Z) ℂ) (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0)
    (hr : ∀ x x' u w, x ≠ x' → r (x, u) (x', w) = 0)
    (hk : ∀ p p' x a s, ∑ b, r (p, a) (p, b) * pinKernel c p p' x b s =
      ∑ b, pinKernel c p p' x a b * r (p', b) (p', s)) :
    rtensorMat r Y' * ltensorMat c g = ltensorMat c g * rtensorMat r Y := by
  ext ⟨p, a, b⟩ ⟨p', s, y⟩
  rw [ltensorMat_mul_rtensorMat_apply c g r hg hr p p' a b s y, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun w _ => by
      simp only [rtensorMat, Matrix.of_apply, hr p q a w.1 (Ne.symm hq), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_prod_type]
  simp only [rtensorMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ltensorMat_apply_pinDiag c g hg]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e := congrArg (· * g (x, b) (x, y)) (hk p p' x a s)
  simp only [Finset.sum_mul] at e
  calc ∑ a₁, r (p, a) (p, a₁) * (pinKernel c p p' x a₁ s * g (x, b) (x, y))
      = ∑ a₁, r (p, a) (p, a₁) * pinKernel c p p' x a₁ s * g (x, b) (x, y) :=
        Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = ∑ a₁, pinKernel c p p' x a a₁ * r (p', a₁) (p', s) * g (x, b) (x, y) := e

/-- **A square whose side absorbs a factor commuting past the other side**: from `G · E = G`, `E · L = L · E'` and
`G · (L · E') = R`, `G · L = R`. -/
theorem mul_eq_of_absorb {A B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (G : Matrix A B ℂ) (L : Matrix B C ℂ) (E : Matrix B B ℂ) (E' : Matrix C C ℂ) (R : Matrix A C ℂ)
    (hG : G * E = G) (hc : E * L = L * E') (h : G * (L * E') = R) : G * L = R :=
  calc G * L = G * E * L := by rw [hG]
    _ = G * (L * E') := by rw [Matrix.mul_assoc, hc]
    _ = R := h

/-- **A product with a side on split coordinates, regrouped**: `M` on the coordinates `e.symm` of a pair, times `N`,
is the product of `M` with `N` on the joined coordinates, read back on the split coordinates. -/
theorem submatrix_prodMap_mul {A B C P Q Q' : Type} [Fintype B] [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (M : Matrix (X × A) (X × B) ℂ) (N : Matrix (X × (P × Q)) (X × (P × Q')) ℂ) (e : B ≃ P × Q)
    (e' : C ≃ P × Q') :
    M.submatrix id (Prod.map id e.symm) * N =
      (M * N.submatrix (Prod.map id e) (Prod.map id e')).submatrix id (Prod.map id e'.symm) := by
  ext a ⟨t, k, y⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Prod.map_apply, Equiv.apply_symm_apply]
  refine Fintype.sum_equiv ((Equiv.refl _).prodCongr e.symm) _ _ fun b => ?_
  rcases b with ⟨b₁, b₂⟩
  simp

end SymPlGH.Evaluation.Odd.Fine
