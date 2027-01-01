module

public import SymPlGH.Algebra.SuperStar.SuperMatrixUnitsTyped

/-!
# Matrix units and diagonal units of the blocks of matrix type from one chart

Lemma 17.27 (type M), Section 17.
When every graded block has the dimension `B²`, the chart units of graded charts of the blocks are homogeneous matrix
units of all blocks whose diagonal ones are diagonal units of the blocks, and the corner of a diagonal unit kills the
odd elements (`exists_matrixStarMatrixUnits_diagonal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **The corner of an even element with a scalar corner kills the odd elements**: if `y` is even and
`y x y ∈ ℂ y`, then `y x y = 0` for odd `x`. -/
theorem mul_mul_eq_zero_of_odd {y x : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y)
    (hcor : ∃ ν : ℂ, A.mul (A.mul y x) y = ν • y) (hx : A.γ *ᵥ x = -x) : A.mul (A.mul y x) y = 0 := by
  obtain ⟨ν, hν⟩ := hcor
  have h1 : A.γ *ᵥ A.mul (A.mul y x) y = -A.mul (A.mul y x) y := by
    rw [γ_mul, γ_mul, hy, hx, mul_neg, neg_mul]
  have h2 : A.γ *ᵥ A.mul (A.mul y x) y = A.mul (A.mul y x) y := by
    rw [hν, mulVec_smul, hy]
  have h3 : A.mul (A.mul y x) y = -A.mul (A.mul y x) y := h2.symm.trans h1
  have h4 : (2 : ℂ) • A.mul (A.mul y x) y = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h3]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h4).resolve_left two_ne_zero

/-- **Matrix units and diagonal units of the blocks of matrix type from one chart** (Lemma 17.27
type M; Section 17): when every block has the dimension `B²`, there are homogeneous matrix units of all blocks, of the
degree `π_l(p) + π_l(q)` for a parity pattern `π_l` of each block, the diagonal ones of a block summing to its unit,
and diagonal units of the blocks equal to the diagonal matrix units, whose corners kill the odd elements. -/
theorem exists_matrixStarMatrixUnits_diagonal (Z : A.EvenBlocks) {B : ℕ} (hB : 0 < B) (hk : ∀ l, Z.k l = B ^ 2) :
    ∃ (par : Fin Z.r → Fin B → ZMod 2) (c : Fin Z.r → Fin B → Fin B → Fin A.N → ℂ)
      (Du : SuperDiagonalUnits A Z B), StarMatrixUnits A c ∧
      (∀ l p q, A.γ *ᵥ c l p q = (sgn (par l p) * sgn (par l q)) • c l p q) ∧ (∀ l, ∑ p, c l p p = Z.z l) ∧
      (∀ l p, Du.y l p = c l p p) ∧
      ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (Du.y l p) x) (Du.y l p) = 0 := by
  have hch : ∀ l, ∃ par : Fin B → ZMod 2, Nonempty (MatrixChart (Z.blockCorner l).standardize B par) := fun l =>
    exists_matrixChart (gradedSimple_rescale _ _ (Z.blockCorner_gradedSimple l)) standard_standardize hB (hk l)
  choose par hne using hch
  let ch := fun l => (hne l).some
  have heven : ∀ l p, A.γ *ᵥ Z.blockUnit l (ch l) p p = Z.blockUnit l (ch l) p p := fun l p => by
    rw [Z.γ_blockUnit l (ch l) p p, CharTwo.add_self_eq_zero, sgn_zero, one_smul]
  let Du : SuperDiagonalUnits A Z B :=
    ⟨fun l p => Z.blockUnit l (ch l) p p, heven, fun l p l' p' => by
      by_cases hl : l = l'
      · subst hl
        rw [Z.blockUnit_mul_same]
        by_cases hp : p = p'
        · subst hp
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
        · rw [ite_eq_right hp, ite_eq_right fun h => hp h.2]
      · rw [Z.blockUnit_mul_ne l l' hl, ite_eq_right fun h => hl h.1],
      fun l p => Z.blockUnit_sstar l (ch l) p p, fun l => Z.sum_blockUnit l _,
      fun l p x _ => Z.blockUnit_corner l (ch l) p x⟩
  refine ⟨par, fun l p q => Z.blockUnit l (ch l) p q, Du, ⟨fun l p q l' p' q' => ?_,
    fun l p q => Z.blockUnit_sstar l _ p q, ?_⟩, fun l p q => blockUnit_γ Z l (ch l) p q,
    fun l => Z.sum_blockUnit l _, fun l p => rfl,
    fun l p x hx => mul_mul_eq_zero_of_odd (heven l p) (Z.blockUnit_corner l (ch l) p x) hx⟩
  · by_cases hl : l = l'
    · subst hl
      rw [Z.blockUnit_mul_same]
      by_cases hq : q = p'
      · rw [ite_eq_left hq, ite_eq_left ⟨rfl, hq⟩]
      · rw [ite_eq_right hq, ite_eq_right fun h => hq h.2]
    · rw [Z.blockUnit_mul_ne l l' hl, ite_eq_right fun h => hl h.1]
  · simp only [Z.sum_blockUnit]
    exact Z.sum

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
