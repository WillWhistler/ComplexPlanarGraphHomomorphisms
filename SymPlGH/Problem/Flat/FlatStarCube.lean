module

public import SymPlGH.Problem.Odd.OddStarSliceNorms

/-!
# Flat cubes of the universal star

A flat cube accounts for the entire norm of each of its slices.
At odd period the equality anchors force its three sides to be
pairwise disjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {q : ℕ}

/-- Three sets of colours of the same size on which the normalized
universal star has constant nontrivial modulus. -/
structure FlatStarCube (H : Matrix (Fin q) (Fin q) ℂ) where
  first : Finset (Fin q)
  middle : Finset (Fin q)
  last : Finset (Fin q)
  middleCard : middle.card = first.card
  lastCard : last.card = first.card
  nontrivial : 1 < first.card
  flat : ∀ a ∈ first, ∀ b ∈ middle, ∀ c ∈ last,
    ‖universalStar H a b c‖ ^ 2 = (first.card : ℝ)⁻¹

namespace FlatStarCube

variable {H : Matrix (Fin q) (Fin q) ℂ} (Q : FlatStarCube H)

/-- The first block is nonempty. -/
theorem first_nonempty : Q.first.Nonempty :=
  Finset.card_pos.mp (zero_lt_one.trans Q.nontrivial)

/-- The middle block is nonempty. -/
theorem middle_nonempty : Q.middle.Nonempty :=
  Finset.card_pos.mp (Q.middleCard.symm ▸ zero_lt_one.trans Q.nontrivial)

/-- The last block is nonempty. -/
theorem last_nonempty : Q.last.Nonempty :=
  Finset.card_pos.mp (Q.lastCard.symm ▸ zero_lt_one.trans Q.nontrivial)

private theorem card_ne_zero : (Q.first.card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (zero_lt_one.trans Q.nontrivial).ne'

private theorem inv_card_pos_lt_one : 0 < (Q.first.card : ℝ)⁻¹ ∧ (Q.first.card : ℝ)⁻¹ < 1 := by
  have large : (1 : ℝ) < Q.first.card := by exact_mod_cast Q.nontrivial
  exact ⟨inv_pos.mpr (zero_lt_one.trans large), inv_lt_one_of_one_lt₀ large⟩

/-- Every triple of the flat cube is live for the universal star. -/
theorem live {a b c : Fin q} (aIn : a ∈ Q.first) (bIn : b ∈ Q.middle) (cIn : c ∈ Q.last) :
    universalStar H a b c ≠ 0 := by
  intro zero
  have value := Q.flat a aIn b bIn c cIn
  rw [zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at value
  exact Q.inv_card_pos_lt_one.1.ne' value.symm

/-- On every triple of a flat cube, the universal star has modulus different from one. -/
theorem norm_ne_one {a b c : Fin q} (aIn : a ∈ Q.first) (bIn : b ∈ Q.middle) (cIn : c ∈ Q.last) :
    ‖universalStar H a b c‖ ≠ 1 := by
  intro unit
  have value := Q.flat a aIn b bIn c cIn
  rw [unit, one_pow] at value
  exact Q.inv_card_pos_lt_one.2.ne value.symm

private theorem zero_of_square_mass_of_off {I : Type*} [Fintype I] (side : Finset I) (f : I → ℂ)
    (total : ∑ i, ‖f i‖ ^ 2 = 1) (full : ∑ i ∈ side, ‖f i‖ ^ 2 = 1)
    (i : I) (outside : i ∉ side) : f i = 0 := by
  have bound : (∑ j ∈ insert i side, ‖f j‖ ^ 2) ≤ ∑ j, ‖f j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg ‖f j‖)
  rw [Finset.sum_insert outside, total, full] at bound
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f i)])

/-- For a Hadamard matrix with entries of finite order, if `a` is in the first side, `b` in the
    middle side and the universal star at `(a, b, c)` is nonzero, then `c` lies in the last side. -/
theorem last_supported (hadamard : H.IsHadamard) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, H i j ^ period = 1) {a b c : Fin q}
    (aIn : a ∈ Q.first) (bIn : b ∈ Q.middle) (live : universalStar H a b c ≠ 0) :
    c ∈ Q.last := by
  by_contra outside
  apply live
  apply zero_of_square_mass_of_off Q.last (universalStar H a b)
    (sum_norm_sq_universalStar_last H hadamard period positive torsion a b) _ c outside
  rw [show (∑ k ∈ Q.last, ‖universalStar H a b k‖ ^ 2) =
    ∑ _ ∈ Q.last, (Q.first.card : ℝ)⁻¹ from Finset.sum_congr rfl (fun k hk => Q.flat a aIn b bIn k hk)]
  simp only [Finset.sum_const, nsmul_eq_mul, Q.lastCard, mul_inv_cancel₀ Q.card_ne_zero]

/-- Two outer colours of a flat cube cannot coincide at odd period. -/
theorem disjoint_first_last (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) : Disjoint Q.first Q.last := by
  apply Finset.disjoint_left.mpr
  intro a first last
  obtain ⟨b, mid⟩ := Q.middle_nonempty
  have anchor := universalStar_same_outer H hadamard period odd torsion a b
  by_cases eq : b = a
  · apply Q.norm_ne_one first mid last
    rw [anchor]; simp [eq]
  · apply Q.live first mid last
    rw [anchor]; simp [eq]

end FlatStarCube

end SymPlGH.TwoSorted
