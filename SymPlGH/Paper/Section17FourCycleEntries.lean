module

public import SymPlGH.Paper.OddMomentFourCycleAnyHadamard

/-!
# Lemma 17.3 (the four-cycle is a passage): the entries in both variables

For a symmetric matrix `H` of order `m` the four-cycle
`P((a₃, a₄), (a₁, a₂)) = H(a₃, a₄) H(a₁, a₂) conj H(a₃, a₁) conj H(a₄, a₂) / m` has, as a passage of
the colour wire through the colour wire in its first variable,
`P(e_a ⊗ y) = ∑_{a'} P_{a'a} y ⊗ e_{a'}`, and in its second variable,
`P(y ⊗ e_a) = ∑_{a'} e_{a'} ⊗ P_{a'a} y`, the same entries
`P_{a'a} = (1/m) v_{a'a} v_{a'a}^*` with `v_{a'a}(a'') = H(a'', a') conj H(a'', a)`
(`fourCycleOf_block_left`, `fourCycleOf_entry_right`). It is unchanged when its two inputs are
exchanged together with its two outputs (`fourCycleOf_swap`), and reversing a wire conjugates it
(`fourCycleOf_star_reverse`); `fourCycle_printed` collects the lemma as printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.CopyPartition
open Matrix
open scoped Matrix

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)

/-- The vector `v_{a'a}(a'') = H(a'', a') conj H(a'', a)`. -/
def fourCycleVec (a' a : Fin n) : Fin n → ℂ := fun a'' => H a'' a' * star (H a'' a)

/-- The entry `P_{a'a} = (1/m) v_{a'a} v_{a'a}^*`. -/
def fourCycleEntry (a' a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (n : ℂ)⁻¹ • Matrix.vecMulVec (fourCycleVec H a' a) (star (fourCycleVec H a' a))

variable {H}

/-- **The entries in the first variable**: `P(e_a ⊗ y) = ∑_{a'} P_{a'a} y ⊗ e_{a'}`, that is, the
block of the four-cycle at `(a', a)` is `P_{a'a} = (1/m) v_{a'a} v_{a'a}^*`. -/
theorem fourCycleOf_block_left (hsym : ∀ i j, H i j = H j i) (a' a : Fin n) :
    passageBlock (fourCycleOf H) a' a = fourCycleEntry H a' a := by
  ext y z
  simp only [passageBlock, fourCycleOf, fourCycleEntry, fourCycleVec, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, smul_eq_mul]
  rw [hsym a z, hsym a' z]
  ring

/-- **The entries in the second variable**: `P(y ⊗ e_a) = ∑_{a'} e_{a'} ⊗ P_{a'a} y`, that is, the
coefficient of `e_{a'} ⊗ e_{y'}` in `P(e_y ⊗ e_a)` is `P_{a'a}(y', y)`. -/
theorem fourCycleOf_entry_right (hsym : ∀ i j, H i j = H j i) (a' a y' y : Fin n) :
    fourCycleOf H (a', y') (y, a) = fourCycleEntry H a' a y' y := by
  simp only [fourCycleOf, fourCycleEntry, fourCycleVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, star_mul', star_star, smul_eq_mul]
  rw [hsym a' y', hsym a' y]
  ring

/-- **Lemma 17.3 as printed**, for every symmetric Hadamard matrix `H` of order `m`: the four-cycle
is unitary; it is unchanged when its two input indices are exchanged together with its two output
indices; in each of its two variables its entries are `P_{a'a} = (1/m) v_{a'a} v_{a'a}^*`; and
reversing a wire conjugates it. That it is a passage of the colour wire through the colour wire in
each variable is `normalized_copy_passageNatural`, `normalized_unit_passageNatural`,
`normalized_copy_naturalLeft`, `normalized_unit_naturalLeft`. -/
theorem fourCycle_printed (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) :
    (fourCycleOf H)ᴴ * fourCycleOf H = 1 ∧
    (∀ d u a c, fourCycleOf H (d, u) (a, c) = fourCycleOf H (u, d) (c, a)) ∧
    (∀ a' a, passageBlock (fourCycleOf H) a' a = fourCycleEntry H a' a) ∧
    (∀ a' a y' y, fourCycleOf H (a', y') (y, a) = fourCycleEntry H a' a y' y) ∧
    (∀ a₁ a₂ a₃ a₄, star (fourCycleOf H (a₃, a₄) (a₁, a₂)) = fourCycleOf H (a₃, a₁) (a₄, a₂)) :=
  ⟨fourCycleOf_unitary hH hsym, fourCycleOf_swap H hsym, fourCycleOf_block_left hsym,
    fourCycleOf_entry_right hsym, fourCycleOf_star_reverse H⟩

end SymPlGH.Paper.OddMoment
