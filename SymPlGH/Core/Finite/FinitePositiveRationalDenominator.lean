module

public import Mathlib

/-!
# Clearing denominators in a finite positive rational family

A finite family of strictly positive rationals admits one strictly
positive integer multiplier that turns every member into a strictly
positive integer. This is the tablewise normalization used after
prime-coordinate purification.
-/

@[expose] public section

namespace SymPlGH

/-- Finitely many positive rationals have a common positive natural multiple making them all
    natural. -/
theorem exists_common_positive_nat_multiple
    {α : Type*} [Fintype α]
    (value : α → ℚ) (hpositive : ∀ a, 0 < value a) :
    ∃ common : ℕ, 0 < common ∧
      ∀ a, ∃ numerator : ℕ,
        0 < numerator ∧
          (common : ℚ) * value a = numerator := by
  classical
  let common : ℕ := ∏ a : α, (value a).den
  have hcommon : 0 < common := by
    apply Finset.prod_pos
    intro a _
    exact (value a).den_pos
  refine ⟨common, hcommon, ?_⟩
  intro a
  obtain ⟨factor, hfactor⟩ : (value a).den ∣ common :=
    Finset.dvd_prod_of_mem (fun a => (value a).den)
      (Finset.mem_univ a)
  have hden : ((value a).den : ℚ) * value a =
      ((value a).num : ℚ) := by
    conv_lhs => rhs; rw [← Rat.num_div_den (value a)]
    field_simp
  let integer : ℤ := (factor : ℤ) * (value a).num
  have hinteger : (common : ℚ) * value a =
      (integer : ℚ) := by
    calc
      (common : ℚ) * value a =
          ((value a).den * factor : ℕ) * value a := by
            rw [← hfactor]
      _ = (factor : ℚ) *
            (((value a).den : ℚ) * value a) := by
          push_cast
          ring
      _ = (integer : ℚ) := by
          rw [hden]
          norm_cast
  have hintegerPositive : 0 < integer := by
    have hq : (0 : ℚ) < integer := by
      rw [← hinteger]
      exact mul_pos (by exact_mod_cast hcommon) (hpositive a)
    exact_mod_cast hq
  refine ⟨integer.toNat, by omega, ?_⟩
  rw [hinteger]
  exact_mod_cast (Int.toNat_of_nonneg
    (le_of_lt hintegerPositive)).symm

end SymPlGH
