module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic
public import Batteries.Tactic.Alias
public import Mathlib.Tactic.Attr.Register

/-!
# Dyadic precision for repeated central cuts

For a shape margin of `6⁻ᵏ`, an outer grid with
`Nat.size n + 3(k+1)` bits has error below one sixth of that
margin after multiplication by the dimension.
-/

@[expose] public section

namespace SymPlGH.Core

/-- The dyadic grid at a source-sized precision is smaller than the
next central-cut margin budget. -/
theorem ellipsoid_dyadic_grid_lt_next_margin
    (n k : ℕ) :
    (n : ℝ) *
        (1 / (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1))) <
      1 / (6 : ℝ) ^ (k + 1) := by
  have hn :
      (n : ℝ) <
        (2 : ℝ) ^ Nat.size n := by
    exact_mod_cast Nat.lt_size_self n
  have hpow :
      (6 : ℝ) ^ (k + 1) ≤
        (2 : ℝ) ^ (3 * (k + 1)) := by
    calc
      (6 : ℝ) ^ (k + 1) ≤
          (8 : ℝ) ^ (k + 1) := by
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ) ^ (3 * (k + 1)) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
          ← pow_mul]
  have hproduct :
      (n : ℝ) * (6 : ℝ) ^ (k + 1) <
        (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1)) := by
    calc
      (n : ℝ) * (6 : ℝ) ^ (k + 1) ≤
          (n : ℝ) *
            (2 : ℝ) ^ (3 * (k + 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ <
          (2 : ℝ) ^ Nat.size n *
            (2 : ℝ) ^ (3 * (k + 1)) :=
        mul_lt_mul_of_pos_right hn (by positivity)
      _ = (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1)) := by
        rw [pow_add]
  have htwo :
      (0 : ℝ) <
        (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1)) := by
    positivity
  have hsix :
      (0 : ℝ) < (6 : ℝ) ^ (k + 1) := by
    positivity
  have hquotient :
      (n : ℝ) /
          (2 : ℝ) ^
            (Nat.size n + 3 * (k + 1)) <
        1 / (6 : ℝ) ^ (k + 1) := by
    apply (div_lt_div_iff₀ htwo hsix).2
    nlinarith [hproduct]
  simpa [div_eq_mul_inv] using hquotient

/-- Any larger outer precision obeys the same margin budget. -/
theorem ellipsoid_dyadic_grid_lt_next_margin_of_le
    (n k precision : ℕ)
    (hprecision :
      Nat.size n + 3 * (k + 1) ≤ precision) :
    (n : ℝ) *
        (1 / (2 : ℝ) ^ precision) <
      1 / (6 : ℝ) ^ (k + 1) := by
  have hpow :
      (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1)) ≤
        (2 : ℝ) ^ precision :=
    pow_le_pow_right₀ (by norm_num) hprecision
  have hgrid :
      (1 : ℝ) / (2 : ℝ) ^ precision ≤
        1 / (2 : ℝ) ^
          (Nat.size n + 3 * (k + 1)) :=
    one_div_le_one_div_of_le (by positivity) hpow
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hgrid
      (by positivity))
    (ellipsoid_dyadic_grid_lt_next_margin n k)

/-- The same bound with a unary dimension budget. This uses more frames
than the bit-length schedule and can be printed directly from a framed
dimension list. -/
theorem ellipsoid_dyadic_grid_lt_next_margin_unary
    (n k : ℕ) :
    (n : ℝ) *
        (1 / (2 : ℝ) ^
          (n + 3 * (k + 1))) <
      1 / (6 : ℝ) ^ (k + 1) := by
  have hlength : Nat.size n ≤ n :=
    Nat.size_le.mpr n.lt_two_pow_self
  exact ellipsoid_dyadic_grid_lt_next_margin_of_le
    n k _ (Nat.add_le_add_right hlength _)

end SymPlGH.Core
