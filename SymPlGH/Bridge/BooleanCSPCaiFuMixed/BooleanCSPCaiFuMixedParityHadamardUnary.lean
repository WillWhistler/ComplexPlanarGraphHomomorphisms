module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources

/-!
# The mixed-parity unary at the Cai–Fu Hadamard seam

The physical mixed-parity readout is a positive-shore unary with table
`a·[1,w]`. Under the unnormalized Boolean Hadamard change its two
entries are `a(1+w)` and `a(1-w)`. When `w ≠ 0` and `w⁴ ≠ 1`, the
transformed unary is projective with a nonzero ratio outside the fourth
roots. The last theorem names this exact transformed row in an extended
right palette; realizing that extension by a costed original-palette
query is a separate source obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open scoped Classical BigOperators Matrix

private theorem one_add_ne_zero_of_fourth
    {F : Type} [Field F] (w : F) (hfour : w ^ 4 ≠ 1) :
    1 + w ≠ 0 := by
  intro h
  have hw : w = -1 := by linear_combination h
  apply hfour
  rw [hw]
  norm_num

private theorem one_sub_ne_zero_of_fourth
    {F : Type} [Field F] (w : F) (hfour : w ^ 4 ≠ 1) :
    1 - w ≠ 0 := by
  intro h
  have hw : w = 1 := by linear_combination -h
  apply hfour
  rw [hw]
  norm_num

/-- For `w ^ 4 ≠ 1`, the Hadamard ratio `(1 - w) / (1 + w)` is nonzero. -/
theorem caiFuHadamardUnary_ratio_ne_zero
    {F : Type} [Field F] (w : F) (hfour : w ^ 4 ≠ 1) :
    (1 - w) / (1 + w) ≠ 0 := by
  exact div_ne_zero (one_sub_ne_zero_of_fourth w hfour)
    (one_add_ne_zero_of_fourth w hfour)

/-- The projective ratio of `H₂[1,w]` is also outside the fourth
roots when the original nonzero ratio is. This is the exact weight
condition consumed by the symmetric GW binary terminal. -/
theorem caiFuHadamardUnary_ratio_fourth_ne_one
    {F : Type} [Field F] [CharZero F]
    (w : F) (hw : w ≠ 0) (hfour : w ^ 4 ≠ 1) :
    ((1 - w) / (1 + w)) ^ 4 ≠ 1 := by
  intro hratio
  have hplus := one_add_ne_zero_of_fourth w hfour
  have hpoly : (1 - w) ^ 4 = (1 + w) ^ 4 := by
    rw [div_pow] at hratio
    have h := (div_eq_iff (pow_ne_zero 4 hplus)).mp hratio
    simpa using h
  have hfactor : w * (1 + w ^ 2) = 0 := by
    have hdiff : (1 - w) ^ 4 - (1 + w) ^ 4 = 0 := sub_eq_zero.mpr hpoly
    have hscaled : (-8 : F) * (w * (1 + w ^ 2)) = 0 := by
      calc
        _ = (1 - w) ^ 4 - (1 + w) ^ 4 := by ring
        _ = 0 := hdiff
    exact (mul_eq_zero.mp hscaled).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hfactor with hzero | hroot
  · exact hw hzero
  · apply hfour
    have hw2 : w ^ 2 = -1 := by linear_combination hroot
    calc
      w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hw2]
      _ = 1 := by ring

end SymPlGH.Bridge
