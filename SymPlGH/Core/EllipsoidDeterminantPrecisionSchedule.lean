module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Basic.Logic.Basic

/-!
# Dyadic precision for determinant contraction

The determinant perturbation estimate, entry growth and quadratic
margin give an explicit natural budget. Its binary length suffices as
the outer dyadic precision at each guarded central cut.
-/

@[expose] public section

namespace SymPlGH.Core

/-- An integer dominating the determinant error after `k` cuts in
dimension `n`, using entry bound `5^k` and margin `6⁻ᵏ`. -/
def ellipsoidDeterminantBudget (n k : ℕ) : ℕ :=
  8 * n * n * n.factorial *
    (8 ^ (k + 1)) ^ n *
      (6 ^ k) ^ n

/-- The number of outer dyadic bits supplied by the explicit budget. -/
def ellipsoidDeterminantPrecision (n k : ℕ) : ℕ :=
  Nat.size (ellipsoidDeterminantBudget n k)

/-- At that precision, the determinant perturbation is at most half
of the exact `1/(4n)` contraction gap. -/
theorem ellipsoid_determinant_grid_budget
    (n k : ℕ) (hn : 2 ≤ n) :
    let precision :=
      ellipsoidDeterminantPrecision n k
    let delta : ℝ :=
      1 / (2 : ℝ) ^ precision
    (n.factorial : ℝ) * n * delta *
        (1 + 4 * (5 : ℝ) ^ k + delta) ^ n ≤
      (1 / (8 * (n : ℝ))) *
        (1 / (6 : ℝ) ^ k) ^ n := by
  dsimp only
  let precision :=
    ellipsoidDeterminantPrecision n k
  let delta : ℝ :=
    1 / (2 : ℝ) ^ precision
  let base : ℝ :=
    1 + 4 * (5 : ℝ) ^ k + delta
  have hnPos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 2) hn)
  have hpowTwo :
      0 < (2 : ℝ) ^ precision := by
    positivity
  have hpowSix :
      0 < (6 : ℝ) ^ k := by
    positivity
  have hdelta : delta ≤ 1 := by
    dsimp [delta]
    apply (div_le_iff₀ hpowTwo).2
    have hpow : (1 : ℝ) ≤ 2 ^ precision :=
      one_le_pow₀ (by norm_num)
    nlinarith
  have hfive : (1 : ℝ) ≤ 5 ^ k :=
    one_le_pow₀ (by norm_num)
  have hfiveEight :
      (5 : ℝ) ^ k ≤ 8 ^ k := by
    gcongr
    norm_num
  have hbase :
      base ≤ (8 : ℝ) ^ (k + 1) := by
    dsimp [base]
    calc
      1 + 4 * (5 : ℝ) ^ k + delta ≤
          6 * (5 : ℝ) ^ k := by
        nlinarith
      _ ≤ 6 * (8 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hfiveEight
          (by norm_num)
      _ ≤ 8 * (8 : ℝ) ^ k := by
        gcongr
        norm_num
      _ = (8 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        ring
  have hbudgetNat :
      ellipsoidDeterminantBudget n k <
        2 ^ precision := by
    dsimp [precision,
      ellipsoidDeterminantPrecision]
    exact Nat.lt_size_self _
  have hbudgetReal :
      (ellipsoidDeterminantBudget n k : ℝ) ≤
        (2 : ℝ) ^ precision := by
    exact_mod_cast hbudgetNat.le
  have hpower :
      base ^ n ≤
        ((8 : ℝ) ^ (k + 1)) ^ n := by
    exact pow_le_pow_left₀
      (by dsimp [base]; positivity) hbase n
  have hproduct :
      (n.factorial : ℝ) * n * base ^ n *
          ((8 * (n : ℝ)) *
            ((6 : ℝ) ^ k) ^ n) ≤
        (2 : ℝ) ^ precision := by
    calc
      (n.factorial : ℝ) * n * base ^ n *
          ((8 * (n : ℝ)) *
            ((6 : ℝ) ^ k) ^ n) ≤
        (n.factorial : ℝ) * n *
          ((8 : ℝ) ^ (k + 1)) ^ n *
            ((8 * (n : ℝ)) *
              ((6 : ℝ) ^ k) ^ n) := by
        gcongr
      _ = (ellipsoidDeterminantBudget n k : ℝ) := by
        simp only [ellipsoidDeterminantBudget,
          Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        ring
      _ ≤ (2 : ℝ) ^ precision :=
        hbudgetReal
  have hdenPos :
      0 < (8 * (n : ℝ)) *
        ((6 : ℝ) ^ k) ^ n := by
    positivity
  have hdivision :
      ((n.factorial : ℝ) * n * base ^ n) /
          (2 : ℝ) ^ precision ≤
        1 / ((8 * (n : ℝ)) *
          ((6 : ℝ) ^ k) ^ n) := by
    apply (div_le_div_iff₀ hpowTwo hdenPos).2
    simpa only [one_mul] using hproduct
  change
    (n.factorial : ℝ) * n * delta *
        base ^ n ≤
      (1 / (8 * (n : ℝ))) *
        (1 / (6 : ℝ) ^ k) ^ n
  have hleft :
      (n.factorial : ℝ) * n * delta *
          base ^ n =
        ((n.factorial : ℝ) * n * base ^ n) /
          (2 : ℝ) ^ precision := by
    dsimp [delta]
    ring
  have hright :
      (1 / (8 * (n : ℝ))) *
          (1 / (6 : ℝ) ^ k) ^ n =
        1 / ((8 * (n : ℝ)) *
          ((6 : ℝ) ^ k) ^ n) := by
    field_simp [hpowSix.ne']
    rw [one_div, ← mul_pow,
      inv_mul_cancel₀ hpowSix.ne', one_pow]
  rw [hleft, hright]
  exact hdivision

/-- The explicit determinant precision uses at most a quadratic
number of dyadic bits in the dimension and completed-cut count. -/
theorem ellipsoidDeterminantPrecision_le_poly
    (n k : ℕ) :
    ellipsoidDeterminantPrecision n k ≤
      16 * (n + k + 1) ^ 2 := by
  have hnTwo : n ≤ 2 ^ n :=
    (Nat.lt_two_pow_self : n < 2 ^ n).le
  have hfact : n.factorial ≤
      (2 ^ n) ^ n := by
    calc
      n.factorial ≤ n ^ n :=
        Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := by
        gcongr
  have hsix : 6 ^ k ≤ 8 ^ k := by
    gcongr
    omega
  have hbudget :
      ellipsoidDeterminantBudget n k ≤
        8 * (2 ^ n) * (2 ^ n) *
          (2 ^ n) ^ n *
            (8 ^ (k + 1)) ^ n *
              (8 ^ k) ^ n := by
    unfold ellipsoidDeterminantBudget
    gcongr
  have hcollapse :
      8 * (2 ^ n) * (2 ^ n) *
          (2 ^ n) ^ n *
            (8 ^ (k + 1)) ^ n *
              (8 ^ k) ^ n =
        2 ^ (n * n + 6 * n * k +
          5 * n + 3) := by
    simp only [show (8 : ℕ) = 2 ^ 3 by norm_num,
      ← pow_mul, ← pow_add]
    congr 1
    ring
  have hexponent :
      n * n + 6 * n * k + 5 * n + 3 <
        16 * (n + k + 1) ^ 2 := by
    nlinarith [mul_nonneg
      (Nat.zero_le n) (Nat.zero_le k)]
  have hpow :
      2 ^ (n * n + 6 * n * k +
          5 * n + 3) <
        2 ^ (16 * (n + k + 1) ^ 2) :=
    Nat.pow_lt_pow_right (by decide) hexponent
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt
    (hbudget.trans_eq hcollapse) hpow

/-- The polynomial determinant schedule also supplies the precision
needed to retain the quadratic shape margin. -/
theorem ellipsoid_margin_precision_le_det_schedule
    (n k : ℕ) :
    Nat.size n + 3 * (k + 1) ≤
      16 * (n + k + 1) ^ 2 := by
  have hsize : Nat.size n ≤ n :=
    Nat.size_le.mpr n.lt_two_pow_self
  have hwidth : n + k + 1 ≤
      (n + k + 1) ^ 2 := by
    nlinarith [mul_nonneg
      (Nat.zero_le (n + k))
      (Nat.zero_le (n + k))]
  omega

/-- Any precision at least the budget's bit length gives the same
determinant perturbation estimate. -/
theorem ellipsoid_determinant_grid_budget_of_le
    (n k precision : ℕ) (hn : 2 ≤ n)
    (hprecision :
      ellipsoidDeterminantPrecision n k ≤ precision) :
    let delta : ℝ := 1 / (2 : ℝ) ^ precision
    (n.factorial : ℝ) * n * delta *
        (1 + 4 * (5 : ℝ) ^ k + delta) ^ n ≤
      (1 / (8 * (n : ℝ))) *
        (1 / (6 : ℝ) ^ k) ^ n := by
  dsimp only
  have hgrid :
      (1 : ℝ) / 2 ^ precision ≤
        1 / 2 ^ ellipsoidDeterminantPrecision n k := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hprecision
  have hbound := ellipsoid_determinant_grid_budget n k hn
  dsimp only at hbound
  calc
    (n.factorial : ℝ) * n *
        (1 / (2 : ℝ) ^ precision) *
          (1 + 4 * (5 : ℝ) ^ k +
            1 / (2 : ℝ) ^ precision) ^ n ≤
      (n.factorial : ℝ) * n *
        (1 / (2 : ℝ) ^ ellipsoidDeterminantPrecision n k) *
          (1 + 4 * (5 : ℝ) ^ k +
            1 / (2 : ℝ) ^ ellipsoidDeterminantPrecision n k) ^ n := by
      gcongr
    _ ≤ _ := hbound

end SymPlGH.Core
