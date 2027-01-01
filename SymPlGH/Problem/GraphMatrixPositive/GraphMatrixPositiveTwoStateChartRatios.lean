module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateNodeRows
public import Mathlib.Tactic

/-!
# Rational ratios for the positive two-state chart

The unequal-diagonal leaf chart uses `θ=b/a`,
`x=(b+c)/(a+b)`, and `y=ac/b²`. Its interpolation nodes are powers
of `x` and `y`; `θ` is only divided out and may equal one. The equal-
diagonal hub chart uses `θ=x=b/a` and `y=a²/b²`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The edge degree ratio `b/a`. -/
def positiveTwoStateTheta (a b : ℕ) : ℚ :=
  (b : ℚ) / (a : ℚ)

/-- The ratio of selected to unselected free-leaf row sums. -/
def positiveTwoStateLeafRatio (a b c : ℕ) : ℚ :=
  ((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)

/-- The selected-selected edge correction `ac/b²`. -/
def positiveTwoStateEdgeRatio (a b c : ℕ) : ℚ :=
  ((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)

private theorem positiveTwoStateTheta_pos
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < positiveTwoStateTheta a b := by
  unfold positiveTwoStateTheta
  exact div_pos (by exact_mod_cast hb) (by exact_mod_cast ha)

private theorem positiveTwoStateLeafRatio_pos
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < positiveTwoStateLeafRatio a b c := by
  unfold positiveTwoStateLeafRatio
  apply div_pos
  · exact_mod_cast (by omega : 0 < b + c)
  · exact_mod_cast (by omega : 0 < a + b)

private theorem positiveTwoStateEdgeRatio_pos
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    0 < positiveTwoStateEdgeRatio a b c := by
  unfold positiveTwoStateEdgeRatio
  apply div_pos
  · exact mul_pos (by exact_mod_cast ha) (by exact_mod_cast hc)
  · exact pow_pos (by exact_mod_cast hb) 2

private theorem positiveTwoStateLeafRatio_ne_one
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdiag : a ≠ c) :
    positiveTwoStateLeafRatio a b c ≠ 1 := by
  have hden : (((a + b : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < a + b))
  intro heq
  have heq' : (b + c : ℕ) = a + b := by
    exact_mod_cast
      ((div_eq_one_iff_eq hden).mp heq)
  omega

private theorem positiveTwoStateEdgeRatio_ne_one
    (a b c : ℕ) (hb : 0 < b)
    (hrank : a * c ≠ b * b) :
    positiveTwoStateEdgeRatio a b c ≠ 1 := by
  have hden : ((b : ℚ) ^ 2) ≠ 0 := by
    exact pow_ne_zero 2 (by exact_mod_cast (Nat.ne_of_gt hb))
  intro heq
  have heq' : (a : ℚ) * (c : ℚ) = (b : ℚ) ^ 2 :=
    (div_eq_one_iff_eq hden).mp heq
  apply hrank
  have heqNatCast : ((a * c : ℕ) : ℚ) =
      ((b * b : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, pow_two] using heq'
  exact_mod_cast heqNatCast

/-- The precise unequal-diagonal ratio conditions. `θ` need not be
nonunit; positivity suffices to divide it out. -/
theorem positive_two_state_unequal_ratios
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b) :
    0 < positiveTwoStateTheta a b ∧
      positiveTwoStateTheta a b ≠ 0 ∧
      0 < positiveTwoStateLeafRatio a b c ∧
      positiveTwoStateLeafRatio a b c ≠ 1 ∧
      0 < positiveTwoStateEdgeRatio a b c ∧
      positiveTwoStateEdgeRatio a b c ≠ 1 := by
  have htheta := positiveTwoStateTheta_pos a b ha hb
  exact ⟨htheta, ne_of_gt htheta,
    positiveTwoStateLeafRatio_pos a b c ha hb,
    positiveTwoStateLeafRatio_ne_one a b c ha hb hdiag,
    positiveTwoStateEdgeRatio_pos a b c ha hb hc,
    positiveTwoStateEdgeRatio_ne_one a b c hb hrank⟩

/-- The precise equal-diagonal ratio conditions when `a²≠b²`. -/
theorem positive_two_state_equal_ratios
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hrank : a ^ 2 ≠ b ^ 2) :
    0 < positiveTwoStateTheta a b ∧
      positiveTwoStateTheta a b ≠ 1 ∧
      0 < positiveTwoStateEdgeRatio a b a ∧
      positiveTwoStateEdgeRatio a b a ≠ 1 := by
  have htheta := positiveTwoStateTheta_pos a b ha hb
  have hden : (a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ha)
  have htheta_ne : positiveTwoStateTheta a b ≠ 1 := by
    intro heq
    have heq' : b = a := by
      exact_mod_cast ((div_eq_one_iff_eq hden).mp heq)
    subst b
    exact (hrank rfl).elim
  have hpower : a * a ≠ b * b := by
    simpa only [pow_two] using hrank
  exact ⟨htheta, htheta_ne,
    positiveTwoStateEdgeRatio_pos a b a ha hb ha,
    positiveTwoStateEdgeRatio_ne_one a b a hb hpower⟩

/-- Every printed power node is positive when both bases are
positive. The first row is the edge-copy coordinate `y^k`. -/
theorem positiveTwoStateNodeRowsProgram_positive
    (x y : ℚ) (source : Code) (hx : 0 < x) (hy : 0 < y) :
    (∀ node ∈ ((positiveTwoStateNodeRowsProgram x y).run source).1,
        0 < node) ∧
      (∀ node ∈ ((positiveTwoStateNodeRowsProgram x y).run source).2,
        0 < node) := by
  rw [positiveTwoStateNodeRowsProgram_run]
  constructor
  · intro node hnode
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
    exact pow_pos hy index
  · intro node hnode
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
    exact pow_pos hx index

/-- Equal-diagonal physically printed node rows are positive and
duplicate-free, with `x=θ=b/a` and `y=a²/b²`. -/
theorem positive_two_state_equal_node_rows
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hrank : a ^ 2 ≠ b ^ 2) (source : Code) :
    let rows := (positiveTwoStateNodeRowsProgram
      (positiveTwoStateTheta a b)
      (positiveTwoStateEdgeRatio a b a)).run source
    rows.1.Nodup ∧ rows.2.Nodup ∧
      (∀ node ∈ rows.1, 0 < node) ∧
      (∀ node ∈ rows.2, 0 < node) := by
  obtain ⟨hxpos, hxne, hypos, hyne⟩ :=
    positive_two_state_equal_ratios a b ha hb hrank
  have hnodup := positiveTwoStateNodeRowsProgram_nodup
    _ _ source hxpos hxne hypos hyne
  have hpositive := positiveTwoStateNodeRowsProgram_positive
    _ _ source hxpos hypos
  exact ⟨hnodup.1, hnodup.2, hpositive.1, hpositive.2⟩

end SymPlGH.Problem.GraphMatrix
