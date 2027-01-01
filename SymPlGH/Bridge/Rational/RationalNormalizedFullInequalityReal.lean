module

public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalitySourceFinite

/-!
# Real feasibility of the physically printed inequality list

The printer's coefficient lists have a default-zero meaning on arbitrary
words. On typed finite inputs the default is never used, and listwise
real feasibility is exactly normalized rational LP feasibility.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- A physical integer-coefficient, rational-bound inequality evaluated
on an `n`-coordinate real vector. Missing coefficients are zero. -/
def printedIntegerInequalityHoldsReal {n : ℕ}
    (row : List ℤ × ℚ) (y : Fin n → ℝ) : Prop :=
  (∑ j : Fin n,
    ((row.1[j.val]?.getD 0 : ℤ) : ℝ) * y j) ≤
      (row.2 : ℝ)

/-- The named order of the physically printed inequality rows. -/
def normalizedHalfGapIndexOrder (m n : ℕ) :
    List (NormalizedInequality m n) :=
  (List.ofFn fun j : Fin n =>
    NormalizedInequality.coordinate j) ++
  (List.ofFn fun row : Fin m =>
    [NormalizedInequality.rowUpper row,
      NormalizedInequality.rowLower row]).flatten ++
  [NormalizedInequality.massUpper,
    NormalizedInequality.massLower]

/-- The physical row corresponding to one named half-gap inequality. -/
def normalizedHalfGapPrintedRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    List ℤ × ℚ :=
  (List.ofFn (normalizedInequalityCoefficients A b c),
    normalizedInequalityHalfGapRHS A b c)

/-- Every normalized inequality appears in the half-gap index order. -/
theorem normalizedHalfGapIndexOrder_complete
    {m n : ℕ} (c : NormalizedInequality m n) :
    c ∈ normalizedHalfGapIndexOrder m n := by
  cases c with
  | coordinate j =>
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      left
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
  | rowUpper row =>
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      apply List.mem_flatten.mpr
      exact ⟨[.rowUpper row, .rowLower row],
        List.mem_ofFn.mpr ⟨row, rfl⟩, by simp⟩
  | rowLower row =>
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      apply List.mem_flatten.mpr
      exact ⟨[.rowUpper row, .rowLower row],
        List.mem_ofFn.mpr ⟨row, rfl⟩, by simp⟩
  | massUpper =>
      simp [normalizedHalfGapIndexOrder]
  | massLower =>
      simp [normalizedHalfGapIndexOrder]

/-- On typed input the complete physical output is the named row map. -/
theorem rationalNormalizedFullInequalitySourceProgram_eq_namedRows
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedFullInequalitySourceProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      (normalizedHalfGapIndexOrder m n).map
        (normalizedHalfGapPrintedRow A b) := by
  rw [rationalNormalizedFullInequalitySourceProgram_finite]
  simp only [normalizedHalfGapIndexOrder,
    List.map_append, List.map_flatten,
    List.map_ofFn]
  rfl

/-- Reading a correctly sized coefficient list by physical position
recovers the corresponding finite-index coefficient. -/
theorem printedIntegerInequalityHoldsReal_ofFn
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ) (y : Fin n → ℝ) :
    printedIntegerInequalityHoldsReal
        (List.ofFn coefficients, rhs) y ↔
      (∑ j : Fin n,
        (coefficients j : ℝ) * y j) ≤ (rhs : ℝ) := by
  have hentry (j : Fin n) :
      (List.ofFn coefficients)[j.val]?.getD 0 =
        coefficients j := by
    simp
  simp only [printedIntegerInequalityHoldsReal, hentry]

/-- A real vector satisfies every physically printed row exactly when
it satisfies every named source-sized half-gap inequality. -/
theorem rationalNormalizedFullInequalitySourceProgram_real_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℝ) :
    (∀ row ∈
        rationalNormalizedFullInequalitySourceProgram.run
          ((List.ofFn fun r : Fin m => List.ofFn (A r),
            List.ofFn b),
            ([], List.replicate n ())),
        printedIntegerInequalityHoldsReal row y) ↔
      ∀ c : NormalizedInequality m n,
        (∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℝ) *
            y j) ≤
          (normalizedInequalityHalfGapRHS A b c : ℝ) := by
  rw [rationalNormalizedFullInequalitySourceProgram_eq_namedRows]
  constructor
  · intro h c
    have hmem :
        normalizedHalfGapPrintedRow A b c ∈
          (normalizedHalfGapIndexOrder m n).map
            (normalizedHalfGapPrintedRow A b) :=
      List.mem_map.mpr
        ⟨c, normalizedHalfGapIndexOrder_complete c, rfl⟩
    exact (printedIntegerInequalityHoldsReal_ofFn
      (normalizedInequalityCoefficients A b c)
      (normalizedInequalityHalfGapRHS A b c) y).mp
        (h _ hmem)
  · intro h row hmem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
    exact (printedIntegerInequalityHoldsReal_ofFn
      (normalizedInequalityCoefficients A b c)
      (normalizedInequalityHalfGapRHS A b c) y).mpr
        (h c)

/-- Exact normalized rational LP feasibility is equivalent to real
feasibility of the physically printed inequality list. -/
theorem rationalNormalizedFeasible_iff_printedRealInequalities
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) ↔
      ∃ y : Fin n → ℝ,
        ∀ row ∈
          rationalNormalizedFullInequalitySourceProgram.run
            ((List.ofFn fun r : Fin m => List.ofFn (A r),
              List.ofFn b),
              ([], List.replicate n ())),
          printedIntegerInequalityHoldsReal row y := by
  rw [rationalNormalizedFeasible_iff_realHalfGapSourceRows]
  exact exists_congr fun y =>
    (rationalNormalizedFullInequalitySourceProgram_real_iff
      A b y).symm

end SymPlGH.Bridge
