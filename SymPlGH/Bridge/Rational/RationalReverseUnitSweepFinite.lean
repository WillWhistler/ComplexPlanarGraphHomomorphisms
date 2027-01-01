module

public import SymPlGH.Bridge.Rational.RationalReverseUnitStaircase

/-!
# Finite descending sweep on a reversed unit-upper tableau

The physical fixed-cap Gaussian step follows self-unit pivots in
descending coefficient order. The staircase theorem identifies its
entire finite output and preserves every rational solution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {n : ℕ}

/-- Every prefix of the descending first-block schedule has the
expected pivot rank and finite staircase shape. -/
theorem rationalHistoryGaussianReverse_prefix
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (b : Fin n → ℚ)
    (hinitial : RationalReverseUnitStaircase A 0)
    (cutoff : ℕ) (hcutoff : cutoff ≤ n) :
    ∃ result : RationalRowSystem (Fin n) (Fin (n + n)),
      stateAfter
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        (0, List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix A b row))
        (((List.range n).reverse).take cutoff) =
          (cutoff,
            List.ofFn fun row : Fin n =>
              List.ofFn (rationalAugmentedMatrix
                result.matrix result.rhs row)) ∧
      RationalReverseUnitStaircase
        result.matrix cutoff ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x) := by
  induction cutoff with
  | zero =>
      exact ⟨⟨A, b⟩, rfl, hinitial, fun _ => Iff.rfl⟩
  | succ cutoff ih =>
      have hprevious : cutoff ≤ n := by omega
      have hactive : cutoff < n := by omega
      obtain ⟨middle, hprefix, hshape,
          hsolutions⟩ := ih hprevious
      let start : Fin n := ⟨cutoff, hactive⟩
      let pivotColumn : Fin (n + n) :=
        Fin.castAdd n (Fin.rev start)
      let result := rationalColumnEliminateFiniteFold
        middle.matrix middle.rhs pivotColumn start
        (rationalMatrixSuffixFinTargets
          middle.matrix middle.rhs start)
      have hunit : middle.matrix start pivotColumn = 1 :=
        (hshape.2 start (by simp [start])).2.1
      have hstep := rationalHistoryPivotStep_selfUnit
        middle.matrix middle.rhs pivotColumn start hunit
      have hcolumn : pivotColumn.val =
          n - 1 - cutoff := by
        simp only [pivotColumn, Fin.val_castAdd,
          Fin.val_rev]
        change n - (cutoff + 1) = n - 1 - cutoff
        omega
      have hstep' :
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((cutoff,
                List.ofFn fun row : Fin n =>
                  List.ofFn (rationalAugmentedMatrix
                    middle.matrix middle.rhs row)),
                n - 1 - cutoff) =
            (cutoff + 1,
              List.ofFn fun row : Fin n =>
                List.ofFn (rationalAugmentedMatrix
                  result.matrix result.rhs row)) := by
        simpa only [start, hcolumn, result] using hstep
      have hnextShape : RationalReverseUnitStaircase
          result.matrix (cutoff + 1) :=
        rationalReverseUnitStaircase_step
          middle.matrix middle.rhs cutoff hactive hshape
      refine ⟨⟨result.matrix, result.rhs⟩, ?_,
        hnextShape, ?_⟩
      · rw [rationalReverseRange_take_succ
          cutoff hactive,
          stateAfter_append_singleton, hprefix]
        exact hstep'
      · intro x
        exact (rationalMatrixSuffixFinTargets_solution_iff
          middle.matrix middle.rhs pivotColumn start x).trans
          (hsolutions x)

/-- A complete descending source-paid sweep prints a reversed
identity left block and retains the exact rational solution set. -/
theorem rationalHistoryGaussianReverse_full
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (b : Fin n → ℚ)
    (hinitial : RationalReverseUnitStaircase A 0) :
    ∃ result : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin n =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            (List.range n).reverse) =
        (n, List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)) ∧
      (∀ row column : Fin n,
        result.matrix row (Fin.castAdd n column) =
          if column = Fin.rev row then 1 else 0) ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x) := by
  obtain ⟨result, hprefix, hshape, hsolutions⟩ :=
    rationalHistoryGaussianReverse_prefix
      A b hinitial n le_rfl
  have hcolumns : ∀ column ∈ (List.range n).reverse,
      column < n + n + 1 := by
    intro column hcolumn
    have hlt := List.mem_range.mp
      (List.mem_reverse.mp hcolumn)
    omega
  have hsource := rationalAugmentedGaussianSourceFold_exact
    A b (List.range n).reverse hcolumns
  rw [foldWords_eq_stateAfter] at hsource
  refine ⟨result, ?_, ?_, hsolutions⟩
  · rw [hsource]
    have htake : ((List.range n).reverse).take n =
        (List.range n).reverse := by simp
    rw [htake] at hprefix
    exact hprefix
  · intro row column
    exact hshape.1 row row.isLt column

end SymPlGH.Bridge
