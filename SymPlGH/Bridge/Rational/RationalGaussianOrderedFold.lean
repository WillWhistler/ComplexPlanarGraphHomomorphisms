module

public import SymPlGH.Bridge.Rational.RationalGaussianOrderedStep

/-!
# Ordered physical Gaussian fold and active coefficient zeros

Processing the complete coefficient schedule `0, ..., n-1` leaves
every coefficient of every active row equal to zero. The physical
fold remains an aligned rational system with exactly the original
solution set and the original coefficient-matrix rank.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- At a full-rank ordered prefix, each processed pivot row has a
unit diagonal entry and zeros in earlier columns. -/
def RationalUnitUpperPrefix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (cutoff : ℕ) : Prop :=
  ∀ row : Fin m, row.val < cutoff →
    (∀ column : Fin n, column.val < row.val →
      A row column = 0) ∧
    (∀ column : Fin n, column.val = row.val →
      A row column = 1)

/-- Every prefix of the literal ordered coefficient schedule has a
typed finite system and has cleared all columns in that prefix from
the active rows. -/
theorem rationalHistoryGaussianOrdered_prefix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (cutoff : ℕ) (hcutoff : cutoff ≤ n) :
    ∃ rank : ℕ,
    ∃ result : RationalRowSystem (Fin m) (Fin n),
      stateAfter
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        (0,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row))
        (List.range cutoff) =
      (rank,
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)) ∧
      rank ≤ m ∧
      rank ≤ cutoff ∧
      (rank = cutoff →
        RationalUnitUpperPrefix result.matrix cutoff) ∧
      RationalActivePrefixZero result.matrix rank cutoff ∧
      result.matrix.rank = A.rank ∧
      ∀ x : Fin n → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x := by
  induction cutoff with
  | zero =>
      refine ⟨0, ⟨A, b⟩, ?_, Nat.zero_le m,
        le_rfl, ?_, ?_, rfl, ?_⟩
      · rfl
      · intro _ row hrow
        omega
      · intro column hcolumn
        omega
      · intro x
        rfl
  | succ cutoff ih =>
      have hprevious : cutoff ≤ n := by omega
      have hcolumn : cutoff < n := by omega
      obtain ⟨rank, middle, hprefix, hrank,
        hrankCutoff, hUpper, hcleared,
        hmatrixRank, hsolution⟩ := ih hprevious
      let column : Fin n := ⟨cutoff, hcolumn⟩
      obtain ⟨nextRank, result, hstep, hnextRank,
        hnextCleared, hnextMatrixRank, hPast,
        hPivotUnit, hPivotPriorZero, hstepBound,
        hnextSolution⟩ :=
        rationalHistoryPivotStep_ordered
          middle.matrix middle.rhs column hrank
          hcleared
      refine ⟨nextRank, result, ?_, hnextRank,
        (by omega), ?_, hnextCleared,
        hnextMatrixRank.trans hmatrixRank, ?_⟩
      · rw [List.range_succ,
          stateAfter_append_singleton, hprefix]
        exact hstep
      · intro hfull row hrow
        have hrankFull : rank = cutoff := by omega
        have hmiddle := hUpper hrankFull
        by_cases hbefore : row.val < cutoff
        · obtain ⟨hzeros, hunit⟩ := hmiddle row hbefore
          constructor
          · intro readColumn hread
            rw [hPast row (by omega) readColumn]
            exact hzeros readColumn hread
          · intro readColumn hread
            rw [hPast row (by omega) readColumn]
            exact hunit readColumn hread
        · have hnew : row.val = rank := by omega
          have hsuccess : nextRank = rank + 1 := by omega
          have hrowCutoff : row.val = cutoff :=
            hnew.trans hrankFull
          have hcolumnVal : column.val = cutoff := rfl
          constructor
          · intro readColumn hread
            exact hPivotPriorZero row hnew hsuccess
              readColumn (by
                simpa only [hcolumnVal, hrowCutoff] using hread)
          · intro readColumn hread
            have heq : readColumn = column :=
              Fin.ext (by
                simpa only [hcolumnVal, hrowCutoff] using hread)
            subst readColumn
            exact hPivotUnit row hnew hsuccess
      · intro x
        exact (hnextSolution x).trans (hsolution x)

/-- The complete ordinary fold clears every coefficient in each
remaining active row. -/
theorem rationalHistoryGaussianOrdered_finite
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ rank : ℕ,
    ∃ result : RationalRowSystem (Fin m) (Fin n),
      foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        ((0,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
          List.range n) =
      (rank,
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)) ∧
      rank ≤ m ∧
      (∀ row : Fin m, rank ≤ row.val →
        ∀ column : Fin n,
          result.matrix row column = 0) ∧
      result.matrix.rank = A.rank ∧
      ∀ x : Fin n → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x := by
  obtain ⟨rank, result, hfold, hrank,
    _, _, hcleared, hmatrixRank, hsolution⟩ :=
    rationalHistoryGaussianOrdered_prefix A b n le_rfl
  refine ⟨rank, result, hfold, hrank, ?_,
    hmatrixRank, hsolution⟩
  intro row hrow column
  exact hcleared column column.isLt row hrow

end SymPlGH.Bridge
