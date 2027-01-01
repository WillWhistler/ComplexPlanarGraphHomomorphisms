module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold

/-!
# Echelon invariant for one finite rational column

With a unit source pivot, each distinct target row is cleared in
the selected column. Later edits to other rows leave earlier zero
entries and the unit source pivot unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- A row absent from the target list is unchanged by every
elementary row addition in the finite column fold. -/
theorem rationalColumnEliminateFiniteFold_other_row
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source row : Fin m)
    (targets : List (Fin m))
    (hother : ∀ target ∈ targets, target ≠ row) :
    ∀ readColumn : Fin n,
      (rationalColumnEliminateFiniteFold A b column source
        targets).matrix row readColumn =
        A row readColumn := by
  induction targets generalizing A b with
  | nil =>
      intro readColumn
      rfl
  | cons target rest ih =>
      have htarget : target ≠ row :=
        hother target (by simp)
      have hrest : ∀ next ∈ rest, next ≠ row := by
        intro next hnext
        exact hother next (by simp [hnext])
      intro readColumn
      calc
        (rationalColumnEliminateFiniteFold A b column source
          (target :: rest)).matrix row readColumn =
          (rationalAddRowMatrix A target source
            (-A target column)) row readColumn := by
              exact ih _ _ hrest readColumn
        _ = A row readColumn := by
          simp [rationalAddRowMatrix, htarget.symm]

/-- The source pivot remains one and every distinct target entry
becomes zero after the full finite row-addition word. -/
theorem rationalColumnEliminateFiniteFold_echelon
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source : Fin m)
    (targets : List (Fin m))
    (hunit : A source column = 1)
    (hother : ∀ target ∈ targets, source ≠ target)
    (hnodup : targets.Nodup) :
    (rationalColumnEliminateFiniteFold A b column source
      targets).matrix source column = 1 ∧
    ∀ target ∈ targets,
      (rationalColumnEliminateFiniteFold A b column source
        targets).matrix target column = 0 := by
  induction targets generalizing A b with
  | nil =>
      exact ⟨hunit, by simp⟩
  | cons target rest ih =>
      let updatedA := rationalAddRowMatrix A target source
        (-A target column)
      let updatedB := rationalAddRowRHS b target source
        (-A target column)
      have htargetOther : source ≠ target :=
        hother target (by simp)
      have hrestOther : ∀ next ∈ rest, source ≠ next := by
        intro next hnext
        exact hother next (by simp [hnext])
      have hunit' : updatedA source column = 1 := by
        simpa [updatedA, rationalAddRowMatrix, htargetOther]
          using hunit
      have htargetZero : updatedA target column = 0 := by
        simp [updatedA, rationalAddRowMatrix, hunit]
      have hrestNodup : rest.Nodup :=
        (List.nodup_cons.mp hnodup).2
      have hremaining := ih updatedA updatedB hunit'
        hrestOther hrestNodup
      constructor
      · exact hremaining.1
      · intro readRow hread
        rcases List.mem_cons.mp hread with heq | hmem
        · rw [heq]
          have hnot : ∀ next ∈ rest, next ≠ target := by
            intro next hnext heq
            subst next
            exact (List.nodup_cons.mp hnodup).1 hnext
          calc
            (rationalColumnEliminateFiniteFold A b column source
              (target :: rest)).matrix target column =
              updatedA target column :=
                rationalColumnEliminateFiniteFold_other_row
                  updatedA updatedB column source target rest
                    hnot column
            _ = 0 := htargetZero
        · exact hremaining.2 readRow hmem

/-- The suffix targets are distinct. -/
theorem rationalMatrixSuffixFinTargets_nodup
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (start : Fin m) :
    (rationalMatrixSuffixFinTargets A b start).Nodup := by
  have hnum := rationalMatrixSuffixTargetsProgram_nodup
    start.val
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
  rw [← rationalMatrixSuffixFinTargets_values A b start] at hnum
  exact hnum.of_map Fin.val

/-- The finite suffix fold clears exactly the selected later rows,
while retaining its unit source pivot. -/
theorem rationalMatrixSuffixFinite_echelon
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m)
    (hunit : A start column = 1) :
    (rationalColumnEliminateFiniteFold A b column start
      (rationalMatrixSuffixFinTargets A b start)).matrix
        start column = 1 ∧
    ∀ target ∈ rationalMatrixSuffixFinTargets A b start,
      (rationalColumnEliminateFiniteFold A b column start
        (rationalMatrixSuffixFinTargets A b start)).matrix
          target column = 0 :=
  rationalColumnEliminateFiniteFold_echelon A b column start
    (rationalMatrixSuffixFinTargets A b start) hunit
    (rationalMatrixSuffixFinTargets_other A b start)
    (rationalMatrixSuffixFinTargets_nodup A b start)

end SymPlGH.Bridge
