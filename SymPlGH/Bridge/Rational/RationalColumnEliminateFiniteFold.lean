module

public import SymPlGH.Bridge.Rational.RationalColumnPivotFinite
public import SymPlGH.Complexity.Structured.RationalMatrixSuffixEliminationProgram

/-!
# Finite-system semantics of a rational elimination word

Every target row chooses its multiplier from the current augmented
system. The physical row program prints that same elementary update.
For a target list excluding the source row, the whole word preserves
the original inhomogeneous solution set.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {m n : ℕ}

/-- The semantic finite system after a typed list of target rows. -/
noncomputable def rationalColumnEliminateFiniteFold
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source : Fin m) :
    List (Fin m) → RationalRowSystem (Fin m) (Fin n)
  | [] => ⟨A, b⟩
  | target :: rest =>
      rationalColumnEliminateFiniteFold
        (rationalAddRowMatrix A target source
          (-A target column))
        (rationalAddRowRHS b target source
          (-A target column))
        column source rest

/-- Eliminating a column does not change the solutions of a rational system. -/
theorem rationalColumnEliminateFiniteFold_solution_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source : Fin m)
    (targets : List (Fin m))
    (hother : ∀ target ∈ targets, source ≠ target)
    (x : Fin n → ℚ) :
    RationalSystem
        (rationalColumnEliminateFiniteFold A b column source
          targets).matrix
        (rationalColumnEliminateFiniteFold A b column source
          targets).rhs x ↔
      RationalSystem A b x := by
  induction targets generalizing A b with
  | nil => rfl
  | cons target rest ih =>
      have htarget : source ≠ target :=
        hother target (by simp)
      have hrest : ∀ next ∈ rest, source ≠ next := by
        intro next hnext
        exact hother next (by simp [hnext])
      change RationalSystem
          (rationalColumnEliminateFiniteFold
            (rationalAddRowMatrix A target source
              (-A target column))
            (rationalAddRowRHS b target source
              (-A target column)) column source rest).matrix
          (rationalColumnEliminateFiniteFold
            (rationalAddRowMatrix A target source
              (-A target column))
            (rationalAddRowRHS b target source
              (-A target column)) column source rest).rhs x ↔
        RationalSystem A b x
      exact (ih _ _ hrest).trans
        (rationalAddRow_solution_iff A b x target source
          (-A target column) htarget)

/-- The physical framed-list fold prints the augmented matrix of
the semantic typed elimination word. -/
theorem rationalMatrixEliminationFold_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source : Fin m)
    (targets : List (Fin m)) :
    (foldWords rationalMatrixEliminationStepProgram.run
      (((column.val, source.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)),
        targets.map Fin.val)).2 =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalColumnEliminateFiniteFold A b column source
            targets).matrix
          (rationalColumnEliminateFiniteFold A b column source
            targets).rhs row) := by
  induction targets generalizing A b with
  | nil => rfl
  | cons target rest ih =>
      simp only [List.map_cons, foldWords, List.foldl_cons,
        rationalMatrixEliminationStepProgram_run]
      rw [rationalColumnEliminateRowProgram_augmented]
      exact ih
        (rationalAddRowMatrix A target source
          (-A target column))
        (rationalAddRowRHS b target source
          (-A target column))

/-- Every physically printed suffix target has a typed row index in
an aligned finite matrix. -/
noncomputable def rationalMatrixSuffixFinTargets
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (start : Fin m) : List (Fin m) := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  let targets := rationalMatrixSuffixTargetsProgram.run
    (start.val, rows)
  exact targets.attach.map fun index =>
    ⟨index.val, by
      have hbound :=
        (rationalMatrixSuffixTargetsProgram_mem_bounds
          start.val rows index.val index.property).2
      simpa only [rows, List.length_ofFn] using hbound⟩

/-- The finite suffix targets list the numbers of the rows after the start row. -/
@[simp] theorem rationalMatrixSuffixFinTargets_values
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (start : Fin m) :
    (rationalMatrixSuffixFinTargets A b start).map Fin.val =
      rationalMatrixSuffixTargetsProgram.run
        (start.val,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) := by
  simp [rationalMatrixSuffixFinTargets,
    List.map_map]

/-- The suffix targets are rows other than the start. -/
theorem rationalMatrixSuffixFinTargets_other
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (start : Fin m) :
    ∀ target ∈ rationalMatrixSuffixFinTargets A b start,
      start ≠ target := by
  intro target htarget heq
  subst target
  have hvalue : start.val ∈
      rationalMatrixSuffixTargetsProgram.run
        (start.val,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) := by
    rw [← rationalMatrixSuffixFinTargets_values A b start]
    exact List.mem_map.mpr ⟨start, htarget, rfl⟩
  have hafter :=
    (rationalMatrixSuffixTargetsProgram_mem_bounds
      start.val _ start.val hvalue).1
  omega

/-- The semantic system printed by the exact suffix pass has
precisely the original solutions. -/
theorem rationalMatrixSuffixFinTargets_solution_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m)
    (x : Fin n → ℚ) :
    RationalSystem
        (rationalColumnEliminateFiniteFold A b column start
          (rationalMatrixSuffixFinTargets A b start)).matrix
        (rationalColumnEliminateFiniteFold A b column start
          (rationalMatrixSuffixFinTargets A b start)).rhs x ↔
      RationalSystem A b x :=
  rationalColumnEliminateFiniteFold_solution_iff A b column start
    (rationalMatrixSuffixFinTargets A b start)
    (rationalMatrixSuffixFinTargets_other A b start) x

end SymPlGH.Bridge
