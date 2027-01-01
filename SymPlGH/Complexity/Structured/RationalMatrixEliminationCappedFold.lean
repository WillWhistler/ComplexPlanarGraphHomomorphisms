module

public import SymPlGH.Complexity.Structured.RationalMatrixSuffixTargetsProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped physical fold of rational row eliminations

A framed target list drives repeated single-row elimination. The
state retains the chosen column and source row. A unary cap is checked
after every row edit; exactness holds when the ordinary intermediate
matrix words fit that cap.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixEliminationCappedFold.QL := listBitEncoding ratBitEncoding
open RationalMatrixEliminationCappedFold
abbrev RationalMatrixEliminationCappedFold.QLL := listBitEncoding QL
abbrev RationalMatrixEliminationCappedFold.N := natBitEncoding
abbrev RationalMatrixEliminationCappedFold.Control := prodBitEncoding N N
abbrev RationalMatrixEliminationCappedFold.State := prodBitEncoding Control QLL

/-- One elimination update with source column and pivot row retained
throughout the fold. -/
noncomputable def rationalMatrixEliminationStepProgram :
    Program ((((ℕ × ℕ) × List (List ℚ)) × ℕ))
      ((ℕ × ℕ) × List (List ℚ))
      (prodBitEncoding State N) State := by
  let state := projectFirst State N
  let target := projectSecond State N
  let control := (projectFirst Control QLL).comp state
  let rows := (projectSecond Control QLL).comp state
  let edited := rationalColumnEliminateRowProgram.comp
    ((control.fanout target).fanout rows)
  exact control.fanout edited

/-- One elimination step clears the column entry of the target row using the source row, keeping
    the control data. -/
@[simp] theorem rationalMatrixEliminationStepProgram_run
    (column source target : ℕ)
    (rows : List (List ℚ)) :
    rationalMatrixEliminationStepProgram.run
        (((column, source), rows), target) =
      ((column, source),
        rationalColumnEliminateRowProgram.run
          (((column, source), target), rows)) := by
  simp [rationalMatrixEliminationStepProgram]

/-- A standard-TM2 fold whose cap protects intermediate matrix-word
size on every physical target list. -/
noncomputable def rationalMatrixEliminationCappedFold :
    Program
      ((ℕ × ((ℕ × ℕ) × List (List ℚ))) × List ℕ)
      (ℕ × ((ℕ × ℕ) × List (List ℚ)))
      (inputEncoding (cappedThreadStateEncoding State) N)
      (cappedThreadStateEncoding State) :=
  cappedThreadFold State N
    rationalMatrixEliminationStepProgram
    ((0, 0), [])

/-- If every prefix state fits under the cap, the capped elimination fold equals the ordinary fold. -/
theorem rationalMatrixEliminationCappedFold_exact
    (initial : (ℕ × ℕ) × List (List ℚ))
    (cap : ℕ) (targets : List ℕ)
    (hprefix : ∀ consumed remaining,
      targets = consumed ++ remaining →
      State.size
        (stateAfter rationalMatrixEliminationStepProgram.run
          initial consumed) ≤ cap) :
    rationalMatrixEliminationCappedFold.run
        ((cap, initial), targets) =
      (cap, foldWords rationalMatrixEliminationStepProgram.run
        (initial, targets)) :=
  cappedThreadFold_run_of_prefixBound State N
    rationalMatrixEliminationStepProgram ((0, 0), [])
      initial cap targets hprefix

/-- A physical row absent from the target list is unchanged
throughout the ordinary elimination fold. -/
theorem rationalMatrixEliminationFold_other_row
    (column source readRow : ℕ) (rows : List (List ℚ))
    (targets : List ℕ)
    (hread : readRow < rows.length)
    (hnot : ∀ target ∈ targets, target ≠ readRow) :
    ((foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).2)[readRow]?.getD [] =
        rows[readRow]?.getD [] := by
  induction targets generalizing rows with
  | nil => rfl
  | cons target rest ih =>
      let edited := rationalColumnEliminateRowProgram.run
        (((column, source), target), rows)
      have htarget : target ≠ readRow :=
        hnot target (by simp)
      have hrest : ∀ next ∈ rest, next ≠ readRow := by
        intro next hnext
        exact hnot next (by simp [hnext])
      have hread' : readRow < edited.length := by
        rw [rationalColumnEliminateRowProgram_length]
        exact hread
      have hsame : edited[readRow]?.getD [] =
          rows[readRow]?.getD [] :=
        rationalColumnEliminateRowProgram_other_row
          column source target readRow rows hread
            htarget.symm
      change ((foldWords
        rationalMatrixEliminationStepProgram.run
          (((column, source), edited), rest)).2)[readRow]?.getD
            [] = rows[readRow]?.getD []
      exact (ih edited hread' hrest).trans hsame

/-- The source pivot row is unchanged when it is not a target. -/
theorem rationalMatrixEliminationFold_source_row
    (column source : ℕ) (rows : List (List ℚ))
    (targets : List ℕ)
    (hsource : source < rows.length)
    (hnot : ∀ target ∈ targets, target ≠ source) :
    ((foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).2)[source]?.getD [] =
        rows[source]?.getD [] :=
  rationalMatrixEliminationFold_other_row
    column source source rows targets hsource hnot

/-- The elimination fold keeps the column and source row unchanged. -/
theorem rationalMatrixEliminationFold_control
    (column source : ℕ) (rows : List (List ℚ))
    (targets : List ℕ) :
    (foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).1 =
        (column, source) := by
  induction targets generalizing rows with
  | nil => rfl
  | cons target rest ih =>
      change (foldWords
        rationalMatrixEliminationStepProgram.run
          (((column, source),
            rationalColumnEliminateRowProgram.run
              (((column, source), target), rows)), rest)).1 = _
      exact ih _

/-- The elimination fold preserves the number of rows. -/
theorem rationalMatrixEliminationFold_length
    (column source : ℕ) (rows : List (List ℚ))
    (targets : List ℕ) :
    (foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).2.length =
        rows.length := by
  induction targets generalizing rows with
  | nil => rfl
  | cons target rest ih =>
      let edited := rationalColumnEliminateRowProgram.run
        (((column, source), target), rows)
      change (foldWords
        rationalMatrixEliminationStepProgram.run
          (((column, source), edited), rest)).2.length =
            rows.length
      rw [ih edited]
      exact rationalColumnEliminateRowProgram_length
        column source target rows

end SymPlGH.Complexity.Structured
