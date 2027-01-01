module

public import SymPlGH.Complexity.Structured.RationalMatrixColumnStateCap
public import SymPlGH.Complexity.Structured.RationalMatrixSuffixEliminationProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-printed rational one-column elimination

The complete matrix and binary control word print a unary cap before
the physical suffix fold starts. For a rectangular selected column,
the checked source-relative prefix bound proves that the guarded
program returns the ordinary row-operation fold exactly.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixColumnSourceProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixColumnSourceProgram
abbrev RationalMatrixColumnSourceProgram.QLL := listBitEncoding QL
abbrev RationalMatrixColumnSourceProgram.N := natBitEncoding
abbrev RationalMatrixColumnSourceProgram.Control := prodBitEncoding N N
abbrev RationalMatrixColumnSourceProgram.State := prodBitEncoding Control QLL

/-- Print one fixed monomial cap from the complete original state,
then run every physical target after the source row. -/
noncomputable def rationalMatrixSuffixEliminationFromSourceProgram
    (constant exponent : ℕ) :
    Program ((ℕ × ℕ) × List (List ℚ))
      ((ℕ × ℕ) × List (List ℚ)) State State := by
  let cap := physicalMonomialBudget State constant exponent
  let input := cap.fanout (Program.identity State)
  exact (projectSecond unaryNatBitEncoding State).comp
    (rationalMatrixSuffixEliminationProgram.comp input)

/-- The program runs suffix elimination with the cap printed from the state size. -/
@[simp] theorem rationalMatrixSuffixEliminationFromSourceProgram_run
    (constant exponent column start : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixSuffixEliminationFromSourceProgram
      constant exponent).run ((column, start), rows) =
    (rationalMatrixSuffixEliminationProgram.run
      (constant *
        (State.size ((column, start), rows) + 1) ^ exponent,
        ((column, start), rows))).2 := by
  change (rationalMatrixSuffixEliminationProgram.run
    ((physicalMonomialBudget State constant exponent).run
      ((column, start), rows),
      ((column, start), rows))).2 = _
  rw [physicalMonomialBudget_run]

/-- One chosen uniform unary cap makes the source program exact on
every rectangular source matrix and in-range source pivot row. -/
theorem rationalMatrixSuffixEliminationFromSource_exact :
    ∃ constant exponent : ℕ,
      ∀ (column start : ℕ) (rows : List (List ℚ))
        (_hstart : start < rows.length)
        (_hcolumn : ∀ target ∈
          rationalMatrixSuffixTargetsProgram.run (start, rows),
          column < (rows[target]?.getD []).length),
      (rationalMatrixSuffixEliminationFromSourceProgram
        constant exponent).run ((column, start), rows) =
      (foldWords rationalMatrixEliminationStepProgram.run
        (((column, start), rows),
          rationalMatrixSuffixTargetsProgram.run
            (start, rows))) := by
  obtain ⟨constant, exponent, hcap⟩ :=
    rationalMatrixEliminationFold_prefix_stateCap
  refine ⟨constant, exponent, ?_⟩
  intro column start rows hstart hcolumn
  let targets :=
    rationalMatrixSuffixTargetsProgram.run (start, rows)
  have htargets : ∀ target ∈ targets,
      target < rows.length ∧
      column < (rows[target]?.getD []).length ∧
      target ≠ start := by
    intro target htarget
    have hbounds :=
      rationalMatrixSuffixTargetsProgram_mem_bounds
        start rows target htarget
    exact ⟨hbounds.2, hcolumn target htarget,
      by omega⟩
  have hprefix : ∀ consumed remaining,
      targets = consumed ++ remaining →
      State.size
        (stateAfter rationalMatrixEliminationStepProgram.run
          ((column, start), rows) consumed) ≤
        constant *
          (State.size ((column, start), rows) + 1) ^
            exponent := by
    intro consumed remaining hsplit
    exact hcap rows column start targets hstart htargets
      (rationalMatrixSuffixTargetsProgram_nodup start rows)
        consumed remaining hsplit
  rw [rationalMatrixSuffixEliminationFromSourceProgram_run]
  rw [rationalMatrixSuffixEliminationProgram_exact
    (constant *
      (State.size ((column, start), rows) + 1) ^ exponent)
      column start rows hprefix]

end SymPlGH.Complexity.Structured
