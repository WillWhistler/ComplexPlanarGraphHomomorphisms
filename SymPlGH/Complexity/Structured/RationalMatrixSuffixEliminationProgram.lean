module

public import SymPlGH.Complexity.Structured.RationalMatrixEliminationCappedFold

/-!
# Physical suffix elimination from a rational matrix word

The physical row frames print every target after the pivot row. The
same source word and supplied unary cap then drive the costed
elimination fold. Exactness is conditional on the ordinary prefix
matrix words fitting the displayed cap.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixSuffixEliminationProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixSuffixEliminationProgram
abbrev RationalMatrixSuffixEliminationProgram.QLL := listBitEncoding QL
abbrev RationalMatrixSuffixEliminationProgram.N := natBitEncoding
abbrev RationalMatrixSuffixEliminationProgram.Control := prodBitEncoding N N
abbrev RationalMatrixSuffixEliminationProgram.MatrixState := prodBitEncoding Control QLL
noncomputable abbrev RationalMatrixSuffixEliminationProgram.CappedState :=
  cappedThreadStateEncoding MatrixState

/-- One standard-TM2 program prints the physical suffix target list
and runs the capped elimination fold over it. -/
noncomputable def rationalMatrixSuffixEliminationProgram :
    Program (ℕ × ((ℕ × ℕ) × List (List ℚ)))
      (ℕ × ((ℕ × ℕ) × List (List ℚ)))
      CappedState CappedState := by
  let state := projectSecond unaryNatBitEncoding MatrixState
  let control := (projectFirst Control QLL).comp state
  let rows := (projectSecond Control QLL).comp state
  let start := (projectSecond N N).comp control
  let targets := rationalMatrixSuffixTargetsProgram.comp
    (start.fanout rows)
  exact rationalMatrixEliminationCappedFold.comp
    ((Program.identity CappedState).fanout targets)

/-- The program runs the capped elimination fold over the rows after the start. -/
@[simp] theorem rationalMatrixSuffixEliminationProgram_run
    (cap column start : ℕ)
    (rows : List (List ℚ)) :
    rationalMatrixSuffixEliminationProgram.run
        (cap, ((column, start), rows)) =
      rationalMatrixEliminationCappedFold.run
        ((cap, ((column, start), rows)),
          rationalMatrixSuffixTargetsProgram.run
            (start, rows)) := by
  rfl

/-- If every prefix state fits under the cap, suffix elimination equals the ordinary elimination
    fold over the rows after the start. -/
theorem rationalMatrixSuffixEliminationProgram_exact
    (cap column start : ℕ)
    (rows : List (List ℚ))
    (hprefix : ∀ consumed remaining,
      rationalMatrixSuffixTargetsProgram.run
          (start, rows) = consumed ++ remaining →
      MatrixState.size
        (stateAfter rationalMatrixEliminationStepProgram.run
          ((column, start), rows) consumed) ≤ cap) :
    rationalMatrixSuffixEliminationProgram.run
        (cap, ((column, start), rows)) =
      (cap, foldWords rationalMatrixEliminationStepProgram.run
        (((column, start), rows),
          rationalMatrixSuffixTargetsProgram.run
            (start, rows))) := by
  rw [rationalMatrixSuffixEliminationProgram_run]
  exact rationalMatrixEliminationCappedFold_exact
    ((column, start), rows) cap
      (rationalMatrixSuffixTargetsProgram.run
        (start, rows)) hprefix

end SymPlGH.Complexity.Structured
