module

public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Complexity.Structured.Finite

/-!
# The reached blocks as a program

Lemma 12.9 (at every node `v` and every column `gamma` whose typed pair lies in `C_0`) and Lemma 12.7, read
in the labelled frame of Lemma 13.27.

Whether a block at a lift is reached from the reading block (`LiftedLetters.Reached`) depends on the datum alone, the
lifted letters and the lines: it is a fixed relation on the lifts and the blocks, a finite table.

* `LiftedLetters.reachedProgram`: **the reached blocks as a program** on the pairs of a lift and a block, for any encoding
  of the lifts; `reachedProgram_run`, `reachedProgram_run_iff`: its run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R n H) (M : MoritaLines R laws)
  (eH : BitEncoding H)

open Classical in
/-- **The reached blocks as a program**: whether the block at the lift is reached from the reading block, read off
the finite table of the relation. -/
def reachedProgram : Program (H × Fin M.blocks) Bool (prodBitEncoding eH (finBitEncoding M.blocks)) boolBitEncoding :=
  ofFiniteDomain _ _ fun x => decide (T.Reached M x.1 x.2)

open Classical in
/-- Running `reachedProgram` decides whether the block `c` is reached from `l`. -/
@[simp] theorem reachedProgram_run (l : H) (c : Fin M.blocks) :
    (T.reachedProgram M eH).run (l, c) = decide (T.Reached M l c) :=
  rfl

open Classical in
/-- Running `reachedProgram` returns `true` exactly when the block `c` is reached from `l`. -/
theorem reachedProgram_run_iff (l : H) (c : Fin M.blocks) : (T.reachedProgram M eH).run (l, c) = true ↔ T.Reached M l c := by
  rw [reachedProgram_run, decide_eq_true_iff]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
