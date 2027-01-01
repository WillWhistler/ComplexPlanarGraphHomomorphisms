module

public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.Route.RoutePcLength

/-!
# The compressed program with its standalone nodes is nonempty

Lemma 14.23: the compressed program of the cut graph extends the compiled replay, which ends with the
empty word, and the standalone nodes of an output with sharing are placed after it (`compactProg_compactDecoW_pos`).
So the compressed program of the walk at every input has a node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Compact

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The compressed program with the standalone nodes of an output placed after it is nonempty** (Lemma 14.34). -/
theorem compactProg_compactDecoW_pos (S : SharedPositions R) (p : MacroState) (Cs : KeyRuns.CState)
    (cuts : List (ℕ × ℕ)) : 0 < (compactProg S (KeyRuns.compactDecoW p Cs cuts)).length := by
  rw [length_compactProg]
  exact Nat.lt_of_lt_of_le (KeyRuns.compactDecoW_pos _ _ _) (Nat.le_add_right _ _)

end Compact

end SymPlGH.Record.Direct
