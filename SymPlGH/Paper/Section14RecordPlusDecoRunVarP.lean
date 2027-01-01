module

public import SymPlGH.Paper.Section14RecordPlusDecoRunStarts
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Even.Direct.Route.RouteStatePrograms

/-!
# The leg of a code, as a program (Section 14.10)

The leg `(i, j, o)` named by the code of a marker (`legOfCode`) is computed from the code by unpairing
(`legOfCodeP`, `legOfCodeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record

/-- The leg of a code as a program. -/
def legOfCodeP {J : Type} {eJ : BitEncoding J} (m : Program J ℕ eJ NB) :
    Program J (ℕ × ℕ × ℕ) eJ (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  ((projectFirst NB NB).comp (unpairProgram.comp m)).fanout
    (unpairProgram.comp ((projectSecond NB NB).comp (unpairProgram.comp m)))

@[simp] theorem legOfCodeP_run {J : Type} {eJ : BitEncoding J} (m : Program J ℕ eJ NB) (x : J) :
    (legOfCodeP m).run x = legOfCode (m.run x) := by
  simp [legOfCodeP, legOfCode]

end SymPlGH.Paper.Section14Record
