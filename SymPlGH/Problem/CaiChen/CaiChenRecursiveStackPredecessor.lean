module

public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedScalarRequest
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed predecessor context for a recursive marginal request

The active suffix level is a runtime natural. At a positive level,
one recursive scalar request uses the preceding completed packet
record and extends the assigned prefix by the current colour. This
module only prints that context; it does not define a recursive TM2.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print the predecessor packet context from a scalar call's
encoded stack, active suffix level, prefix, and colour. Truncated
subtraction keeps this program total at level zero. -/
noncomputable def stackIndexedScalarPredecessorProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackIndexedSuccessorContext P L)
      (StackIndexedPacketRowContext P L)
      (stackIndexedSuccessorContextEncoding P L)
      (stackIndexedPacketRowContextEncoding P L) := by
  let S := originalMarginalPacketStackEncoding P L
  let A := listBitEncoding (finBitEncoding d)
  let N := natBitEncoding
  let decrement : Program ℕ ℕ N N :=
    subtractSucc.comp
      ((Program.identity N).fanout (constant N N 0))
  let lowered : Program (StackIndexedPacketRowContext P L)
      (StackIndexedPacketRowContext P L)
      (stackIndexedPacketRowContextEncoding P L)
      (stackIndexedPacketRowContextEncoding P L) :=
    (decrement.mapFirst A).mapSecond S
  exact lowered.comp
    (stackIndexedSuccessorRowContextProgram P L)

/-- The predecessor program lowers the level by one. -/
@[simp] theorem stackIndexedScalarPredecessorProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (stackIndexedScalarPredecessorProgram P L).run
      (stack, (level, (pre, colour))) =
        (stack, (level - 1, pre ++ [colour])) := by
  rfl

end SymPlGH.Problem.CaiChen
