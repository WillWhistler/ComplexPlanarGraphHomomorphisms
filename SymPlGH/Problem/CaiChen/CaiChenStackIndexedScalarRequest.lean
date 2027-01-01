module

public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedPivotQueries
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# One scalar request through a completed packet stack

The same machine handles every encoded stack index. It selects a
stored normalized packet, makes zero or one request to a supplied
uniform higher-coordinate scalar client, and recovers the next
marginal coordinate. The client receives the complete runtime stack;
no completed record is captured as a program constant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A packet stack with a successor index. -/
abbrev StackIndexedSuccessorContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  OriginalMarginalPacketStack P L ×
    (ℕ × (List (Fin d) × Fin d))

/-- The bit encoding of `StackIndexedSuccessorContext P L`. -/
noncomputable def stackIndexedSuccessorContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (StackIndexedSuccessorContext P L) :=
  prodBitEncoding
    (originalMarginalPacketStackEncoding P L)
    (prodBitEncoding natBitEncoding
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        (finBitEncoding d)))

/-- Extend the successor query prefix by its selected colour while
retaining the whole stack and its runtime index. -/
noncomputable def stackIndexedSuccessorRowContextProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackIndexedSuccessorContext P L)
      (StackIndexedPacketRowContext P L)
      (stackIndexedSuccessorContextEncoding P L)
      (stackIndexedPacketRowContextEncoding P L) := by
  let S := originalMarginalPacketStackEncoding P L
  let D := finBitEncoding d
  let A := listBitEncoding D
  let Tail := prodBitEncoding A D
  let Query := prodBitEncoding natBitEncoding Tail
  let In := stackIndexedSuccessorContextEncoding P L
  let stack : Program _ _ In S := projectFirst S Query
  let query : Program _ _ In Query := projectSecond S Query
  let index : Program _ _ In natBitEncoding :=
    (projectFirst natBitEncoding Tail).comp query
  let tail : Program _ _ In Tail :=
    (projectSecond natBitEncoding Tail).comp query
  let pre : Program _ _ In A :=
    (projectFirst A D).comp tail
  let colour : Program _ _ In D :=
    (projectSecond A D).comp tail
  let last : Program _ _ In A :=
    (singletonFramedList D).comp colour
  let extended : Program _ _ In A :=
    (appendFramedList D).comp (pre.fanout last)
  exact stack.fanout (index.fanout extended)

/-- The successor row context extends the prefix by the colour. -/
@[simp] theorem stackIndexedSuccessorRowContextProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d)) (colour : Fin d) :
    (stackIndexedSuccessorRowContextProgram P L).run
      (stack, (index, (pre, colour))) =
        (stack, (index, pre ++ [colour])) := by
  rfl

/-- One uniform indexed successor using a supplied costed scalar
client on the same stack and index. This is one step of the numeric
recurrence; the client is an explicit input resource. -/
noncomputable def stackIndexedScalarRequestProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (higherScalar : Program
      (StackIndexedPacketRowContext P L × Fin d) P.K
      (prodBitEncoding
        (stackIndexedPacketRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (StackIndexedSuccessorContext P L) P.K
      (stackIndexedSuccessorContextEncoding P L)
      P.bitEncoding := by
  let higher := stackIndexedSuccessorRowContextProgram P L
  let packet := stackIndexedNormalizedPacketProgram
    P L fallback operation
  let queries := stackIndexedPivotQueriesProgram
    P L fallback packet
  let answers := mapFramedList higherScalar
  let recovery := stackIndexedPivotRecoveryProgram
    P L fallback packet
  exact recovery.comp
    (higher.fanout ((answers.comp queries).comp higher))

/-- The stack-indexed scalar request program recovers the pivot value from the higher scalar
    answers to the pivot queries of the context with the prefix extended by `colour`. -/
@[simp] theorem stackIndexedScalarRequestProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (higherScalar : Program
      (StackIndexedPacketRowContext P L × Fin d) P.K
      (prodBitEncoding
        (stackIndexedPacketRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d)) (colour : Fin d) :
    (stackIndexedScalarRequestProgram P L fallback
      operation higherScalar).run
        (stack, (index, (pre, colour))) =
      let context : StackIndexedPacketRowContext P L :=
        (stack, (index, pre ++ [colour]))
      (stackIndexedPivotRecoveryProgram P L fallback
        (stackIndexedNormalizedPacketProgram P L fallback
          operation)).run
        (context,
          ((stackIndexedPivotQueriesProgram P L fallback
            (stackIndexedNormalizedPacketProgram P L fallback
              operation)).run context).map higherScalar.run) := by
  rfl

end SymPlGH.Problem.CaiChen
