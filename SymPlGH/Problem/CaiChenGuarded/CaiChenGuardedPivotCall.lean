module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedPivotCandidate
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Guarded positive-level pivot call

The source-bearing runtime input names the active suffix level. A
recursive call is printed only at a positive level with a present
normalized packet. The optional output contains the child scalar
context and its return frame; no scalar answer is computed here.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print an optional positive-level child call and return frame.
Level zero and an absent packet produce no recursive request. -/
noncomputable def stackScalarGuardedPivotCallProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (StackScalarRuntimeContext P L)
      (Option (StackScalarRuntimeContext P L ×
        StackScalarReturnFrame P))
      (stackScalarRuntimeContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding
          (stackScalarRuntimeContextEncoding P L)
          (stackScalarReturnFrameEncoding P))) := by
  let C := checkedRawCSPBitEncoding L
  let S := originalMarginalPacketStackEncoding P L
  let N := natBitEncoding
  let D := finBitEncoding d
  let A := listBitEncoding D
  let Tail := prodBitEncoding A D
  let Query := prodBitEncoding N Tail
  let StackCall := stackIndexedSuccessorContextEncoding P L
  let Row := stackIndexedPacketRowContextEncoding P L
  let In := stackScalarRuntimeContextEncoding P L
  let Packet := optionBitEncoding
    (prodBitEncoding D (listBitEncoding P.bitEncoding))
  let Result := prodBitEncoding In
    (stackScalarReturnFrameEncoding P)
  let OptionResult := optionBitEncoding Result
  let call : Program _ _ In StackCall :=
    projectSecond C StackCall
  let query : Program _ _ In Query :=
    (projectSecond S Query).comp call
  let level : Program _ _ In N :=
    (projectFirst N Tail).comp query
  let zero : Program _ ℕ In N := constant In N 0
  let positive : Program _ Bool In boolBitEncoding :=
    lessThan.comp (zero.fanout level)
  let predecessor := runtimeStackScalarPredecessorProgram P L
  let row : Program _ _ In Row :=
    (projectSecond C Row).comp predecessor
  let packet : Program _ _ In Packet :=
    (stackIndexedNormalizedPacketProgram P L fallback
      operation).comp row
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome
      (prodBitEncoding D
        (listBitEncoding P.bitEncoding))).comp packet
  let enabled : Program _ Bool In boolBitEncoding :=
    andBoolProgram.comp (positive.fanout present)
  let candidate : Program _ _ In OptionResult :=
    (optionSome Result).comp
      (stackScalarPivotCandidateProgram P L fallback operation)
  let absent : Program _ _ In OptionResult :=
    constant In OptionResult none
  exact (selectByBool OptionResult).comp
    (enabled.fanout (candidate.fanout absent))

/-- The guarded pivot call returns the pivot candidate when the level is positive and the packet
    one level down at the extended prefix exists, and `none` otherwise. -/
@[simp] theorem stackScalarGuardedPivotCallProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level, (pre, colour)))) =
      let packet :=
        (stackIndexedNormalizedPacketProgram P L fallback
          operation).run
            (stack, (level - 1, pre ++ [colour]))
      if decide (0 < level) && packet.isSome then
        some ((stackScalarPivotCandidateProgram P L fallback
          operation).run
            (input, (stack, (level, (pre, colour)))))
      else none := by
  rfl

end SymPlGH.Problem.CaiChen
