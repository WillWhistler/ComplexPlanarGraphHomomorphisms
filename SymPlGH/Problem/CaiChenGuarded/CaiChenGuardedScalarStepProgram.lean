module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarBoundedHost
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed physical call/return transition for one scalar frame

The transition reads the encoded level and answer tag, uses the
guarded pivot selector for descent, prepends one return frame, and
selects/erases the first pending frame on return. All candidates
are finite structured programs; eager branch selection invokes no
recursive scalar client.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A fixed checked code used only as the unreachable default for
decoding an absent optional guarded child. -/
def CaiChenGuardedScalarStepProgram.emptyCheckedRawCSP
    {d : ℕ} {K : Type*}
    (L : WeightedLanguage K d) : CheckedRawCSP L :=
  ⟨{ variableCount := 0, constraints := [] },
    ⟨by intro item h; cases h⟩⟩
open CaiChenGuardedScalarStepProgram

/-- Fixed reset payload for the capped host. It contains no public
instance data and is selected only if the supplied bit cap fails. -/
def guardedScalarControllerReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    GuardedScalarControllerState P L :=
  ([],
    ((emptyCheckedRawCSP L,
      ([], (0, ([], fallback)))), none))

/-- The one-step scalar controller is a standard costed program.
Its fixed defaults are selected only in inactive option branches. -/
noncomputable def guardedScalarControllerStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L) := by
  let F := stackScalarReturnFrameEncoding P
  let FL := listBitEncoding F
  let C := stackScalarRuntimeContextEncoding P L
  let O := optionBitEncoding P.bitEncoding
  let Tail := prodBitEncoding C O
  let S := guardedScalarControllerStateEncoding P L
  let Pair := prodBitEncoding C F
  let frames : Program _ _ S FL := projectFirst FL Tail
  let tail : Program _ _ S Tail := projectSecond FL Tail
  let call : Program _ _ S C :=
    (projectFirst C O).comp tail
  let answer : Program _ _ S O :=
    (projectSecond C O).comp tail
  let StackCall := stackIndexedSuccessorContextEncoding P L
  let Row := prodBitEncoding
    (listBitEncoding (finBitEncoding d)) (finBitEncoding d)
  let Query := prodBitEncoding natBitEncoding Row
  let stackCall : Program _ _ S StackCall :=
    ((projectSecond (checkedRawCSPBitEncoding L) StackCall).comp
      call)
  let query : Program _ _ S Query :=
    (projectSecond
      (originalMarginalPacketStackEncoding P L) Query).comp
        stackCall
  let level : Program _ ℕ S natBitEncoding :=
    (projectFirst natBitEncoding Row).comp query
  let isZero : Program _ Bool S boolBitEncoding :=
    equal.comp
      ((constant S natBitEncoding 0).fanout level)
  let terminal : Program _ P.K S P.bitEncoding :=
    (terminalStackScalarProgram P L fallback).comp call
  let terminalState : Program _ _ S S :=
    frames.fanout
      (call.fanout ((optionSome P.bitEncoding).comp
        terminal))
  let absentState : Program _ _ S S :=
    frames.fanout
      (call.fanout (constant S O (some 0)))
  let guarded : Program _ _ S (optionBitEncoding Pair) :=
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).comp call
  let guardedPresent : Program _ Bool S boolBitEncoding :=
    (optionIsSome Pair).comp guarded
  let defaultCall : StackScalarRuntimeContext P L :=
    (emptyCheckedRawCSP L,
      ([], (0, ([], fallback))))
  let defaultFrame : StackScalarReturnFrame P :=
    ((fallback, []), 0)
  let guardedValue : Program _ _ S Pair :=
    (optionGetD Pair (defaultCall, defaultFrame)).comp guarded
  let child : Program _ _ S C :=
    (projectFirst C F).comp guardedValue
  let frame : Program _ _ S F :=
    (projectSecond C F).comp guardedValue
  let pushed : Program _ _ S FL :=
    (appendFramedList F).comp
      (((singletonFramedList F).comp frame).fanout frames)
  let childState : Program _ _ S S :=
    pushed.fanout
      (child.fanout (constant S O none))
  let positiveState : Program _ _ S S :=
    (selectByBool S).comp
      (guardedPresent.fanout
        (childState.fanout absentState))
  let descending : Program _ _ S S :=
    (selectByBool S).comp
      (isZero.fanout
        (terminalState.fanout positiveState))
  let headRest : Program _ _
      S (prodBitEncoding (optionBitEncoding F) FL) :=
    (selectEraseFramedList F).comp
      ((constant S natBitEncoding 0).fanout frames)
  let headOption : Program _ _ S (optionBitEncoding F) :=
    (projectFirst (optionBitEncoding F) FL).comp headRest
  let headPresent : Program _ Bool S boolBitEncoding :=
    (optionIsSome F).comp headOption
  let head : Program _ _ S F :=
    (optionGetD F defaultFrame).comp headOption
  let rest : Program _ _ S FL :=
    (projectSecond (optionBitEncoding F) FL).comp headRest
  let answerValue : Program _ P.K S P.bitEncoding :=
    (optionGetD P.bitEncoding 0).comp answer
  let resumed : Program _ P.K S P.bitEncoding :=
    (stackScalarReturnFrameResumeProgram P).comp
      (head.fanout answerValue)
  let resumedState : Program _ _ S S :=
    rest.fanout
      (call.fanout
        ((optionSome P.bitEncoding).comp resumed))
  let returning : Program _ _ S S :=
    (selectByBool S).comp
      (headPresent.fanout
        (resumedState.fanout (Program.identity S)))
  let answerPresent : Program _ Bool S boolBitEncoding :=
    (optionIsSome P.bitEncoding).comp answer
  exact (selectByBool S).comp
    (answerPresent.fanout (returning.fanout descending))

/-- Direct run equation before splitting the physical option and
framed-list branches. -/
private theorem guardedScalarControllerStepProgram_raw
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (StackScalarReturnFrame P))
    (call : StackScalarRuntimeContext P L)
    (answer : Option P.K) :
    (guardedScalarControllerStepProgram P L fallback
      operation).run (frames, (call, answer)) =
      let defaultFrame : StackScalarReturnFrame P :=
        ((fallback, []), 0)
      let defaultCall : StackScalarRuntimeContext P L :=
        (emptyCheckedRawCSP L, ([], (0, ([], fallback))))
      let headRest :=
        (selectEraseFramedList
          (stackScalarReturnFrameEncoding P)).run (0, frames)
      let guarded :=
        (stackScalarGuardedPivotCallProgram P L fallback
          operation).run call
      if answer.isSome then
        if headRest.1.isSome then
          (headRest.2,
            (call, some
              ((stackScalarReturnFrameResumeProgram P).run
                (headRest.1.getD defaultFrame,
                  answer.getD 0))))
        else (frames, (call, answer))
      else if decide (0 = call.2.2.1) then
        (frames, (call,
          some ((terminalStackScalarProgram P L fallback).run
            call)))
      else if guarded.isSome then
        let pair := guarded.getD (defaultCall, defaultFrame)
        ([pair.2] ++ frames, (pair.1, none))
      else
        (frames, (call, some 0)) := by
  rfl

/-- The physically assembled machine has exactly the semantic
push/terminal/pop transition on every encoded state. -/
theorem guardedScalarControllerStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : GuardedScalarControllerState P L) :
    (guardedScalarControllerStepProgram P L fallback
      operation).run state =
    guardedScalarControllerStep P L fallback operation
      state := by
  rcases state with ⟨frames, call, answer⟩
  rw [guardedScalarControllerStepProgram_raw]
  cases answer with
  | none =>
      by_cases hzero : call.2.2.1 = 0
      · simp [guardedScalarControllerStep, hzero]
      · have hzero' : ¬ 0 = call.2.2.1 :=
          fun h => hzero h.symm
        cases hcall :
          (stackScalarGuardedPivotCallProgram P L fallback
            operation).run call with
        | none =>
            simp [guardedScalarControllerStep,
              hzero, hzero', hcall]
        | some pair =>
            rcases pair with ⟨child, frame⟩
            simp [guardedScalarControllerStep,
              hzero, hzero', hcall]
  | some value =>
      cases frames with
      | nil =>
          simp [guardedScalarControllerStep,
            selectEraseFramedList_run]
      | cons frame frames =>
          simp [guardedScalarControllerStep,
            selectEraseFramedList_run]

end SymPlGH.Problem.CaiChen
