module

public import SymPlGH.Reduction.ExactProgram
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A recoverable one-query reduction as a structured finite query

The source-to-target compiler and scalar decoder in `ProgramRecovery`
already carry standard bit-machine and output-size certificates. This
adapter supplies the singleton query-list writer and a total answer-list
reader. It does not assume that the decoder can recognize arbitrary
oracle answers as natural numbers: that obligation stays in the supplied
recovery program.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

/-- Turn a costed one-query recovery reduction into the composable
finite-query currency. An empty answer list is assigned a fixed default;
the correctness theorem only uses the actual singleton answer. -/
noncomputable def ProgramRecovery.toStructuredFiniteQuery
    {Source Target SourceValue TargetValue : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    {sourceValueEncoding : BitEncoding SourceValue}
    {targetValueEncoding : BitEncoding TargetValue}
    {source : Source → SourceValue}
    {target : Target → TargetValue}
    (reduction : ProgramRecovery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (default : TargetValue) :
    StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target where
  queries input := [reduction.transformProgram.run input]
  recover input answers := reduction.recoverProgram.run
    (input, answers[0]?.getD default)
  correct input := by
    simpa using reduction.correct input
  queryProgram := (singletonFramedList targetEncoding).comp
    reduction.transformProgram
  recoveryProgram := by
    let I := sourceEncoding
    let V := targetValueEncoding
    let A := listBitEncoding V
    let pair := prodBitEncoding I A
    let sourceProgram := projectFirst I A
    let answersProgram := projectSecond I A
    let first := (selectFramedListGetD V default).comp
      ((constant pair natBitEncoding 0).fanout answersProgram)
    exact reduction.recoverProgram.comp
      (sourceProgram.fanout first)
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The structured finite-query reduction of a program recovery makes the single program query. -/
@[simp] theorem ProgramRecovery.toStructuredFiniteQuery_queries
    {Source Target SourceValue TargetValue : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    {sourceValueEncoding : BitEncoding SourceValue}
    {targetValueEncoding : BitEncoding TargetValue}
    {source : Source → SourceValue}
    {target : Target → TargetValue}
    (reduction : ProgramRecovery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (default : TargetValue) (input : Source) :
    (reduction.toStructuredFiniteQuery default).queries input =
      [reduction.transformProgram.run input] := rfl

end SymPlGH.Reduction.Exact
