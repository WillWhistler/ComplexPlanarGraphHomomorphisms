module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveGuardedPrefixQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackEnterFromFrame
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# One nonrecursive adaptive nonterminal stack step

A guarded weighted-ray query is made once. Unsupported prefixes and
exact-cache hits return a type row to the parent stack. A supported
cache miss enters the current frame and prints its physical next
values from the supplied Mal'tsev frame. This program executes no
recursive child client; the physical stack carries that work.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptivePhysicalNonterminalStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptivePhysicalNonterminalStep (d : ℕ) := listBitEncoding (F_caiChenAdaptivePhysicalNonterminalStep d)
abbrev Rows_caiChenAdaptivePhysicalNonterminalStep (d : ℕ) := listBitEncoding (Row_caiChenAdaptivePhysicalNonterminalStep d)
abbrev CaiChenAdaptivePhysicalNonterminalStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptivePhysicalNonterminalStep d)
open CaiChenAdaptivePhysicalNonterminalStep
abbrev CaiChenAdaptivePhysicalNonterminalStep.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptivePhysicalNonterminalStep d)
noncomputable abbrev CaiChenAdaptivePhysicalNonterminalStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptivePhysicalNonterminalStep {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptivePhysicalNonterminalStep.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptivePhysicalNonterminalStep P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptivePhysicalNonterminalStep d))
noncomputable abbrev CaiChenAdaptivePhysicalNonterminalStep.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptivePhysicalNonterminalStep.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptivePhysicalNonterminalStep d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptivePhysicalNonterminalStep d))))
abbrev CaiChenAdaptivePhysicalNonterminalStep.Stack (d : ℕ) :=
  physicalTypeStackEncoding d
abbrev StackLast (d : ℕ) :=
  prodBitEncoding (Stack d) (Row_caiChenAdaptivePhysicalNonterminalStep d)
noncomputable abbrev Input_caiChenAdaptivePhysicalNonterminalStep {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (StackLast d)
noncomputable abbrev CaiChenAdaptivePhysicalNonterminalStep.Packet {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Input_caiChenAdaptivePhysicalNonterminalStep P L) (Answer P)

abbrev CaiChenAdaptivePhysicalNonterminalStep.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
    List (List P.K))
abbrev CaiChenAdaptivePhysicalNonterminalStep.AnswerValue {d : ℕ}
    (P : Presentation d) :=
  Option (List (Fin d)) ×
    (List (List P.K) ×
      (ℕ × Option (List (Fin d))))
abbrev CaiChenAdaptivePhysicalNonterminalStep.InputValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  SourceValue P L ×
    (List (PhysicalTypeStackFrame d) × List (Fin d))

/-- Resolve one already guarded query result into a literal physical
stack update. The query's numeric registry is always carried out;
the physical cache changes only in the separate terminal step or
later finalization. -/
noncomputable def publicAdaptivePhysicalNonterminalResolveProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (InputValue P L × AnswerValue P)
      (AdaptivePhysicalSearchState P)
      (Packet P L)
      (adaptivePhysicalSearchStateEncoding P) := by
  let In := Packet P L
  let S := Source P L
  let A := Answer P
  let G := Registry P
  let C := Cache d
  let R := Row_caiChenAdaptivePhysicalNonterminalStep d
  let T := Stack d
  let TL := StackLast d
  let SC := prodBitEncoding T C
  let M := physicalTypeSearchStateEncoding d
  let input : Program _ (InputValue P L) In
      (Input_caiChenAdaptivePhysicalNonterminalStep P L) :=
    projectFirst (Input_caiChenAdaptivePhysicalNonterminalStep P L) A
  let answer : Program _ (AnswerValue P) In A :=
    projectSecond (Input_caiChenAdaptivePhysicalNonterminalStep P L) A
  let source : Program _ (SourceValue P L)
      In S :=
    (projectFirst S TL).comp input
  let stackLast : Program _
      (List (PhysicalTypeStackFrame d) × List (Fin d))
      In TL :=
    (projectSecond S TL).comp input
  let stack : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (projectFirst T R).comp stackLast
  let lastRow : Program _ (List (Fin d)) In R :=
    (projectSecond T R).comp stackLast
  let registry : Program _ (List (List P.K))
      In G :=
    (projectFirst G
      (prodBitEncoding natBitEncoding
        (optionBitEncoding R))).comp
      ((projectSecond (optionBitEncoding R)
        (prodBitEncoding G
          (prodBitEncoding natBitEncoding
            (optionBitEncoding R)))).comp answer)
  let optionFull : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (projectFirst (optionBitEncoding R)
      (prodBitEncoding G
        (prodBitEncoding natBitEncoding
          (optionBitEncoding R)))).comp answer
  let support : Program _ Bool In boolBitEncoding :=
    (optionIsSome R).comp optionFull
  let named : Program _
      (ℕ × Option (List (Fin d)))
      In (prodBitEncoding natBitEncoding
        (optionBitEncoding R)) :=
    (projectSecond G
      (prodBitEncoding natBitEncoding
        (optionBitEncoding R))).comp
      ((projectSecond (optionBitEncoding R)
        (prodBitEncoding G
          (prodBitEncoding natBitEncoding
            (optionBitEncoding R)))).comp answer)
  let optionHit : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (projectSecond natBitEncoding
      (optionBitEncoding R)).comp named
  let hit : Program _ Bool In boolBitEncoding :=
    (optionIsSome R).comp optionHit
  let row : Program _ (List (Fin d)) In R :=
    (optionGetD R []).comp optionHit
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectSecond (Request P L) C).comp
      ((projectFirst
        (prodBitEncoding (Request P L) C) G).comp source)
  let frameSource : Program _
      (List Unit × List (List (Fin d)))
      In (Frame d) :=
    (projectFirst (Frame d) R).comp
      ((projectSecond (Base_caiChenAdaptivePhysicalNonterminalStep P L)
        (prodBitEncoding (Frame d) R)).comp
        ((projectFirst (Request P L) C).comp
          ((projectFirst
            (prodBitEncoding (Request P L) C) G).comp source)))
  let rest : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (dropFirstFramedList
      (physicalTypeStackFrameEncoding d)).comp stack
  let returnedStack : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (physicalTypeStackReturnProgram d).comp
      (rest.fanout row)
  let returned : Program _
      (AdaptivePhysicalSearchState P) In
      (adaptivePhysicalSearchStateEncoding P) :=
    registry.fanout
      ((returnedStack.fanout cache).fanout row)
  let enteredStack : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (physicalTypeStackEnterFromFrameProgram
      d default operation).comp
        (frameSource.fanout stack)
  let entered : Program _
      (AdaptivePhysicalSearchState P) In
      (adaptivePhysicalSearchStateEncoding P) :=
    registry.fanout
      ((enteredStack.fanout cache).fanout lastRow)
  let supportedChoice : Program _
      (AdaptivePhysicalSearchState P) In
      (adaptivePhysicalSearchStateEncoding P) :=
    (selectByBool
      (adaptivePhysicalSearchStateEncoding P)).comp
        (hit.fanout (returned.fanout entered))
  exact (selectByBool
    (adaptivePhysicalSearchStateEncoding P)).comp
      (support.fanout
        (supportedChoice.fanout returned))

/-- The public source and its guarded query are paired once before
the physical branch resolver runs. -/
noncomputable def publicAdaptivePhysicalNonterminalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalNonterminalStep d)) P.bitEncoding) :
    Program (InputValue P L)
      (AdaptivePhysicalSearchState P)
      (Input_caiChenAdaptivePhysicalNonterminalStep P L)
      (adaptivePhysicalSearchStateEncoding P) := by
  let In := Input_caiChenAdaptivePhysicalNonterminalStep P L
  let S := Source P L
  let TL := StackLast d
  let source : Program _ (SourceValue P L)
      In S := projectFirst S TL
  let packet : Program _
      (InputValue P L × AnswerValue P)
      In (Packet P L) :=
    (Program.identity In).fanout
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).comp source)
  exact (publicAdaptivePhysicalNonterminalResolveProgram
    P L default operation).comp packet

/-- The nonterminal step makes one guarded prefix query. If the query fails, or succeeds with a
    resolved type, the top frame is popped and the type is returned to the stack; otherwise a new
    frame is entered from the current one and the last row is kept. The registry is replaced by the
    one returned by the query. -/
@[simp] theorem publicAdaptivePhysicalNonterminalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalNonterminalStep d)) P.bitEncoding)
    (source : SourceValue P L)
    (stack : List (PhysicalTypeStackFrame d))
    (lastRow : List (Fin d)) :
    let answer :=
      (publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run source
    (publicAdaptivePhysicalNonterminalStepProgram
      P L default operation scalar).run
        (source, (stack, lastRow)) =
      if answer.1.isSome then
        if answer.2.2.2.isSome then
          (answer.2.1,
            (((physicalTypeStackReturnProgram d).run
                (stack.drop 1,
                  answer.2.2.2.getD []),
              source.1.2),
              answer.2.2.2.getD []))
        else
          (answer.2.1,
            (((physicalTypeStackEnterFromFrameProgram
                d default operation).run
                  (source.1.1.2.1, stack),
              source.1.2), lastRow))
      else
        (answer.2.1,
          (((physicalTypeStackReturnProgram d).run
              (stack.drop 1,
                answer.2.2.2.getD []),
            source.1.2),
            answer.2.2.2.getD [])) := by
  simp [publicAdaptivePhysicalNonterminalStepProgram,
    publicAdaptivePhysicalNonterminalResolveProgram]

end SymPlGH.Problem.CaiChen
