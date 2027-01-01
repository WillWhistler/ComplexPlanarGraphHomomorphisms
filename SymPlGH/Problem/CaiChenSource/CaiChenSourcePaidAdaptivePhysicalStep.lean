module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalStep
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalStep

/-!
# Source-paid adaptive physical stack step

The public source carries the checked CSP, stored packet stack, and
the lower support frame. The mutable state carries discovered ray
rows, the physical type-search stack, the cache, and the last return
row. Only an unentered nonempty stack invokes a guarded successor
row query. Empty and entered stacks use the physical-only
continuation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenSourcePaidAdaptivePhysicalStep.R (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
open CaiChenSourcePaidAdaptivePhysicalStep
abbrev Rows_caiChenSourcePaidAdaptivePhysicalStep (d : ℕ) := listBitEncoding (R d)
abbrev CaiChenSourcePaidAdaptivePhysicalStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenSourcePaidAdaptivePhysicalStep d)
abbrev CaiChenSourcePaidAdaptivePhysicalStep.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenSourcePaidAdaptivePhysicalStep d)
noncomputable abbrev CaiChenSourcePaidAdaptivePhysicalStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev CaiChenSourcePaidAdaptivePhysicalStep.Static {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (Frame d)

/-- Public runtime source and mutable adaptive search state. -/
abbrev SourcePaidAdaptivePhysicalFullState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  (SourcePaidPacketStackSource P L fallback operation ×
      (List Unit × List (List (Fin d)))) ×
    AdaptivePhysicalSearchState P

/-- All fields are encoded as actual runtime words. The source-paid
stack certificate is erased by its restricted encoding. -/
noncomputable abbrev sourcePaidAdaptiveControllerStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    BitEncoding (SourcePaidAdaptivePhysicalFullState P L
      fallback operation) :=
  prodBitEncoding (Static P L fallback operation)
    (adaptivePhysicalSearchStateEncoding P)

/-- An unentered top frame selects its terminal or nonterminal
physical continuation. Both use the same source-paid guarded ray
query; the branch resolver then updates the mutable state. -/
noncomputable def sourcePaidAdaptivePhysicalUnenteredStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program (SourcePaidAdaptivePhysicalFullState P L
      fallback operation)
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation) := by
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Fr := Frame d
  let St := Static P L fallback operation
  let A := adaptivePhysicalSearchStateEncoding P
  let In := sourcePaidAdaptiveControllerStateEncoding P L
    fallback operation
  let G := Registry P
  let PS := physicalTypeSearchStateEncoding d
  let T := physicalTypeStackEncoding d
  let C := Cache d
  let Row := R d
  let SC := prodBitEncoding T C
  let FrPre := prodBitEncoding Fr Row
  let Req := prodBitEncoding Source FrPre
  let Pay := prodBitEncoding Req C
  let Query := sourcePaidAdaptiveQuerySourceEncoding P L
    fallback operation
  let static : Program _ _ In St := projectFirst St A
  let mutable : Program _ _ In A := projectSecond St A
  let source : Program _ (SourcePaidPacketStackSource P L
      fallback operation) In Source :=
    (projectFirst Source Fr).comp static
  let frameSource : Program _
      (List Unit × List (List (Fin d))) In Fr :=
    (projectSecond Source Fr).comp static
  let registry : Program _ (List (List P.K)) In G :=
    (projectFirst G PS).comp mutable
  let physical : Program _ (PhysicalTypeSearchState d)
      In PS :=
    (projectSecond G PS).comp mutable
  let stackCache : Program _
      (List (PhysicalTypeStackFrame d) ×
        List (List (List (Fin d)))) In SC :=
    (projectFirst SC Row).comp physical
  let stack : Program _ (List (PhysicalTypeStackFrame d))
      In T := (projectFirst T C).comp stackCache
  let cache : Program _ (List (List (List (Fin d))))
      In C := (projectSecond T C).comp stackCache
  let lastRow : Program _ (List (Fin d)) In Row :=
    (projectSecond SC Row).comp physical
  let topOption : Program _ (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding (physicalTypeStackFrameEncoding d)) :=
    (selectOptionalFramedList
      (physicalTypeStackFrameEncoding d)).comp
        ((constant In natBitEncoding 0).fanout stack)
  let top : Program _ (PhysicalTypeStackFrame d)
      In (physicalTypeStackFrameEncoding d) :=
    (optionGetD (physicalTypeStackFrameEncoding d)
      (false, ([], ([], [])))).comp topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In (prodBitEncoding Row
        (prodBitEncoding Row (Rows_caiChenSourcePaidAdaptivePhysicalStep d))) :=
    (projectSecond boolBitEncoding
      (prodBitEncoding Row
        (prodBitEncoding Row (Rows_caiChenSourcePaidAdaptivePhysicalStep d)))).comp top
  let pre : Program _ (List (Fin d)) In Row :=
    (projectFirst Row
      (prodBitEncoding Row (Rows_caiChenSourcePaidAdaptivePhysicalStep d))).comp fields
  let request : Program _
      (SourcePaidPacketStackSource P L fallback operation ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) In Req :=
    source.fanout (frameSource.fanout pre)
  let querySource : Program _
      (SourcePaidAdaptiveQuerySource P L fallback operation)
      In Query :=
    (request.fanout cache).fanout registry
  let rest : Program _ (List (PhysicalTypeStackFrame d))
      In T :=
    (dropFirstFramedList
      (physicalTypeStackFrameEncoding d)).comp stack
  let terminal : Program _ (AdaptivePhysicalSearchState P)
      In A :=
    (sourcePaidAdaptiveTerminalStepProgram P L fallback
      operation default capConstant capExponent).comp
        (querySource.fanout rest)
  let nonterminal : Program _ (AdaptivePhysicalSearchState P)
      In A :=
    (sourcePaidAdaptiveNonterminalStepProgram P L fallback
      operation default capConstant capExponent).comp
        (querySource.fanout (stack.fanout lastRow))
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding)
      (Rows_caiChenSourcePaidAdaptivePhysicalStep d)).comp frameSource
  let isTerminal : Program _ Bool In boolBitEncoding :=
    equal.comp
      (((lengthFramedList (finBitEncoding d)).comp pre).fanout
        ((lengthFramedList unitBitEncoding).comp markers))
  let selected : Program _ (AdaptivePhysicalSearchState P)
      In A :=
    (selectByBool A).comp
      (isTerminal.fanout (terminal.fanout nonterminal))
  exact static.fanout selected

/-- The unentered branch uses the actual runtime packet source and
the physical top prefix, with the original registry and cache. -/
@[simp] theorem sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    let querySource : SourcePaidAdaptiveQuerySource P L
        fallback operation :=
      (((source, ((markers, rows), frame.2.1)), cache), registry)
    (sourcePaidAdaptivePhysicalUnenteredStepProgram P L
      fallback operation default capConstant capExponent).run
        ((source, (markers, rows)),
          (registry, ((frame :: rest, cache), lastRow))) =
      ((source, (markers, rows)),
        if decide (frame.2.1.length = markers.length)
        then (sourcePaidAdaptiveTerminalStepProgram P L
          fallback operation default capConstant capExponent).run
            (querySource, rest)
        else (sourcePaidAdaptiveNonterminalStepProgram P L
          fallback operation default capConstant capExponent).run
            (querySource, (frame :: rest, lastRow))) := by
  simp [sourcePaidAdaptivePhysicalUnenteredStepProgram]

/-- The top stack flag routes only an unentered nonempty state to a
numeric query. The other packet carries the physical-only entered
step and unchanged runtime source. -/
noncomputable def sourcePaidAdaptivePhysicalStepPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d) :
    Program (SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
      (SourcePaidAdaptivePhysicalFullState P L fallback
          operation ⊕
        SourcePaidAdaptivePhysicalFullState P L fallback
          operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation)
      (sumBitEncoding
        (sourcePaidAdaptiveControllerStateEncoding P L fallback
          operation)
        (sourcePaidAdaptiveControllerStateEncoding P L fallback
          operation)) := by
  let In := sourcePaidAdaptiveControllerStateEncoding P L
    fallback operation
  let St := Static P L fallback operation
  let A := adaptivePhysicalSearchStateEncoding P
  let G := Registry P
  let PS := physicalTypeSearchStateEncoding d
  let SC := prodBitEncoding (physicalTypeStackEncoding d)
    (Cache d)
  let Row := R d
  let T := physicalTypeStackEncoding d
  let C := Cache d
  let static : Program _ _ In St := projectFirst St A
  let mutable : Program _ _ In A := projectSecond St A
  let physical : Program _ (PhysicalTypeSearchState d)
      In PS :=
    (projectSecond G PS).comp mutable
  let stack : Program _ (List (PhysicalTypeStackFrame d))
      In T :=
    (projectFirst T C).comp
      ((projectFirst SC Row).comp physical)
  let topOption : Program _ (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding (physicalTypeStackFrameEncoding d)) :=
    (selectOptionalFramedList
      (physicalTypeStackFrameEncoding d)).comp
        ((constant In natBitEncoding 0).fanout stack)
  let hasTop : Program _ Bool In boolBitEncoding :=
    (optionIsSome (physicalTypeStackFrameEncoding d)).comp
      topOption
  let top : Program _ (PhysicalTypeStackFrame d)
      In (physicalTypeStackFrameEncoding d) :=
    (optionGetD (physicalTypeStackFrameEncoding d)
      (false, ([], ([], [])))).comp topOption
  let entered : Program _ Bool In boolBitEncoding :=
    (projectFirst boolBitEncoding
      (prodBitEncoding Row
        (prodBitEncoding Row (Rows_caiChenSourcePaidAdaptivePhysicalStep d)))).comp top
  let flag : Program _ Bool In boolBitEncoding :=
    (ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun tags : Bool × Bool => tags.1 && !tags.2)).comp
        (hasTop.fanout entered)
  let left : Program _ _ In (sumBitEncoding In In) :=
    (sumInl In In).comp (Program.identity In)
  let physicalOnly : Program _
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In In :=
    static.fanout
      ((publicAdaptivePhysicalEnteredStepProgram
        P default).comp mutable)
  let right : Program _ _ In (sumBitEncoding In In) :=
    (sumInr In In).comp physicalOnly
  exact (selectByBool (sumBitEncoding In In)).comp
    (flag.fanout (left.fanout right))

/-- The physical step packet program returns the state unchanged on the left when the top frame
    exists and is not entered, and otherwise the state after the entered step on the right. -/
@[simp] theorem sourcePaidAdaptivePhysicalStepPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    let top := state.2.2.1.1.head?
    (sourcePaidAdaptivePhysicalStepPacketProgram P L fallback
      operation default).run state =
      if top.isSome && !(top.getD
          (false, ([], ([], [])))).1
      then Sum.inl state
      else Sum.inr
        (state.1,
          (publicAdaptivePhysicalEnteredStepProgram
            P default).run state.2) := by
  rcases state with
    ⟨static, ⟨registry, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  cases stack with
  | nil => simp [sourcePaidAdaptivePhysicalStepPacketProgram]
  | cons frame rest =>
      simp [sourcePaidAdaptivePhysicalStepPacketProgram]

/-- One source-carrying adaptive stack step with a runtime packet
stack. The tagged false branch does not enter the weighted query
machine for entered or empty stacks. -/
noncomputable def sourcePaidAdaptivePhysicalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program (SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation) :=
  (SymPlGH.Complexity.TM2TaggedSkipFalse.program
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation)
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation)
    (sourcePaidAdaptivePhysicalUnenteredStepProgram P L fallback
      operation default capConstant capExponent)).comp
      (sourcePaidAdaptivePhysicalStepPacketProgram P L fallback
        operation default)

/-- The source-paid physical step runs the unentered step when the top frame exists and is not yet
    entered, and otherwise applies the entered step to the search part of the state. -/
@[simp] theorem sourcePaidAdaptivePhysicalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    let top := state.2.2.1.1.head?
    (sourcePaidAdaptivePhysicalStepProgram P L fallback
      operation default capConstant capExponent).run state =
      if top.isSome && !(top.getD
          (false, ([], ([], [])))).1
      then
        (sourcePaidAdaptivePhysicalUnenteredStepProgram P L
          fallback operation default capConstant capExponent).run
            state
      else
        (state.1,
          (publicAdaptivePhysicalEnteredStepProgram
            P default).run state.2) := by
  change
    (SymPlGH.Complexity.TM2TaggedSkipFalse.program
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation)
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation)
      (sourcePaidAdaptivePhysicalUnenteredStepProgram P L fallback
        operation default capConstant capExponent)).run
      ((sourcePaidAdaptivePhysicalStepPacketProgram P L fallback
        operation default).run state) = _
  rcases state with
    ⟨static, ⟨registry, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  cases stack with
  | nil =>
      simp [sourcePaidAdaptivePhysicalStepPacketProgram_run]
  | cons frame rest =>
      cases h : frame.1 <;>
        simp [sourcePaidAdaptivePhysicalStepPacketProgram_run, h]

end SymPlGH.Problem.CaiChen
