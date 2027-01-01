module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalTerminalStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFinalizeExact
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.Finite

/-!
# Source-carrying adaptive physical controller step

The public CSP code, suffix, and Mal'tsev frame are fixed source
fields. The ray registry, physical stack, exact partial cache, and
last returned row are mutable. Empty and entered stacks follow a
physical-only path through the shared tagged router. An unentered
frame selects a guarded terminal or nonterminal query by its prefix
length. Each selected query is nonrecursive; children are pushed on
the physical stack and processed by later controller steps.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptivePhysicalStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptivePhysicalStep (d : ℕ) := listBitEncoding (F_caiChenAdaptivePhysicalStep d)
abbrev Rows_caiChenAdaptivePhysicalStep (d : ℕ) := listBitEncoding (Row_caiChenAdaptivePhysicalStep d)
abbrev CaiChenAdaptivePhysicalStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptivePhysicalStep d)
open CaiChenAdaptivePhysicalStep
abbrev CaiChenAdaptivePhysicalStep.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptivePhysicalStep d)
noncomputable abbrev CaiChenAdaptivePhysicalStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptivePhysicalStep {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptivePhysicalStep.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptivePhysicalStep P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptivePhysicalStep d))
noncomputable abbrev QuerySource {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
abbrev CaiChenAdaptivePhysicalStep.Stack (d : ℕ) :=
  physicalTypeStackEncoding d
abbrev CaiChenAdaptivePhysicalStep.StackCache (d : ℕ) :=
  prodBitEncoding (Stack d) (Cache d)
noncomputable abbrev CaiChenAdaptivePhysicalStep.Static {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptivePhysicalStep P L) (Frame d)

/-- Public source and mutable adaptive search state at one original
language marginal. -/
abbrev PublicAdaptivePhysicalFullState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((CheckedRawCSP L × ℕ) ×
    (List Unit × List (List (Fin d)))) ×
      AdaptivePhysicalSearchState P

/-- Direct encoding of the complete source-carrying state. -/
noncomputable abbrev publicAdaptivePhysicalFullStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (PublicAdaptivePhysicalFullState P L) :=
  prodBitEncoding (Static P L)
    (adaptivePhysicalSearchStateEncoding P)

/-- One unentered physical frame. The terminal and nonterminal
candidate machines are both total polynomial-time programs; their
guarded weighted query skips scalar work on unsupported prefixes. -/
noncomputable def publicAdaptivePhysicalUnenteredStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding) :
    Program (PublicAdaptivePhysicalFullState P L)
      (PublicAdaptivePhysicalFullState P L)
      (publicAdaptivePhysicalFullStateEncoding P L)
      (publicAdaptivePhysicalFullStateEncoding P L) := by
  let In := publicAdaptivePhysicalFullStateEncoding P L
  let S := Static P L
  let A := adaptivePhysicalSearchStateEncoding P
  let B := Base_caiChenAdaptivePhysicalStep P L
  let Fr := Frame d
  let G := Registry P
  let R := Row_caiChenAdaptivePhysicalStep d
  let T := Stack d
  let C := Cache d
  let SC := StackCache d
  let PS := physicalTypeSearchStateEncoding d
  let Q := QuerySource P L
  let static : Program _ _ In S := projectFirst S A
  let mutable : Program _ _ In A := projectSecond S A
  let base : Program _ (CheckedRawCSP L × ℕ)
      In B := (projectFirst B Fr).comp static
  let frameSource : Program _
      (List Unit × List (List (Fin d)))
      In Fr := (projectSecond B Fr).comp static
  let registry : Program _ (List (List P.K))
      In G := (projectFirst G PS).comp mutable
  let physical : Program _ (PhysicalTypeSearchState d)
      In PS := (projectSecond G PS).comp mutable
  let stackCache : Program _
      (List (PhysicalTypeStackFrame d) ×
        List (List (List (Fin d)))) In SC :=
    (projectFirst SC R).comp physical
  let stack : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (projectFirst T C).comp stackCache
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectSecond T C).comp stackCache
  let lastRow : Program _ (List (Fin d))
      In R := (projectSecond SC R).comp physical
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d)) In
      (optionBitEncoding
        (physicalTypeStackFrameEncoding d)) :=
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
      In (prodBitEncoding R
        (prodBitEncoding R (Rows_caiChenAdaptivePhysicalStep d))) :=
    (projectSecond boolBitEncoding
      (prodBitEncoding R
        (prodBitEncoding R (Rows_caiChenAdaptivePhysicalStep d)))).comp top
  let pre : Program _ (List (Fin d)) In R :=
    (projectFirst R
      (prodBitEncoding R (Rows_caiChenAdaptivePhysicalStep d))).comp fields
  let request : Program _
      ((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In (Request P L) :=
    base.fanout (frameSource.fanout pre)
  let querySource : Program _
      ((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
          List (List P.K))
      In Q :=
    (request.fanout cache).fanout registry
  let rest : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (dropFirstFramedList
      (physicalTypeStackFrameEncoding d)).comp stack
  let terminal : Program _
      (AdaptivePhysicalSearchState P) In A :=
    (publicAdaptivePhysicalTerminalStepProgram
      P L default operation scalar).comp
        (querySource.fanout rest)
  let nonterminal : Program _
      (AdaptivePhysicalSearchState P) In A :=
    (publicAdaptivePhysicalNonterminalStepProgram
      P L default operation scalar).comp
        (querySource.fanout
          (stack.fanout lastRow))
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (projectFirst
      (listBitEncoding unitBitEncoding)
      (Rows_caiChenAdaptivePhysicalStep d)).comp frameSource
  let isTerminal : Program _ Bool In boolBitEncoding :=
    equal.comp
      (((lengthFramedList (F_caiChenAdaptivePhysicalStep d)).comp pre).fanout
        ((lengthFramedList unitBitEncoding).comp
          markers))
  let selected : Program _
      (AdaptivePhysicalSearchState P) In A :=
    (selectByBool A).comp
      (isTerminal.fanout
        (terminal.fanout nonterminal))
  exact static.fanout selected

/-- At a concrete unentered top frame, prefix length selects the
terminal or nonterminal nonrecursive stack continuation. -/
@[simp] theorem publicAdaptivePhysicalUnenteredStepProgram_run_top
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    let source :=
      (((base, ((markers, rows), frame.2.1)), cache),
        registry)
    (publicAdaptivePhysicalUnenteredStepProgram
      P L default operation scalar).run
        ((base, (markers, rows)),
          (registry,
            ((frame :: rest, cache), lastRow))) =
      ((base, (markers, rows)),
        if decide (frame.2.1.length = markers.length)
        then
          (publicAdaptivePhysicalTerminalStepProgram
            P L default operation scalar).run
              (source, rest)
        else
          (publicAdaptivePhysicalNonterminalStepProgram
            P L default operation scalar).run
              (source, (frame :: rest, lastRow))) := by
  simp [publicAdaptivePhysicalUnenteredStepProgram]

/-- The outer packet selects the unentered source machine only for
a nonempty stack whose top flag is false. Empty and entered stacks
already have a physical-only result in the right packet. -/
noncomputable def publicAdaptivePhysicalStepPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    Program (PublicAdaptivePhysicalFullState P L)
      (PublicAdaptivePhysicalFullState P L ⊕
        PublicAdaptivePhysicalFullState P L)
      (publicAdaptivePhysicalFullStateEncoding P L)
      (sumBitEncoding
        (publicAdaptivePhysicalFullStateEncoding P L)
        (publicAdaptivePhysicalFullStateEncoding P L)) := by
  let In := publicAdaptivePhysicalFullStateEncoding P L
  let S := Static P L
  let A := adaptivePhysicalSearchStateEncoding P
  let G := Registry P
  let PS := physicalTypeSearchStateEncoding d
  let SC := StackCache d
  let R := Row_caiChenAdaptivePhysicalStep d
  let T := Stack d
  let C := Cache d
  let static : Program _ _ In S := projectFirst S A
  let mutable : Program _ _ In A := projectSecond S A
  let physical : Program _ (PhysicalTypeSearchState d)
      In PS :=
    (projectSecond G PS).comp mutable
  let stack : Program _
      (List (PhysicalTypeStackFrame d)) In T :=
    (projectFirst T C).comp
      ((projectFirst SC R).comp physical)
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d)) In
      (optionBitEncoding
        (physicalTypeStackFrameEncoding d)) :=
    (selectOptionalFramedList
      (physicalTypeStackFrameEncoding d)).comp
        ((constant In natBitEncoding 0).fanout stack)
  let hasTop : Program _ Bool In boolBitEncoding :=
    (optionIsSome
      (physicalTypeStackFrameEncoding d)).comp topOption
  let top : Program _ (PhysicalTypeStackFrame d)
      In (physicalTypeStackFrameEncoding d) :=
    (optionGetD (physicalTypeStackFrameEncoding d)
      (false, ([], ([], [])))).comp topOption
  let entered : Program _ Bool In boolBitEncoding :=
    (projectFirst boolBitEncoding
      (prodBitEncoding R
        (prodBitEncoding R (Rows_caiChenAdaptivePhysicalStep d)))).comp top
  let flag : Program _ Bool In boolBitEncoding :=
    (ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun tags : Bool × Bool => tags.1 && !tags.2)).comp
        (hasTop.fanout entered)
  let left : Program _ _ In
      (sumBitEncoding In In) :=
    (sumInl In In).comp (Program.identity In)
  let physicalOnly : Program _
      (PublicAdaptivePhysicalFullState P L) In In :=
    static.fanout
      ((publicAdaptivePhysicalEnteredStepProgram
        P default).comp mutable)
  let right : Program _ _ In
      (sumBitEncoding In In) :=
    (sumInr In In).comp physicalOnly
  exact (selectByBool
    (sumBitEncoding In In)).comp
      (flag.fanout (left.fanout right))

/-- The packet guard reads only the physical stack constructor and
top entered bit. The right packet contains the physical-only step. -/
@[simp] theorem publicAdaptivePhysicalStepPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (state : PublicAdaptivePhysicalFullState P L) :
    let top := state.2.2.1.1.head?
    (publicAdaptivePhysicalStepPacketProgram
      P L default).run state =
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
  | nil => simp [publicAdaptivePhysicalStepPacketProgram]
  | cons frame rest =>
      simp [publicAdaptivePhysicalStepPacketProgram]

/-- One concrete source-carrying adaptive stack controller step.
The tagged router does not enter either numeric query machine on an
empty or entered stack. -/
noncomputable def publicAdaptivePhysicalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding) :
    Program (PublicAdaptivePhysicalFullState P L)
      (PublicAdaptivePhysicalFullState P L)
      (publicAdaptivePhysicalFullStateEncoding P L)
      (publicAdaptivePhysicalFullStateEncoding P L) :=
  (SymPlGH.Complexity.TM2TaggedSkipFalse.program
    (publicAdaptivePhysicalFullStateEncoding P L)
    (publicAdaptivePhysicalFullStateEncoding P L)
    (publicAdaptivePhysicalUnenteredStepProgram
      P L default operation scalar)).comp
        (publicAdaptivePhysicalStepPacketProgram
          P L default)

/-- The concrete tagged machine routes by the top physical frame.
The right branch carries only the entered-frame machine and the
unchanged public source. -/
@[simp] theorem publicAdaptivePhysicalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (state : PublicAdaptivePhysicalFullState P L) :
    let top := state.2.2.1.1.head?
    (publicAdaptivePhysicalStepProgram
      P L default operation scalar).run state =
      if top.isSome && !(top.getD
          (false, ([], ([], [])))).1
      then
        (publicAdaptivePhysicalUnenteredStepProgram
          P L default operation scalar).run state
      else
        (state.1,
          (publicAdaptivePhysicalEnteredStepProgram
            P default).run state.2) := by
  change
    (SymPlGH.Complexity.TM2TaggedSkipFalse.program
      (publicAdaptivePhysicalFullStateEncoding P L)
      (publicAdaptivePhysicalFullStateEncoding P L)
      (publicAdaptivePhysicalUnenteredStepProgram
        P L default operation scalar)).run
      ((publicAdaptivePhysicalStepPacketProgram
        P L default).run state) = _
  rcases state with
    ⟨static, ⟨registry, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  cases stack with
  | nil =>
      simp [publicAdaptivePhysicalStepPacketProgram_run]
  | cons frame rest =>
      cases h : frame.1 <;>
        simp [publicAdaptivePhysicalStepPacketProgram_run, h]

/-- With an empty physical stack the complete controller is the
identity, and the tagged router never enters a numeric query. -/
@[simp] theorem publicAdaptivePhysicalStepProgram_run_empty
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))))
    (registry : List (List P.K))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (publicAdaptivePhysicalStepProgram
      P L default operation scalar).run
        (source, (registry, (([], cache), lastRow))) =
      (source, (registry, (([], cache), lastRow))) := by
  rw [publicAdaptivePhysicalStepProgram_run]
  simp

/-- An entered top frame takes the physical-only schedule or
finalize path, carrying the public source unchanged. -/
theorem publicAdaptivePhysicalStepProgram_run_entered
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))))
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hentered : frame.1 = true) :
    (publicAdaptivePhysicalStepProgram
      P L default operation scalar).run
        (source,
          (registry,
            ((frame :: rest, cache), lastRow))) =
      (source,
        (publicAdaptivePhysicalEnteredStepProgram
          P default).run
            (registry,
              ((frame :: rest, cache), lastRow))) := by
  rw [publicAdaptivePhysicalStepProgram_run]
  simp [hentered]

/-- An unentered top frame enters the guarded query branch. -/
theorem publicAdaptivePhysicalStepProgram_run_unentered
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))))
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hentered : frame.1 = false) :
    (publicAdaptivePhysicalStepProgram
      P L default operation scalar).run
        (source,
          (registry,
            ((frame :: rest, cache), lastRow))) =
      (publicAdaptivePhysicalUnenteredStepProgram
        P L default operation scalar).run
          (source,
            (registry,
              ((frame :: rest, cache), lastRow))) := by
  rw [publicAdaptivePhysicalStepProgram_run]
  simp [hentered]

/-- Once the physical stack is empty, later controller actions
preserve the entire public and mutable state. -/
theorem publicAdaptivePhysicalStepProgram_run_of_empty
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalStep d)) P.bitEncoding)
    (state : PublicAdaptivePhysicalFullState P L)
    (hstack : state.2.2.1.1 = []) :
    (publicAdaptivePhysicalStepProgram
      P L default operation scalar).run state =
        state := by
  rcases state with
    ⟨source, ⟨registry, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  change stack = [] at hstack
  subst stack
  exact publicAdaptivePhysicalStepProgram_run_empty
    P L default operation scalar
      source registry cache lastRow

end SymPlGH.Problem.CaiChen
