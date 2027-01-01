module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeEnteredStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackTopQuery
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackHitExact
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackTerminalExact
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackEnterFromFrame
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed branch step for an unentered type-search frame

The source-paid top-prefix query prints a hit tag and a terminal
tag. A hit returns its cached row, a terminal miss inserts its
singleton row and returns it, and a nonterminal miss enters the
current frame using the source-paid pinned scanner. The program
retains the public context and supplied Mal'tsev source frame as
inputs; its mutable output is the physical stack, cache, and last
returned row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeUnenteredStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeUnenteredStep (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeUnenteredStep d)
abbrev Rows_caiChenPhysicalTypeUnenteredStep (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeUnenteredStep d)
abbrev CaiChenPhysicalTypeUnenteredStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeUnenteredStep d)
open CaiChenPhysicalTypeUnenteredStep
abbrev Markers_caiChenPhysicalTypeUnenteredStep := listBitEncoding unitBitEncoding
abbrev CaiChenPhysicalTypeUnenteredStep.Source (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeUnenteredStep (Rows_caiChenPhysicalTypeUnenteredStep d)
abbrev CaiChenPhysicalTypeUnenteredStep.Stack (d : ℕ) := physicalTypeStackEncoding d
abbrev CaiChenPhysicalTypeUnenteredStep.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev CaiChenPhysicalTypeUnenteredStep.StackCache (d : ℕ) :=
  prodBitEncoding (Stack d) (Cache d)
abbrev CaiChenPhysicalTypeUnenteredStep.Request (d : ℕ) :=
  prodBitEncoding (Source d) (Row_caiChenPhysicalTypeUnenteredStep d)
abbrev CaiChenPhysicalTypeUnenteredStep.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (Request d)) (Cache d)
abbrev CaiChenPhysicalTypeUnenteredStep.BranchInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (Source d) (Stack d)))
    (Cache d)
abbrev ReturnInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (QueryInput contextEncoding d)
    (Stack d)
abbrev ReturnOutput (d : ℕ) :=
  prodBitEncoding (Row_caiChenPhysicalTypeUnenteredStep d) (StackCache d)
abbrev CaiChenPhysicalTypeUnenteredStep.Tags :=
  prodBitEncoding boolBitEncoding boolBitEncoding
abbrev Query_caiChenPhysicalTypeUnenteredStep (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalTypeUnenteredStep d))
    (optionBitEncoding (Row_caiChenPhysicalTypeUnenteredStep d))
abbrev BranchOutput (d : ℕ) :=
  prodBitEncoding (Query_caiChenPhysicalTypeUnenteredStep d) Tags
abbrev Input_caiChenPhysicalTypeUnenteredStep {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (Source d))
    (physicalTypeSearchStateEncoding d)

/-- Read the current physical top prefix and choose one of the hit,
terminal-miss, or nonterminal-entry actions. This program is total
on arbitrary encoded inputs; the recursive driver invokes it only
when the top frame is unentered. -/
noncomputable def physicalTypeUnenteredStepProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((Context ×
          (List Unit × List (List (Fin d)))) ×
        PhysicalTypeSearchState d)
      (PhysicalTypeSearchState d)
      (Input_caiChenPhysicalTypeUnenteredStep contextEncoding d)
      (physicalTypeSearchStateEncoding d) := by
  let In := Input_caiChenPhysicalTypeUnenteredStep contextEncoding d
  let S := physicalTypeSearchStateEncoding d
  let CS := prodBitEncoding contextEncoding
    (Source d)
  let SC := StackCache d
  let T := Stack d
  let C := Cache d
  let R := Row_caiChenPhysicalTypeUnenteredStep d
  let Fr := Frame d
  let fieldsEncoding :=
    prodBitEncoding R
      (prodBitEncoding R (Rows_caiChenPhysicalTypeUnenteredStep d))
  let contextSource : Program _
      (Context ×
        (List Unit × List (List (Fin d))))
      In CS :=
    projectFirst CS S
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding
      (Source d)).comp contextSource
  let source : Program _
      (List Unit × List (List (Fin d)))
      In (Source d) :=
    (projectSecond contextEncoding
      (Source d)).comp contextSource
  let mutable : Program _
      (PhysicalTypeSearchState d)
      In S :=
    projectSecond CS S
  let stackCache : Program _
      (List (PhysicalTypeStackFrame d) ×
        List (List (List (Fin d))))
      In SC :=
    (projectFirst SC R).comp mutable
  let stack : Program _
      (List (PhysicalTypeStackFrame d))
      In T :=
    (projectFirst T C).comp stackCache
  let cache : Program _
      (List (List (List (Fin d))))
      In C :=
    (projectSecond T C).comp stackCache
  let last : Program _
      (List (Fin d)) In R :=
    (projectSecond SC R).comp mutable
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding Fr) :=
    (selectOptionalFramedList Fr).comp
      (zero.fanout stack)
  let top : Program _
      (PhysicalTypeStackFrame d)
      In Fr :=
    (optionGetD Fr
      (false, ([], ([], [])))).comp
        topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In fieldsEncoding :=
    (projectSecond boolBitEncoding
      fieldsEncoding).comp top
  let pre : Program _
      (List (Fin d)) In R :=
    (projectFirst R
      (prodBitEncoding R (Rows_caiChenPhysicalTypeUnenteredStep d))).comp
        fields
  let request : Program _
      (Context ×
        ((List Unit × List (List (Fin d)))) ×
          List (Fin d))
      In (prodBitEncoding contextEncoding
        (Request d)) :=
    context.fanout
      (source.fanout pre)
  let queryInput : Program _ _ In
      (QueryInput contextEncoding d) :=
    request.fanout cache
  let returnInput : Program _ _ In
      (ReturnInput contextEncoding d) :=
    queryInput.fanout stack
  let branchInput : Program _ _ In
      (BranchInput contextEncoding d) :=
    (context.fanout
      (source.fanout stack)).fanout
        cache
  let branch : Program _
      ((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (Bool × Bool))
      In (BranchOutput d) :=
    (physicalTypeStackTopQueryProgram
      contextEncoding d default operation
        arity support label oracle).comp
          branchInput
  let tags : Program _ (Bool × Bool)
      In Tags :=
    (projectSecond (Query_caiChenPhysicalTypeUnenteredStep d) Tags).comp
      branch
  let hit : Program _ Bool In
      boolBitEncoding :=
    (projectFirst boolBitEncoding
      boolBitEncoding).comp tags
  let terminal : Program _ Bool In
      boolBitEncoding :=
    (projectSecond boolBitEncoding
      boolBitEncoding).comp tags
  let hitReturn : Program _
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      In (ReturnOutput d) :=
    (physicalTypeStackHitReturnProgram
      contextEncoding d default operation
        arity support label oracle).comp
          returnInput
  let hitState : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (swapProduct R SC).comp hitReturn
  let terminalReturn : Program _
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      In (ReturnOutput d) :=
    (physicalTypeStackTerminalReturnProgram
      contextEncoding d default operation
        arity support label oracle).comp
          returnInput
  let terminalState : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (swapProduct R SC).comp
      terminalReturn
  let entered : Program _
      (List (PhysicalTypeStackFrame d))
      In T :=
    (physicalTypeStackEnterFromFrameProgram
      d default operation).comp
        (source.fanout stack)
  let enteredState : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (entered.fanout cache).fanout last
  let missed : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (selectByBool S).comp
      (terminal.fanout
        (terminalState.fanout
          enteredState))
  exact (selectByBool S).comp
    (hit.fanout
      (hitState.fanout missed))

/-- The costed unentered controller reads the top prefix and selects
the hit, terminal-miss, or nonterminal-entry program using the
physical branch tags. -/
theorem physicalTypeUnenteredStepProgram_run_top
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    let stack := frame :: rest
    let branch :=
      (physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), stack)),
            cache)
    let request :=
      (((context,
          ((markers, rows), frame.2.1)),
          cache), stack)
    (physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((stack, cache), lastRow)) =
      if branch.2.1 then
        let result :=
          (physicalTypeStackHitReturnProgram
            contextEncoding d default operation
            arity support label oracle).run
              request
        (result.2, result.1)
      else if branch.2.2 then
        let result :=
          (physicalTypeStackTerminalReturnProgram
            contextEncoding d default operation
            arity support label oracle).run
              request
        (result.2, result.1)
      else
        (((physicalTypeStackEnterFromFrameProgram
          d default operation).run
            ((markers, rows), stack), cache),
          lastRow) := by
  simp [physicalTypeUnenteredStepProgram,
    physicalTypeStackTopQueryProgram_run,
    swapProduct_run]

/-- The top-query hit tag selects the physical hit-return branch. -/
theorem physicalTypeUnenteredStepProgram_run_hit
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hhit :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.1 =
          true) :
    (physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: rest, cache),
            lastRow)) =
      let result :=
        (physicalTypeStackHitReturnProgram
          contextEncoding d default operation
          arity support label oracle).run
            (((context,
                ((markers, rows),
                  frame.2.1)), cache),
              frame :: rest)
      (result.2, result.1) := by
  rw [physicalTypeUnenteredStepProgram_run_top]
  simp only [hhit, ite_true]

/-- On a cache miss at a full prefix, the terminal branch runs. -/
theorem physicalTypeUnenteredStepProgram_run_terminal
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hmiss :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.1 =
          false)
    (hterminal :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.2 =
          true) :
    (physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: rest, cache),
            lastRow)) =
      let result :=
        (physicalTypeStackTerminalReturnProgram
          contextEncoding d default operation
          arity support label oracle).run
            (((context,
                ((markers, rows),
                  frame.2.1)), cache),
              frame :: rest)
      (result.2, result.1) := by
  rw [physicalTypeUnenteredStepProgram_run_top]
  simp only [hmiss, hterminal,
    Bool.false_eq_true,
    ite_false, ite_true]

/-- On a nonterminal cache miss, the source-paid scanner enters
the top stack frame. -/
theorem physicalTypeUnenteredStepProgram_run_enter
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hmiss :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.1 =
          false)
    (hnonterminal :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.2 =
          false) :
    (physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: rest, cache),
            lastRow)) =
      (((physicalTypeStackEnterFromFrameProgram
        d default operation).run
          ((markers, rows),
            frame :: rest), cache),
        lastRow) := by
  rw [physicalTypeUnenteredStepProgram_run_top]
  simp only [hmiss, hnonterminal,
    Bool.false_eq_true, ite_false]

end SymPlGH.Problem.CaiChen
