module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeQueryBranch
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackSupported

/-!
# Source-paid branch query on the physical top stack prefix

The recursive controller stores each current prefix in its top
physical stack frame. This adapter reads that prefix, runs the
source-paid completed-cache query, and emits the cache-hit and
terminal-prefix tags. It removes the duplicated prefix input from
the branch decision interface.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackTopQuery (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackTopQuery (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackTopQuery d)
abbrev Rows_caiChenPhysicalTypeStackTopQuery (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
abbrev CaiChenPhysicalTypeStackTopQuery.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeStackTopQuery d)
open CaiChenPhysicalTypeStackTopQuery
abbrev Markers_caiChenPhysicalTypeStackTopQuery := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTypeStackTopQuery (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeStackTopQuery (Rows_caiChenPhysicalTypeStackTopQuery d)
abbrev CaiChenPhysicalTypeStackTopQuery.Stack (d : ℕ) := physicalTypeStackEncoding d
abbrev CaiChenPhysicalTypeStackTopQuery.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackTopQuery {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (State_caiChenPhysicalTypeStackTopQuery d) (Stack d)))
    (Cache d)
abbrev Query_caiChenPhysicalTypeStackTopQuery (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d))
    (optionBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d))
abbrev CaiChenPhysicalTypeStackTopQuery.Tags :=
  prodBitEncoding boolBitEncoding boolBitEncoding
abbrev Output_caiChenPhysicalTypeStackTopQuery (d : ℕ) :=
  prodBitEncoding (Query_caiChenPhysicalTypeStackTopQuery d) Tags

/-- Query the top physical stack prefix and print its hit/terminal
branch tags. The empty stack is queried at the empty prefix; later
controller logic treats it as a finished state. -/
noncomputable def physicalTypeStackTopQueryProgram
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
          ((List Unit × List (List (Fin d))) ×
            List (PhysicalTypeStackFrame d))) ×
        List (List (List (Fin d))))
      ((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (Bool × Bool))
      (Input_caiChenPhysicalTypeStackTopQuery contextEncoding d) (Output_caiChenPhysicalTypeStackTopQuery d) := by
  let In := Input_caiChenPhysicalTypeStackTopQuery contextEncoding d
  let CS := prodBitEncoding contextEncoding
    (prodBitEncoding (State_caiChenPhysicalTypeStackTopQuery d) (Stack d))
  let SS := prodBitEncoding (State_caiChenPhysicalTypeStackTopQuery d) (Stack d)
  let queryState : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (PhysicalTypeStackFrame d)))
      In CS :=
    projectFirst CS (Cache d)
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding SS).comp
      queryState
  let sourceStack : Program _
      ((List Unit × List (List (Fin d))) ×
        List (PhysicalTypeStackFrame d))
      In SS :=
    (projectSecond contextEncoding SS).comp
      queryState
  let source : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPhysicalTypeStackTopQuery d) :=
    (projectFirst (State_caiChenPhysicalTypeStackTopQuery d) (Stack d)).comp
      sourceStack
  let stack : Program _
      (List (PhysicalTypeStackFrame d))
      In (Stack d) :=
    (projectSecond (State_caiChenPhysicalTypeStackTopQuery d) (Stack d)).comp
      sourceStack
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    projectSecond CS (Cache d)
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding (Frame d)) :=
    (selectOptionalFramedList (Frame d)).comp
      (zero.fanout stack)
  let top : Program _
      (PhysicalTypeStackFrame d) In (Frame d) :=
    (optionGetD (Frame d)
      (false, ([], ([], [])))).comp
        topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In (prodBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
        (prodBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
          (Rows_caiChenPhysicalTypeStackTopQuery d))) :=
    (projectSecond boolBitEncoding
      (prodBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
        (prodBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
          (Rows_caiChenPhysicalTypeStackTopQuery d)))).comp top
  let pre : Program _ (List (Fin d))
      In (Row_caiChenPhysicalTypeStackTopQuery d) :=
    (projectFirst (Row_caiChenPhysicalTypeStackTopQuery d)
      (prodBitEncoding (Row_caiChenPhysicalTypeStackTopQuery d)
        (Rows_caiChenPhysicalTypeStackTopQuery d))).comp fields
  let request : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In (prodBitEncoding contextEncoding
        (prodBitEncoding (State_caiChenPhysicalTypeStackTopQuery d)
          (Row_caiChenPhysicalTypeStackTopQuery d))) :=
    context.fanout (source.fanout pre)
  exact (physicalTypeQueryBranchProgram
    contextEncoding d default operation
      arity support label oracle).comp
        (request.fanout cache)

/-- The top query program runs the type query branch on the prefix of the top stack frame, or on
    the empty prefix when the stack is empty. -/
@[simp] theorem physicalTypeStackTopQueryProgram_run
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
    (stack : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d)))) :
    (physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), stack)),
          cache) =
      (physicalTypeQueryBranchProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows),
              stack.head?.map
                (fun frame => frame.2.1) |>.getD [])),
            cache) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackTopQueryProgram]
  | cons frame rest =>
      simp [physicalTypeStackTopQueryProgram]

/-- On a nonempty stack, the source-paid hit tag reads the cached
row option for precisely the top frame's prefix. -/
theorem physicalTypeStackTopQueryProgram_hit_iff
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
    (cache : List (List (List (Fin d)))) :
    ((physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context,
            ((markers, rows),
              frame :: rest)), cache)).2.1 =
                true ↔
    ∃ typeRow : List (Fin d),
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame.2.1)), cache)).2 =
                  some typeRow := by
  rw [physicalTypeStackTopQueryProgram_run]
  simpa only [List.head?_cons,
    Option.map_some, Option.getD_some] using
      physicalTypeQueryBranchProgram_hit_iff
        contextEncoding d default operation
        arity support label oracle
        ((context,
            ((markers, rows), frame.2.1)),
          cache)

/-- The terminal tag is an exact test of whether the top physical
prefix has the source frame's declared arity. -/
theorem physicalTypeStackTopQueryProgram_terminal_iff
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
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d)))) :
    ((physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context,
            ((markers, rows),
              frame :: rest)), cache)).2.2 =
                true ↔
      frame.2.1.length = arity context := by
  rw [physicalTypeStackTopQueryProgram_run]
  simpa only [List.head?_cons,
    Option.map_some, Option.getD_some] using
      physicalTypeQueryBranchProgram_terminal_iff
        contextEncoding d default operation
        arity support label oracle context
        markers hlen rows frame.2.1 cache

end SymPlGH.Problem.CaiChen
