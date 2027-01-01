module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeUnenteredStep

/-!
# One source-paid physical type-discovery controller step

The public context and supplied Mal'tsev frame remain fixed. The
mutable stack/cache/last-row state advances through the entered or
unentered costed branch controller according to the encoded top
frame flag. Once the stack is empty, the step is the identity.
This is the transition client for a capped list fold.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeSearchStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeSearchStep (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeSearchStep d)
abbrev Rows_caiChenPhysicalTypeSearchStep (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeSearchStep d)
abbrev CaiChenPhysicalTypeSearchStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeSearchStep d)
open CaiChenPhysicalTypeSearchStep
abbrev Markers_caiChenPhysicalTypeSearchStep := listBitEncoding unitBitEncoding
abbrev CaiChenPhysicalTypeSearchStep.Source (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeSearchStep (Rows_caiChenPhysicalTypeSearchStep d)
abbrev CaiChenPhysicalTypeSearchStep.Stack (d : ℕ) := physicalTypeStackEncoding d
abbrev CaiChenPhysicalTypeSearchStep.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev CaiChenPhysicalTypeSearchStep.StackCache (d : ℕ) :=
  prodBitEncoding (Stack d) (Cache d)
abbrev CaiChenPhysicalTypeSearchStep.ContextSource {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)

/-- Complete physical search state, including the fixed context and
source frame that are carried through every controller transition. -/
abbrev PhysicalTypeSearchFullState
    (Context : Type) (d : ℕ) :=
  (Context ×
    (List Unit × List (List (Fin d)))) ×
      PhysicalTypeSearchState d

/-- Direct encoding of the complete physical search state. -/
abbrev physicalTypeSearchFullStateEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    BitEncoding
      (PhysicalTypeSearchFullState Context d) :=
  prodBitEncoding
    (ContextSource contextEncoding d)
    (physicalTypeSearchStateEncoding d)

/-- Advance one call-stack action. The top flag chooses the already
entered scheduler/finalizer or the unentered query branch. The empty
stack is fixed even though both candidate branches are total. -/
noncomputable def physicalTypeSearchStepProgram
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
      (PhysicalTypeSearchFullState Context d)
      (PhysicalTypeSearchFullState Context d)
      (physicalTypeSearchFullStateEncoding
        contextEncoding d)
      (physicalTypeSearchFullStateEncoding
        contextEncoding d) := by
  let In := physicalTypeSearchFullStateEncoding
    contextEncoding d
  let CS := ContextSource contextEncoding d
  let S := physicalTypeSearchStateEncoding d
  let SC := StackCache d
  let T := Stack d
  let C := Cache d
  let R := Row_caiChenPhysicalTypeSearchStep d
  let Fr := Frame d
  let fieldsEncoding :=
    prodBitEncoding R
      (prodBitEncoding R (Rows_caiChenPhysicalTypeSearchStep d))
  let contextSource : Program _ _ In CS :=
    projectFirst CS S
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
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding Fr) :=
    (selectOptionalFramedList Fr).comp
      (zero.fanout stack)
  let hasTop : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome Fr).comp topOption
  let top : Program _
      (PhysicalTypeStackFrame d)
      In Fr :=
    (optionGetD Fr
      (false, ([], ([], [])))).comp
        topOption
  let entered : Program _ Bool In
      boolBitEncoding :=
    (projectFirst boolBitEncoding
      fieldsEncoding).comp top
  let enteredState : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (physicalTypeEnteredStepProgram
      d default).comp mutable
  let unenteredState : Program _
      (PhysicalTypeSearchState d)
      In S :=
    physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle
  let chosen : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (selectByBool S).comp
      (entered.fanout
        (enteredState.fanout
          unenteredState))
  let next : Program _
      (PhysicalTypeSearchState d)
      In S :=
    (selectByBool S).comp
      (hasTop.fanout
        (chosen.fanout mutable))
  exact contextSource.fanout next

/-- On an empty stack the search step halts. -/
@[simp] theorem physicalTypeSearchStepProgram_run_empty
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
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          (([], cache), lastRow)) =
      ((context, (markers, rows)),
        (([], cache), lastRow)) := by
  simp [physicalTypeSearchStepProgram]

/-- On an entered top frame the search step performs the entered step. -/
@[simp] theorem physicalTypeSearchStepProgram_run_entered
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
    (hentered : frame.1 = true)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: rest, cache),
            lastRow)) =
      ((context, (markers, rows)),
        (physicalTypeEnteredStepProgram
          d default).run
            ((frame :: rest, cache),
              lastRow)) := by
  simp [physicalTypeSearchStepProgram,
    hentered]

/-- On an unentered top frame the search step enters it. -/
@[simp] theorem physicalTypeSearchStepProgram_run_unentered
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
    (hentered : frame.1 = false)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: rest, cache),
            lastRow)) =
      ((context, (markers, rows)),
        (physicalTypeUnenteredStepProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((context, (markers, rows)),
              ((frame :: rest, cache),
                lastRow))) := by
  simp [physicalTypeSearchStepProgram,
    hentered]

end SymPlGH.Problem.CaiChen
