module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchCapProgram

/-!
# Search with source-built iteration and state-size budgets

The public context and supplied frame are embedded in the initial
full state. This wrapper reads those exact physical fields, prints
sufficient unit markers and a unary state cap, and runs the
capped type-search fold. The module does not show that
its actual controller states satisfy the checked invariants or that
the resulting fold empties the stack with the root type row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev CaiChenPhysicalTypeBudgetedSearch.Source (d : ℕ) :=
  physicalTypeSearchSourceEncoding d
open CaiChenPhysicalTypeBudgetedSearch
abbrev CaiChenPhysicalTypeBudgetedSearch.ContextSource {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)
abbrev CaiChenPhysicalTypeBudgetedSearch.Full {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  physicalTypeSearchFullStateEncoding
    contextEncoding d
noncomputable abbrev CaiChenPhysicalTypeBudgetedSearch.CapState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  cappedThreadStateEncoding
    (Full contextEncoding d)

/-- A single costed program that constructs both budgets from the
fixed source fields of its initial state and runs the capped fold. -/
noncomputable def physicalTypeBudgetedSearchProgram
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
    (reset : PhysicalTypeSearchFullState
      Context d) :
    Program
      (PhysicalTypeSearchFullState Context d)
      (ℕ × PhysicalTypeSearchFullState
        Context d)
      (Full contextEncoding d)
      (CapState contextEncoding d) := by
  let F := Full contextEncoding d
  let CS := ContextSource contextEncoding d
  let S := physicalTypeSearchStateEncoding d
  let U := unaryNatBitEncoding
  let M := listBitEncoding unitBitEncoding
  let source : Program _
      (Context ×
        (List Unit × List (List (Fin d))))
      F CS :=
    projectFirst CS S
  let cap : Program _ ℕ F U :=
    (physicalTypeSearchCapProgram
      contextEncoding d).comp source
  let markers : Program _ (List Unit)
      F M :=
    (physicalTypeSearchMarkersProgram
      contextEncoding d).comp source
  let input : Program _ _ F
      (prodBitEncoding
        (CapState contextEncoding d) M) :=
    (cap.fanout (Program.identity F)).fanout
      markers
  exact (physicalTypeCappedSearchProgram
    contextEncoding d default operation
      arity support label oracle reset).comp
        input

/-- The budgeted search program runs the type search within the budget. -/
@[simp] theorem physicalTypeBudgetedSearchProgram_run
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
    (reset initial : PhysicalTypeSearchFullState
      Context d) :
    (physicalTypeBudgetedSearchProgram
      contextEncoding d default operation
      arity support label oracle reset).run
        initial =
      (physicalTypeCappedSearchProgram
        contextEncoding d default operation
        arity support label oracle reset).run
          (((physicalTypeSearchCapProgram
              contextEncoding d).run
                initial.1,
              initial),
            (physicalTypeSearchMarkersProgram
              contextEncoding d).run
                initial.1) := by
  rfl

/-- If all ordinary transition-prefix states obey the source-built
cap, the budgeted search returns their exact fold and cannot take
its overflow-reset branch. -/
theorem physicalTypeBudgetedSearchProgram_exact_of_prefixBound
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
    (reset initial : PhysicalTypeSearchFullState
      Context d)
    (hprefix : ∀ consumed remaining,
      (physicalTypeSearchMarkersProgram
        contextEncoding d).run initial.1 =
          consumed ++ remaining →
      (Full contextEncoding d).size
        (stateAfter
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          initial consumed) ≤
        (physicalTypeSearchCapProgram
          contextEncoding d).run initial.1) :
    (physicalTypeBudgetedSearchProgram
      contextEncoding d default operation
      arity support label oracle reset).run
        initial =
      ((physicalTypeSearchCapProgram
          contextEncoding d).run initial.1,
        foldWords
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          (initial,
            (physicalTypeSearchMarkersProgram
              contextEncoding d).run initial.1)) := by
  rw [physicalTypeBudgetedSearchProgram_run]
  exact physicalTypeCappedSearchProgram_exact_of_prefixBound
    contextEncoding d default operation
      arity support label oracle reset initial
        _ _ hprefix

end SymPlGH.Problem.CaiChen
