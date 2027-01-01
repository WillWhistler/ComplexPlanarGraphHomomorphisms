module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackHitReturn
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTerminalUpdateProgram

/-!
# Source-paid terminal miss return from the type-search stack

At a supported full prefix, the costed terminal client prints one
class-label row and inserts it in the physical cache. The stack
action returns exactly that row to the parent. Cache growth and
returned-row membership are proved from the physical insertion;
semantic exactness is retained as an explicit terminal-client
contract at the invariant interface.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackTerminalReturn (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackTerminalReturn (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackTerminalReturn d)
abbrev Rows_caiChenPhysicalTypeStackTerminalReturn (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d)
abbrev CaiChenPhysicalTypeStackTerminalReturn.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeStackTerminalReturn d)
open CaiChenPhysicalTypeStackTerminalReturn
abbrev Markers_caiChenPhysicalTypeStackTerminalReturn := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTypeStackTerminalReturn (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeStackTerminalReturn (Rows_caiChenPhysicalTypeStackTerminalReturn d)
abbrev CaiChenPhysicalTypeStackTerminalReturn.Request (d : ℕ) := prodBitEncoding (State_caiChenPhysicalTypeStackTerminalReturn d) (Row_caiChenPhysicalTypeStackTerminalReturn d)
abbrev CaiChenPhysicalTypeStackTerminalReturn.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev Input_caiChenPhysicalTypeStackTerminalReturn {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (QueryInput contextEncoding d)
    (physicalTypeStackEncoding d)
abbrev CaiChenPhysicalTypeStackTerminalReturn.Terminal (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding
      (optionBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d)) (Row_caiChenPhysicalTypeStackTerminalReturn d))
    (Cache d)
abbrev Output_caiChenPhysicalTypeStackTerminalReturn (d : ℕ) :=
  prodBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d)
    (prodBitEncoding
      (physicalTypeStackEncoding d) (Cache d))

/-- Run the source-paid terminal miss client and return its newly
inserted type row to the stack parent. The program remains total on
arbitrary encoded inputs. -/
noncomputable def physicalTypeStackTerminalReturnProgram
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
      (((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
          List (List (List (Fin d)))) ×
        List (PhysicalTypeStackFrame d))
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      (Input_caiChenPhysicalTypeStackTerminalReturn contextEncoding d) (Output_caiChenPhysicalTypeStackTerminalReturn d) := by
  let In := Input_caiChenPhysicalTypeStackTerminalReturn contextEncoding d
  let QIn := QueryInput contextEncoding d
  let S := physicalTypeStackEncoding d
  let request : Program _ _ In QIn :=
    projectFirst QIn S
  let stack : Program _ _ In S :=
    projectSecond QIn S
  let terminal : Program _
      ((Option (List (Fin d)) ×
          List (Fin d)) ×
        List (List (List (Fin d))))
      In (Terminal d) :=
    (physicalTerminalUpdateProgram
      contextEncoding d default operation
      arity support label oracle).comp
        request
  let pair : Program _
      (Option (List (Fin d)) ×
        List (Fin d)) In
      (prodBitEncoding
        (optionBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d))
        (Row_caiChenPhysicalTypeStackTerminalReturn d)) :=
    (projectFirst
      (prodBitEncoding
        (optionBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d))
        (Row_caiChenPhysicalTypeStackTerminalReturn d)) (Cache d)).comp
          terminal
  let typeRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalTypeStackTerminalReturn d) :=
    (projectSecond
      (optionBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d))
      (Row_caiChenPhysicalTypeStackTerminalReturn d)).comp pair
  let updated : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond
      (prodBitEncoding
        (optionBitEncoding (Row_caiChenPhysicalTypeStackTerminalReturn d))
        (Row_caiChenPhysicalTypeStackTerminalReturn d)) (Cache d)).comp
          terminal
  let returned : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (physicalTypeStackPopReturnProgram
      d).comp
        (stack.fanout typeRow)
  exact typeRow.fanout
    (returned.fanout updated)

/-- On a terminal cache miss the program computes the terminal type, inserts it and returns it. -/
@[simp] theorem physicalTypeStackTerminalReturnProgram_run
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
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d)) :
    (physicalTypeStackTerminalReturnProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), pre)),
          cache), stack) =
      let terminal :=
        (physicalTerminalUpdateProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((context, ((markers, rows), pre)),
              cache)
      let typeRow := terminal.1.2
      (typeRow,
        ((physicalTypeStackPopReturnProgram
          d).run (stack, typeRow),
          terminal.2)) := by
  simp [physicalTypeStackTerminalReturnProgram]

/-- Physical terminal insertion extends the cache and places its
returned row at the requested prefix level. -/
theorem physicalTypeStackTerminalReturnProgram_cache_growth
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
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d))
    (hindex : pre.length < cache.length) :
    let result :=
      (physicalTypeStackTerminalReturnProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((context, ((markers, rows), pre)),
            cache), stack)
    ExtendsPhysicalTypeCache cache result.2.2 ∧
      result.1.toFinset ∈
        physicalKnownTypesAt result.2.2
          pre.length := by
  let terminal :=
    (physicalTerminalUpdateProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)),
          cache)
  have hterminalCache : terminal.2 =
      (insertPhysicalTypeProgram d).run
        ((pre.length, terminal.1.2),
          cache) := by
    simp [terminal,
      physicalTerminalUpdateProgram_run]
  have hextend : ExtendsPhysicalTypeCache
      cache terminal.2 := by
    rw [hterminalCache]
    exact insertPhysicalTypeProgram_extends
      d cache pre.length hindex terminal.1.2
  have hmember : terminal.1.2.toFinset ∈
      physicalKnownTypesAt terminal.2
        pre.length := by
    rw [hterminalCache]
    exact insertPhysicalTypeProgram_new_row_mem
      d cache pre.length hindex terminal.1.2
  simpa only
    [physicalTypeStackTerminalReturnProgram_run]
    using And.intro hextend hmember

/-- An exact terminal miss returns its newly cached type row to an
entered parent while preserving global alignment and cached rows. -/
theorem physicalTypeStackTerminalReturnProgram_preserves_invariants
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
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hpre : pre = child.2.1)
    (nextValues : List (Fin d) → List (Fin d))
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues (child :: parent :: rest))
    (hcached : ArePhysicalReturnedRowsCached
      (n := arity context) cache
        (child :: parent :: rest))
    (hindex : pre.length < cache.length)
    (hrowExact :
      (((physicalTerminalUpdateProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).1.2).toFinset =
        prefixType (support context)
          (label context) child.2.1) :
    let result :=
      (physicalTypeStackTerminalReturnProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((context,
              ((markers, rows), pre)),
              cache),
            child :: parent :: rest)
    IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues result.2.1 ∧
    ArePhysicalReturnedRowsCached
      (n := arity context)
        result.2.2 result.2.1 := by
  let terminal :=
    (physicalTerminalUpdateProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)),
          cache)
  have hcacheGrowth :=
    physicalTypeStackTerminalReturnProgram_cache_growth
      contextEncoding d default operation
      arity support label oracle context
      markers rows pre cache
      (child :: parent :: rest) hindex
  have hextend : ExtendsPhysicalTypeCache
      cache terminal.2 := by
    simpa only
      [physicalTypeStackTerminalReturnProgram_run]
      using hcacheGrowth.1
  have hrowCached : terminal.1.2.toFinset ∈
      physicalKnownTypesAt terminal.2
        child.2.1.length := by
    rw [← hpre]
    simpa only
      [physicalTypeStackTerminalReturnProgram_run]
      using hcacheGrowth.2
  obtain ⟨hparentEntered, _, _⟩ :=
    alignedPhysicalTypeStack_adjacent_prefix
      (support context) (label context)
      nextValues child parent rest haligned
  have hlength :=
    alignedPhysicalTypeStack_adjacent_length
      (support context) (label context)
      nextValues child parent rest haligned
  have hrowCachedParent :
      terminal.1.2.toFinset ∈
        physicalKnownTypesAt terminal.2
          (parent.2.1.length + 1) := by
    rw [← hlength]
    exact hrowCached
  have haligned' :=
    physicalTypeStackPopReturnProgram_preserves_alignment
      (support context) (label context)
      nextValues child parent rest haligned
      terminal.1.2 hrowExact
  have hcached' :=
    physicalTypeStackPopReturnProgram_preserves_cachedRows
      cache terminal.2 hextend
      child parent rest hcached
      hparentEntered terminal.1.2
        hrowCachedParent
  simpa only
    [physicalTypeStackTerminalReturnProgram_run]
    using And.intro haligned' hcached'

end SymPlGH.Problem.CaiChen
