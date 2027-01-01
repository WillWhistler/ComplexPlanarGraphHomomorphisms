module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheHitMembership
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAdjacent

/-!
# Source-paid cache-hit return from the type-search stack

The hit branch runs the costed completed-prefix query, extracts its
physical cached row, and returns that row to the parent stack frame.
The exactness of a successful query is a separate semantic premise;
literal cache membership is proved from the query implementation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackHitReturn (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackHitReturn (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackHitReturn d)
abbrev Rows_caiChenPhysicalTypeStackHitReturn (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d)
abbrev CaiChenPhysicalTypeStackHitReturn.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeStackHitReturn d)
open CaiChenPhysicalTypeStackHitReturn
abbrev Markers_caiChenPhysicalTypeStackHitReturn := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTypeStackHitReturn (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeStackHitReturn (Rows_caiChenPhysicalTypeStackHitReturn d)
abbrev CaiChenPhysicalTypeStackHitReturn.Request (d : ℕ) := prodBitEncoding (State_caiChenPhysicalTypeStackHitReturn d) (Row_caiChenPhysicalTypeStackHitReturn d)
abbrev CaiChenPhysicalTypeStackHitReturn.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev Input_caiChenPhysicalTypeStackHitReturn {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (QueryInput contextEncoding d)
    (physicalTypeStackEncoding d)
abbrev Query_caiChenPhysicalTypeStackHitReturn (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d))
    (optionBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d))
abbrev Output_caiChenPhysicalTypeStackHitReturn (d : ℕ) :=
  prodBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d)
    (prodBitEncoding
      (physicalTypeStackEncoding d) (Cache d))

/-- Run the physical completed-prefix query and pop its cached type
row into the parent frame. The entire query input and stack are
physical; the program is total even when the query misses. -/
noncomputable def physicalTypeStackHitReturnProgram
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
      (Input_caiChenPhysicalTypeStackHitReturn contextEncoding d) (Output_caiChenPhysicalTypeStackHitReturn d) := by
  let In := Input_caiChenPhysicalTypeStackHitReturn contextEncoding d
  let QIn := QueryInput contextEncoding d
  let S := physicalTypeStackEncoding d
  let queryInput : Program _ _ In QIn :=
    projectFirst QIn S
  let stack : Program _ _ In S :=
    projectSecond QIn S
  let cache : Program _
      (List (List (List (Fin d)))) In
      (Cache d) :=
    (projectSecond
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)).comp
          queryInput
  let query : Program _
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      In (Query_caiChenPhysicalTypeStackHitReturn d) :=
    (completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle).comp
        queryInput
  let hit : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d)) :=
    (projectSecond
      (optionBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d))
      (optionBitEncoding (Row_caiChenPhysicalTypeStackHitReturn d))).comp
        query
  let typeRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalTypeStackHitReturn d) :=
    (optionGetD (Row_caiChenPhysicalTypeStackHitReturn d) []).comp hit
  let returned : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (physicalTypeStackPopReturnProgram
      d).comp (stack.fanout typeRow)
  exact typeRow.fanout
    (returned.fanout cache)

/-- On a cache hit the program returns the cached type to the parent frame. -/
@[simp] theorem physicalTypeStackHitReturnProgram_run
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
    (physicalTypeStackHitReturnProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), pre)),
          cache), stack) =
      let query :=
        (completedPrefixTypeQueryProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((context, ((markers, rows), pre)),
              cache)
      let typeRow := query.2.getD []
      (typeRow,
        ((physicalTypeStackPopReturnProgram
          d).run (stack, typeRow), cache)) := by
  simp [physicalTypeStackHitReturnProgram]

/-- A successful completed-prefix query's physical row is present
at the current cache level. -/
theorem completedPrefixTypeQueryProgram_hit_cachedAt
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
    (typeRow : List (Fin d))
    (hquery :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow) :
    typeRow.toFinset ∈
      physicalKnownTypesAt cache pre.length := by
  have hmem :=
    completedPrefixTypeQueryProgram_hit_mem
      contextEncoding d default operation
      arity support label oracle context
        markers rows pre cache typeRow
          hquery
  simp only [physicalKnownTypesAt,
    List.mem_toFinset, List.mem_map]
  exact ⟨typeRow, hmem, rfl⟩

/-- A successful physical hit returns its exact cached type to the
entered parent. Alignment and cached-row membership are preserved.
The semantic exactness of the row is an explicit query contract. -/
theorem physicalTypeStackHitReturnProgram_preserves_invariants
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
    (typeRow : List (Fin d))
    (hquery :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow)
    (hrowExact : typeRow.toFinset =
      prefixType (support context)
        (label context) child.2.1) :
    let result :=
      (physicalTypeStackHitReturnProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((context,
              ((markers, rows), pre)),
              cache),
            child :: parent :: rest)
    result.1 = typeRow ∧
    IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues result.2.1 ∧
    ArePhysicalReturnedRowsCached
      (n := arity context)
        result.2.2 result.2.1 := by
  have hrowCached : typeRow.toFinset ∈
      physicalKnownTypesAt cache
        child.2.1.length := by
    rw [← hpre]
    exact completedPrefixTypeQueryProgram_hit_cachedAt
      contextEncoding d default operation
      arity support label oracle context
      markers rows pre cache typeRow
        hquery
  obtain ⟨hparentEntered, _, _⟩ :=
    alignedPhysicalTypeStack_adjacent_prefix
      (support context) (label context)
      nextValues child parent rest haligned
  have hlength :=
    alignedPhysicalTypeStack_adjacent_length
      (support context) (label context)
      nextValues child parent rest haligned
  have hrowCachedParent :
      typeRow.toFinset ∈
        physicalKnownTypesAt cache
          (parent.2.1.length + 1) := by
    rw [← hlength]
    exact hrowCached
  have haligned' :=
    physicalTypeStackPopReturnProgram_preserves_alignment
      (support context) (label context)
      nextValues child parent rest haligned
      typeRow hrowExact
  have hcached' :=
    physicalTypeStackPopReturnProgram_preserves_cachedRows
      cache cache
      (fun _ => Finset.Subset.rfl)
      child parent rest hcached
      hparentEntered typeRow
        hrowCachedParent
  simp only [physicalTypeStackHitReturnProgram_run,
    hquery, Option.getD_some]
  exact ⟨trivial, haligned', hcached'⟩

end SymPlGH.Problem.CaiChen
