module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackEnter
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalCacheClosureUpdate
public import SymPlGH.Problem.CaiChen.CaiChenTypeUnionProgram
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid nonterminal return and cache insertion

When an entered frame has exhausted its pending values, its returned
child rows are flattened and deduplicated into the parent type. The
machine inserts that row at the prefix-length cache level, pops the
current frame, and passes the row to its caller's frame. Correctness
of the child rows and genuinely missed parent remain explicit
semantic hypotheses, rather than machine-level oracles.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackFinalize (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackFinalize (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackFinalize d)
abbrev Rows_caiChenPhysicalTypeStackFinalize (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackFinalize d)
abbrev CaiChenPhysicalTypeStackFinalize.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackFinalize
abbrev CaiChenPhysicalTypeStackFinalize.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev CaiChenPhysicalTypeStackFinalize.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeStackFinalize d)
abbrev Input_caiChenPhysicalTypeStackFinalize (d : ℕ) :=
  prodBitEncoding (Stack d) (Cache d)
abbrev Output_caiChenPhysicalTypeStackFinalize (d : ℕ) :=
  prodBitEncoding (Row_caiChenPhysicalTypeStackFinalize d)
    (prodBitEncoding (Stack d) (Cache d))

/-- Finalize the top nonterminal frame using only physical child
rows, cache insertion, and parent-stack return programs. Empty-stack
input leaves the cache unchanged and returns an empty row. -/
noncomputable def physicalTypeStackFinalizeProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d) ×
        List (List (List (Fin d))))
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      (Input_caiChenPhysicalTypeStackFinalize d) (Output_caiChenPhysicalTypeStackFinalize d) := by
  let In := Input_caiChenPhysicalTypeStackFinalize d
  let S := Stack d
  let C := Cache d
  let R := Row_caiChenPhysicalTypeStackFinalize d
  let Fr := Frame d
  let P := prodBitEncoding R
    (prodBitEncoding R (Rows_caiChenPhysicalTypeStackFinalize d))
  let Tail := prodBitEncoding R (Rows_caiChenPhysicalTypeStackFinalize d)
  let stack : Program _ _ In S :=
    projectFirst S C
  let cache : Program _ _ In C :=
    projectSecond S C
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
      (PhysicalTypeStackFrame d) In Fr :=
    (optionGetD Fr (false, ([], ([], [])))).comp
      topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In P :=
    (projectSecond boolBitEncoding P).comp top
  let pre : Program _ (List (Fin d)) In R :=
    (projectFirst R Tail).comp fields
  let tailFields : Program _
      (List (Fin d) × List (List (Fin d)))
      In Tail :=
    (projectSecond R Tail).comp fields
  let childRows : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeStackFinalize d) :=
    (projectSecond R (Rows_caiChenPhysicalTypeStackFinalize d)).comp
      tailFields
  let typeRow : Program _
      (List (Fin d)) In R :=
    (typeUnionProgram d).comp childRows
  let level : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenPhysicalTypeStackFinalize d)).comp pre
  let updatedCache : Program _
      (List (List (List (Fin d))))
      In C :=
    (insertPhysicalTypeProgram d).comp
      ((level.fanout typeRow).fanout
        cache)
  let rest : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (dropFirstFramedList Fr).comp stack
  let returned : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (physicalTypeStackReturnProgram d).comp
      (rest.fanout typeRow)
  let present : Program _
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      In (Output_caiChenPhysicalTypeStackFinalize d) :=
    typeRow.fanout
      (returned.fanout updatedCache)
  let emptyRow : Program _
      (List (Fin d)) In R :=
    constant In R []
  let emptyStack : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    constant In S []
  let absent : Program _
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      In (Output_caiChenPhysicalTypeStackFinalize d) :=
    emptyRow.fanout
      (emptyStack.fanout cache)
  exact (selectByBool (Output_caiChenPhysicalTypeStackFinalize d)).comp
    (hasTop.fanout
      (present.fanout absent))

/-- The finalize program pops an entered frame, inserts its type into the cache and returns it. -/
@[simp] theorem physicalTypeStackFinalizeProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d)))) :
    (physicalTypeStackFinalizeProgram d).run
      (stack, cache) =
      match stack with
      | [] => ([], ([], cache))
      | frame :: rest =>
          let typeRow :=
            (typeUnionProgram d).run
              frame.2.2.2
          (typeRow,
            ((physicalTypeStackReturnProgram d).run
              (rest, typeRow),
              (insertPhysicalTypeProgram d).run
                ((frame.2.1.length, typeRow),
                  cache))) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackFinalizeProgram]
  | cons frame rest =>
      simp [physicalTypeStackFinalizeProgram]

/-- Finalizing a genuine nonterminal miss inserts one exact type row
and retains both physical cache faithfulness and semantic successor
closure. The child-row alignment, true miss, and child-cache coverage
are explicit hypotheses. -/
theorem physicalTypeStackFinalizeProgram_cache_exact_closed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hlen : frame.2.1.length < n)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hrowExact :
      ((typeUnionProgram d).run
        frame.2.2.2).toFinset =
          prefixType support label frame.2.1)
    (hnonempty :
      (prefixType support label
        frame.2.1).Nonempty)
    (hnew : ∀ cached ∈
      cache[frame.2.1.length]?.getD [],
      Disjoint
        (prefixType support label frame.2.1)
        cached.toFinset)
    (hchildren : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      prefixType support label
        (frame.2.1 ++ [value]) ∈
          physicalKnownTypes
            (n := n) cache
              ⟨frame.2.1.length + 1,
                by omega⟩) :
    let updated :=
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.2
    IsFaithfulPhysicalTypeCache
      support label updated ∧
    IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes updated) ∧
    updated.flatten.length =
      cache.flatten.length + 1 := by
  let typeRow := (typeUnionProgram d).run
    frame.2.2.2
  have hrowNodup : typeRow.Nodup :=
    typeUnionProgram_run_nodup d
      frame.2.2.2
  have hrowType : typeRow.toFinset ∈
      levelTypes support label
        frame.2.1.length := by
    rw [hrowExact]
    exact prefixType_mem_levelTypes
      support label frame.2.1
        hnonempty
  have hnew' : ∀ cached ∈
      cache[frame.2.1.length]?.getD [],
      Disjoint typeRow.toFinset
        cached.toFinset := by
    intro cached hcached
    rw [hrowExact]
    exact hnew cached hcached
  have hindex : frame.2.1.length <
      cache.length := by
    rw [hcache.1]
    omega
  have hfaithful :=
    insertPhysicalTypeProgram_preserves
      support label cache hcache
      frame.2.1.length hindex typeRow
      hrowNodup hrowType hnew'
  have hclosure :=
    physicalKnownTypes_insert_parent_preserves_closed
      support label hpartition cache hcache
        hclosed frame.2.1 hlen typeRow
          hrowExact hchildren
  have hcount :=
    insertPhysicalTypeProgram_total_rows_succ
      d frame.2.1.length typeRow cache
        hindex
  simpa only [physicalTypeStackFinalizeProgram_run]
    using And.intro hfaithful
      (And.intro hclosure hcount)

/-- Popping an entered frame and passing its deduplicated type row
to the next parent preserves the bounded physical stack invariant.
The caller's child-row slot must have remaining capacity. -/
theorem physicalTypeStackFinalizeProgram_stack_bounded
    (d n : ℕ)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n (frame :: rest))
    (hroom : ∀ parent tail,
      rest = parent :: tail →
        parent.2.2.2.length < d)
    (cache : List (List (List (Fin d)))) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.1 := by
  have hrest : IsBoundedPhysicalTypeStack
      d n rest := by
    constructor
    · have hdepth := hstack.1
      simp only [List.length_cons] at hdepth
      omega
    · intro parent hparent
      exact hstack.2 parent
        (by simp [hparent])
  have hrowNodup :=
    typeUnionProgram_run_nodup d
      frame.2.2.2
  simpa only [physicalTypeStackFinalizeProgram_run]
    using
      physicalTypeStackReturnProgram_preserves_bounded
        d n rest
          ((typeUnionProgram d).run
            frame.2.2.2)
          hrest hrowNodup hroom

end SymPlGH.Problem.CaiChen
