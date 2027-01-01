module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeEnteredBounded

/-!
# Bounded unentered and complete controller transitions

A physical cache hit returns a row already stored at the queried
level, hence duplicate-free under cache faithfulness. A terminal
return prints a singleton class row even on malformed inputs. The
aligned parent has one return-row slot by the pinned scanner's
nodup property. These facts close the bounded-stack obligation for
all physical controller branches.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

/-- A successful completed-prefix query from a faithful cache
returns a duplicate-free physical class row. -/
theorem completedPrefixTypeQueryProgram_hit_nodup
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
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hpre : pre.length ≤ arity context)
    (typeRow : List (Fin d))
    (hquery :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow) :
    typeRow.Nodup := by
  have hindex : pre.length < cache.length := by
    rw [hcache.1]
    omega
  have hmem :=
    completedPrefixTypeQueryProgram_hit_mem
      contextEncoding d default operation
      arity support label oracle context
        markers rows pre cache typeRow hquery
  have hlevel :=
    faithfulPhysicalTypeCache_level
      (support context) (label context)
        cache hcache pre.length hindex
  exact (hlevel.2 typeRow
    (by simpa [List.getElem?_eq_getElem hindex]
      using hmem)).1

/-- A terminal return prints a singleton row, hence its class row
is duplicate-free without any semantic source assumptions. -/
theorem physicalTypeStackTerminalReturnProgram_row_nodup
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
    ((physicalTypeStackTerminalReturnProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), pre)),
            cache), stack)).1.Nodup := by
  simp [physicalTypeStackTerminalReturnProgram_run,
    physicalTerminalUpdateProgram_run,
    terminalTypeRowProgram_run]

/-- A successful cache-hit return prints the queried faithful row,
which is duplicate-free. -/
theorem physicalTypeStackHitReturnProgram_row_nodup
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
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hpre : pre.length ≤ arity context)
    (stack : List (PhysicalTypeStackFrame d))
    (typeRow : List (Fin d))
    (hquery :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow) :
    ((physicalTypeStackHitReturnProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), pre)),
            cache), stack)).1.Nodup := by
  have hrow :=
    completedPrefixTypeQueryProgram_hit_nodup
      contextEncoding d default operation
      arity support label oracle context
      markers rows pre cache hcache hpre
        typeRow hquery
  simp only [physicalTypeStackHitReturnProgram_run]
  rw [hquery]
  exact hrow

/-- An aligned physical stack has a free return-row slot whenever
its current top call has a parent. -/
theorem alignedPhysicalTypeStack_pop_room
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest)) :
    ∀ parent tail,
      (frame :: rest).drop 1 =
        parent :: tail →
      parent.2.2.2.length < d := by
  intro parent tail htail
  cases rest with
  | nil => simp at htail
  | cons actualParent actualTail =>
      simp only [List.drop_one,
        List.tail_cons] at htail
      cases htail
      exact alignedPhysicalTypeStack_parent_room_of_frame
        default operation support label
        markers rows frame parent tail
        haligned

/-- The unentered controller preserves bounded stack size on all
three source-paid branches. A cache hit uses its faithful row; a
terminal miss prints a singleton; an entry changes no stack depth. -/
theorem physicalTypeUnenteredStepProgram_preserves_bounded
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
    (hstack : IsBoundedPhysicalTypeStack
      d (arity context) (frame :: rest))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context)
        cache)
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest)) :
    IsBoundedPhysicalTypeStack
      d (arity context)
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache),
              lastRow))).1.1 := by
  let branch :=
    (physicalTypeStackTopQueryProgram
      contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)
  have hroom :=
    alignedPhysicalTypeStack_pop_room
      default operation (support context)
      (label context) markers rows
      frame rest haligned
  cases hhit : branch.2.1 with
  | true =>
      obtain ⟨typeRow, hquery⟩ :=
        (physicalTypeStackTopQueryProgram_hit_iff
          contextEncoding d default operation
          arity support label oracle context
          markers rows frame rest cache).mp hhit
      rw [physicalTypeUnenteredStepProgram_run_hit
        contextEncoding d default operation
          arity support label oracle context
          markers rows frame rest cache lastRow
            hhit]
      rw [physicalTypeStackHitReturnProgram_run]
      have hrow : typeRow.Nodup :=
        completedPrefixTypeQueryProgram_hit_nodup
          contextEncoding d default operation
          arity support label oracle context
          markers rows frame.2.1 cache hcache
          (hstack.2 frame (by simp)).1
          typeRow hquery
      simp only [hquery, Option.getD_some]
      exact physicalTypeStackPopReturnProgram_preserves_bounded
        d (arity context) (frame :: rest)
          typeRow hstack hrow hroom
  | false =>
      cases hterminal : branch.2.2 with
      | true =>
          rw [physicalTypeUnenteredStepProgram_run_terminal
            contextEncoding d default operation
              arity support label oracle context
              markers rows frame rest cache lastRow
                hhit hterminal]
          rw [physicalTypeStackTerminalReturnProgram_run]
          exact physicalTypeStackPopReturnProgram_preserves_bounded
            d (arity context) (frame :: rest)
            _ hstack
            (physicalTypeStackTerminalReturnProgram_row_nodup
              contextEncoding d default operation
              arity support label oracle context
              markers rows frame.2.1 cache
              (frame :: rest)) hroom
      | false =>
          rw [physicalTypeUnenteredStepProgram_run_enter
            contextEncoding d default operation
              arity support label oracle context
              markers rows frame rest cache lastRow
                hhit hterminal]
          exact physicalTypeStackEnterFromFrameProgram_preserves_bounded
            d (arity context) default operation
              markers rows (frame :: rest) hstack

/-- The complete physical search step preserves the checked stack
bound. Faithful cache rows pay for hits; the depth and entered-prefix
invariants pay for child pushes. -/
theorem physicalTypeSearchStepProgram_preserves_bounded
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
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstack : IsBoundedPhysicalTypeStack
      d (arity context) stack)
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context)
        cache)
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre)) stack)
    (hdepth : IsDepthExactPhysicalTypeStack
      stack)
    (hnonterminal :
      AreEnteredPhysicalFramesNonterminal
        (arity context) stack) :
    IsBoundedPhysicalTypeStack
      d (arity context)
      (((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((stack, cache), lastRow))).2.1.1) := by
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hstack
  | cons frame rest =>
      cases hentered : frame.1 with
      | true =>
          rw [physicalTypeSearchStepProgram_run_entered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          exact physicalTypeEnteredStepProgram_preserves_bounded
            default operation (support context)
              (label context) markers rows
              frame rest hentered hstack
              haligned hdepth hnonterminal
              cache lastRow
      | false =>
          rw [physicalTypeSearchStepProgram_run_unentered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          exact physicalTypeUnenteredStepProgram_preserves_bounded
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest cache
                lastRow hstack hcache haligned

/-- Every branch of the physical search controller keeps its last
returned row duplicate-free. The entered finalization deduplicates
the union of child rows; hits read a faithful cached row; terminal
misses print a singleton. -/
theorem physicalTypeSearchStepProgram_preserves_lastRow_nodup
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
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup)
    (hstack : IsBoundedPhysicalTypeStack
      d (arity context) stack)
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context)
        cache) :
    (((physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((stack, cache), lastRow))).2.2).Nodup := by
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hlast
  | cons frame rest =>
      cases hentered : frame.1 with
      | true =>
          rw [physicalTypeSearchStepProgram_run_entered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          cases hpending : frame.2.2.1 with
          | nil =>
              rw [physicalTypeEnteredStepProgram_run_final
                d default frame rest hpending cache
                  lastRow]
              exact typeUnionProgram_run_nodup
                d frame.2.2.2
          | cons value remaining =>
              rw [physicalTypeEnteredStepProgram_run_pending
                d default frame rest value remaining
                  hpending cache lastRow]
              exact hlast
      | false =>
          rw [physicalTypeSearchStepProgram_run_unentered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          let branch :=
            (physicalTypeStackTopQueryProgram
              contextEncoding d default operation
              arity support label oracle).run
                ((context,
                    ((markers, rows),
                      frame :: rest)), cache)
          cases hhit : branch.2.1 with
          | true =>
              obtain ⟨typeRow, hquery⟩ :=
                (physicalTypeStackTopQueryProgram_hit_iff
                  contextEncoding d default operation
                  arity support label oracle context
                  markers rows frame rest cache).mp
                    hhit
              rw [physicalTypeUnenteredStepProgram_run_hit
                contextEncoding d default operation
                  arity support label oracle context
                  markers rows frame rest cache lastRow
                    hhit]
              exact physicalTypeStackHitReturnProgram_row_nodup
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame.2.1 cache
                hcache (hstack.2 frame (by simp)).1
                (frame :: rest) typeRow hquery
          | false =>
              cases hterminal : branch.2.2 with
              | true =>
                  rw [physicalTypeUnenteredStepProgram_run_terminal
                    contextEncoding d default operation
                      arity support label oracle context
                      markers rows frame rest cache lastRow
                        hhit hterminal]
                  exact physicalTypeStackTerminalReturnProgram_row_nodup
                    contextEncoding d default operation
                    arity support label oracle context
                    markers rows frame.2.1 cache
                    (frame :: rest)
              | false =>
                  rw [physicalTypeUnenteredStepProgram_run_enter
                    contextEncoding d default operation
                      arity support label oracle context
                      markers rows frame rest cache lastRow
                        hhit hterminal]
                  exact hlast

end SymPlGH.Problem.CaiChen
