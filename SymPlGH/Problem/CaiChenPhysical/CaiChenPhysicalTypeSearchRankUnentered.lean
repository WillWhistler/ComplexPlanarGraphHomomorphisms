module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankEntered
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeUnenteredStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalPinnedScanner

/-!
# Rank descent for unentered type-search actions

The physical top query chooses a cache hit, a terminal insertion, or
a nonterminal frame entry. This file connects each branch of the
source-paid controller to the rank-action laws.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

/-- A nonterminal miss enters the literal source-paid scanner row.
Its duplicate-free output has at most `d` values; the valid-state
invariant supplies the post-state reserve ceiling. -/
theorem physicalTypeUnenteredStepProgram_rank_enter_lt
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ) (default : Fin d)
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
    (hflag : frame.1 = false)
    (hmiss :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), frame :: rest)),
            cache)).2.1 = false)
    (hnonterminal :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), frame :: rest)),
            cache)).2.2 = false)
    (hafter : physicalTypeSearchReserve
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) ≤
      physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) <
    physicalTypeSearchRank d n
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  rw [physicalTypeUnenteredStepProgram_run_enter
    contextEncoding d default operation arity support
    label oracle context markers rows frame rest cache
    lastRow hmiss hnonterminal]
  rw [physicalTypeUnenteredStepProgram_run_enter
    contextEncoding d default operation arity support
    label oracle context markers rows frame rest cache
    lastRow hmiss hnonterminal] at hafter
  rw [physicalTypeStackEnterFromFrameProgram_run]
  rw [physicalTypeStackEnterFromFrameProgram_run] at hafter
  let nextValues :=
    (physicalPinnedNextValuesProgram d default operation).run
      ((markers, rows), frame.2.1)
  have hnext : nextValues.length ≤ d := by
    simpa [nextValues] using
      (physicalPinnedNextValuesProgram_nodup
        d default operation markers rows frame.2.1).length_le_card
  exact physicalTypeSearchRank_enter_lt frame rest cache
    lastRow nextValues hflag hnext hafter

/-- A cache-hit branch returns the cached row and removes its
unentered frame. The row's actual value does not affect the rank. -/
theorem physicalTypeUnenteredStepProgram_rank_hit_lt
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ) (default : Fin d)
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
    (hflag : frame.1 = false)
    (hhit :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), frame :: rest)),
            cache)).2.1 = true) :
    physicalTypeSearchRank d n
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) <
    physicalTypeSearchRank d n
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  rw [physicalTypeUnenteredStepProgram_run_hit
    contextEncoding d default operation arity support
    label oracle context markers rows frame rest cache
    lastRow hhit]
  rw [physicalTypeStackHitReturnProgram_run]
  simp only [physicalTypeStackPopReturnProgram_run]
  exact physicalTypeSearchRank_hitReturn_lt frame rest
    cache lastRow _ hflag

/-- A terminal miss inserts exactly one physical cache row, then
returns from the unentered frame. The cache-level bound is the
literal insertion precondition; valid states supply the reserve
ceiling after the action. -/
theorem physicalTypeUnenteredStepProgram_rank_terminal_lt
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ) (default : Fin d)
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
    (hflag : frame.1 = false)
    (hindex : frame.2.1.length < cache.length)
    (hmiss :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), frame :: rest)),
            cache)).2.1 = false)
    (hterminal :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), frame :: rest)),
            cache)).2.2 = true)
    (hafter : physicalTypeSearchReserve
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) ≤
      physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) <
    physicalTypeSearchRank d n
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  rw [physicalTypeUnenteredStepProgram_run_terminal
    contextEncoding d default operation arity support
    label oracle context markers rows frame rest cache
    lastRow hmiss hterminal]
  rw [physicalTypeUnenteredStepProgram_run_terminal
    contextEncoding d default operation arity support
    label oracle context markers rows frame rest cache
    lastRow hmiss hterminal] at hafter
  rw [physicalTypeStackTerminalReturnProgram_run,
    physicalTerminalUpdateProgram_run]
  rw [physicalTypeStackTerminalReturnProgram_run,
    physicalTerminalUpdateProgram_run] at hafter
  dsimp only at hafter ⊢
  simp only [physicalTypeStackPopReturnProgram_run] at hafter ⊢
  let extension :=
    (prefixExtensionProgram d default operation).run
      ((markers, rows), frame.2.1)
  let row :=
    (terminalTypeRowProgram contextEncoding d default
      arity support label oracle).run
        (context, extension.getD [])
  have hcount :
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)).flatten.length =
          cache.flatten.length + 1 :=
    insertPhysicalTypeProgram_total_rows_succ
      d frame.2.1.length row cache hindex
  exact physicalTypeSearchRank_terminalReturn_lt frame rest
    cache _ lastRow row hflag hcount hafter

/-- Every action selected by the source-paid unentered controller
strictly lowers the physical rank. The only structural assumptions
are the true unentered flag, a valid cache level for insertion, and
the reserve ceiling of the resulting state. -/
theorem physicalTypeUnenteredStepProgram_rank_lt
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ) (default : Fin d)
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
    (hflag : frame.1 = false)
    (hindex : frame.2.1.length < cache.length)
    (hafter : physicalTypeSearchReserve
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) ≤
      physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))) <
    physicalTypeSearchRank d n
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  let branch :=
    (physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), frame :: rest)),
          cache)
  cases hhit : branch.2.1 with
  | true =>
      exact physicalTypeUnenteredStepProgram_rank_hit_lt
        contextEncoding d n default operation arity support
          label oracle context markers rows frame rest cache
          lastRow hflag hhit
  | false =>
      cases hterminal : branch.2.2 with
      | true =>
          exact physicalTypeUnenteredStepProgram_rank_terminal_lt
            contextEncoding d n default operation arity
              support label oracle context markers rows frame
              rest cache lastRow hflag hindex hhit hterminal
                hafter
      | false =>
          exact physicalTypeUnenteredStepProgram_rank_enter_lt
            contextEncoding d n default operation arity
              support label oracle context markers rows frame
              rest cache lastRow hflag hhit hterminal hafter

end SymPlGH.Problem.CaiChen
