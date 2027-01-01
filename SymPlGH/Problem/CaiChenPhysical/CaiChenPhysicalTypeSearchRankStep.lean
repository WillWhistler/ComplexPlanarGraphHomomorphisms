module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankUnentered
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchInvariantStep

/-!
# Strict rank descent of the physical type-search controller

Every nonempty-stack action of the actual source-paid transition
decreases the polynomial rank. The cache-index premise is the
physical insert machine's bound, and the reserve premise is the
post-step consequence of the valid-state invariant.
The empty-stack transition is an identity and is therefore excluded
from strict descent.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Strict rank descent for the complete physical controller while
its call stack is nonempty. The class-label oracle is an explicit
argument. -/
theorem physicalTypeSearchStepProgram_rank_lt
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
    (hindex : frame.2.1.length < cache.length)
    (hafter : physicalTypeSearchReserve
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))).2 ≤
      physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))).2 <
    physicalTypeSearchRank d n
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  cases hflag : frame.1 with
  | true =>
      rw [physicalTypeSearchStepProgram_run_entered
        contextEncoding d default operation
          arity support label oracle context markers rows
            frame rest hflag cache lastRow]
      exact physicalTypeEnteredStepProgram_rank_lt
        default frame rest cache lastRow hflag hindex
  | false =>
      rw [physicalTypeSearchStepProgram_run_unentered
        contextEncoding d default operation
          arity support label oracle context markers rows
            frame rest hflag cache lastRow]
      rw [physicalTypeSearchStepProgram_run_unentered
        contextEncoding d default operation
          arity support label oracle context markers rows
            frame rest hflag cache lastRow] at hafter
      exact physicalTypeUnenteredStepProgram_rank_lt
        contextEncoding d n default operation arity
          support label oracle context markers rows frame rest
          cache lastRow hflag hindex hafter

/-- At a valid nonempty physical state, the invariant
preservation theorem discharges both structural bounds in strict
rank descent. This is the usable termination fact for the capped
type-discovery fold, conditional only on the supplied Mal'tsev
resources and costed class-label oracle. -/
theorem physicalTypeSearchStepProgram_rank_lt_of_valid
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
        ((frame :: rest, cache), lastRow)) :
    physicalTypeSearchRank d (arity context)
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))).2 <
    physicalTypeSearchRank d (arity context)
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) := by
  have hindex : frame.2.1.length < cache.length := by
    have hcache := hvalid.1.1
    have hframe := (hvalid.2.2.1.2 frame (by simp)).1
    change cache.length = arity context + 1 at hcache
    change frame.2.1.length ≤ arity context at hframe
    omega
  have hvalid' :=
    physicalTypeSearchStepProgram_preserves_valid
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpreserves
      hpartition markers hlen rows hrows hframe
      (((frame :: rest, cache), lastRow) :
        PhysicalTypeSearchState d) hvalid
  have hafter : physicalTypeSearchReserve
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache), lastRow))).2 ≤
        physicalTypeSearchReserveLimit d (arity context) :=
    physicalTypeSearchReserve_le_limit
      (support context) (label context)
      hpartition _ hvalid'.1 hvalid'.2.2.1
  exact physicalTypeSearchStepProgram_rank_lt
    contextEncoding d (arity context) default operation
    arity support label oracle context markers rows frame
    rest cache lastRow hindex hafter

end SymPlGH.Problem.CaiChen
