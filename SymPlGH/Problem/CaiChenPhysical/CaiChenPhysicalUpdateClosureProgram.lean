module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalCacheClosureUpdate
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalMissUpdateProgram
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTerminalUpdateProgram

/-!
# Closure carried by source-paid Cai–Chen update clients

The terminal client can only insert at the final level, so it retains
successor closure regardless of its printed row on malformed inputs.
The nonterminal client retains closure when its printed row is the exact
parent type and the recursive children are already in the old cache.
Those semantic obligations are supplied by the preceding exact branch
theorem and the stack scheduler, respectively.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

private abbrev F (d : ℕ) := finBitEncoding d
private abbrev Row (d : ℕ) := listBitEncoding (F d)

/-- The source-paid terminal branch preserves successor closure of the
physical cache. Its semantic theorem separately certifies the new row. -/
theorem physicalTerminalUpdateProgram_preserves_closed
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
    (hlen : pre.length = arity context)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache)) :
    IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes
          ((physicalTerminalUpdateProgram
            contextEncoding d default operation
            arity support label oracle).run
              ((context, ((markers, rows), pre)),
                cache)).2) := by
  rw [physicalTerminalUpdateProgram_run]
  rw [hlen]
  exact physicalKnownTypes_insert_terminal_preserves_closed
    (support context) (label context)
      cache hcache hclosed _

end SymPlGH.Problem.CaiChen
