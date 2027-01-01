module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRowsReturn
public import SymPlGH.Problem.CaiChen.CaiChenCompletedPrefixQueryProgram

/-!
# Physical membership of source-paid Cai–Chen cache hits

The costed type-table query returns one of the literal rows in the
selected physical cache level. This holds even for malformed inputs;
semantic support and Type Partition are only needed to identify that
row as the correct prefix type. The membership result supplies the
cache-row invariant for the recursive hit-return branch.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- A successful physical table query selects a literal row from
the cache level indexed by the requested prefix length. -/
theorem physicalTypeTableQueryProgram_hit_mem
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (tupleRow pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (typeRow : List (Fin d))
    (hquery :
      (physicalTypeTableQueryProgram
        contextEncoding d default arity support
          label oracle).run
            ((context, tupleRow),
              (pre, cache)) = some typeRow) :
    typeRow ∈ cache[pre.length]?.getD [] := by
  rw [physicalTypeTableQueryProgram_run,
    labelCacheQueryProgram_run] at hquery
  exact (firstCachedTypeProgram_selected
    d _ (cache[pre.length]?.getD [])
      typeRow hquery).1

/-- A successful completed-prefix query returns a row from the
physical cache at that prefix length, regardless of whether the
selected complete extension satisfies the semantic relation. -/
theorem completedPrefixTypeQueryProgram_hit_mem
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
    typeRow ∈ cache[pre.length]?.getD [] := by
  rw [completedPrefixTypeQueryProgram_run]
    at hquery
  exact physicalTypeTableQueryProgram_hit_mem
    contextEncoding d default arity support
      label oracle context
      (((prefixExtensionProgram d default
        operation).run
          ((markers, rows), pre)).getD [])
      pre cache typeRow hquery

end SymPlGH.Problem.CaiChen
