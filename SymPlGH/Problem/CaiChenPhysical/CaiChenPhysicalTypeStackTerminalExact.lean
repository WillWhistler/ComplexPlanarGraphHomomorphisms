module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackTerminalReturn
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalUpdateClosureProgram

/-!
# Exact terminal type-search return under a true cache miss

The terminal branch composes the source-paid singleton-label
update with stack return. Its completed theorem packages exact row,
faithful and successor-closed cache, one added cache record, and the
two stack alignment invariants under the stated frame and query
resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- The terminal branch of a recursive type-discovery call is exact
and preserves the cache and stack invariants. Its genuine miss and
source frame are supplied explicitly. -/
theorem physicalTypeStackTerminalReturnProgram_exact_closed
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
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (hpreLength : pre.length = arity context)
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (htargetPre : (List.ofFn target).take
      pre.length = pre)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hmiss :
      ((prefixCacheQueryProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), pre)),
              cache[pre.length]?.getD [])).2 =
                none)
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hpre : pre = child.2.1)
    (nextValues : List (Fin d) → List (Fin d))
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues (child :: parent :: rest))
    (hcached : ArePhysicalReturnedRowsCached
      (n := arity context) cache
        (child :: parent :: rest)) :
    let result :=
      (physicalTypeStackTerminalReturnProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((context, ((markers, rows), pre)),
              cache),
            child :: parent :: rest)
    result.1.toFinset =
        prefixType (support context)
          (label context) pre ∧
    IsFaithfulPhysicalTypeCache
      (support context) (label context)
        result.2.2 ∧
    IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes result.2.2) ∧
    result.2.2.flatten.length =
      cache.flatten.length + 1 ∧
    IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues result.2.1 ∧
    ArePhysicalReturnedRowsCached
      (n := arity context)
        result.2.2 result.2.1 := by
  obtain ⟨fullRow, typeRow, updatedCache,
      hterminal, _, htypeExact,
      hfaithful, hcount⟩ :=
    physicalTerminalUpdateProgram_exact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition
      markers hlen rows hrows hframe
      pre hpreLength target hsupported
      htargetPre cache hcache hmiss
  have hclosed' :=
    physicalTerminalUpdateProgram_preserves_closed
      contextEncoding d default operation
      arity support label oracle
      context markers rows pre hpreLength
      cache hcache hclosed
  rw [hterminal] at hclosed'
  have hindex : pre.length < cache.length := by
    rw [hcache.1, hpreLength]
    omega
  have hrowExactChild :
      (((physicalTerminalUpdateProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).1.2).toFinset =
        prefixType (support context)
          (label context) child.2.1 := by
    rw [hterminal, ← hpre]
    exact htypeExact
  have hinvariants :=
    physicalTypeStackTerminalReturnProgram_preserves_invariants
      contextEncoding d default operation
      arity support label oracle context
      markers rows pre cache child parent
      rest hpre nextValues haligned hcached
      hindex hrowExactChild
  simp only [physicalTypeStackTerminalReturnProgram_run,
    hterminal] at hinvariants ⊢
  exact ⟨htypeExact, hfaithful,
    hclosed', hcount, hinvariants.1,
      hinvariants.2⟩

end SymPlGH.Problem.CaiChen
