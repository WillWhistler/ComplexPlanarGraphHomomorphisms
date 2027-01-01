module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackHitReturn
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackSupported

/-!
# Exact cache-hit return in physical type discovery

A successful query of a faithful partial cache already gives the
exact prefix type under Type Partition. This module connects that
semantic hit theorem to the source-paid pop-and-return action,
retaining the cache and the two stack invariants.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- The costed cache-hit branch returns the exact prefix type and
keeps the faithful closed cache and aligned stack invariant. A
nonempty prefix type supplies the complete tuple witness used by
the partial-cache hit theorem. -/
theorem physicalTypeStackHitReturnProgram_exact_closed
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
    (hnonemptyPre :
      (prefixType (support context)
        (label context) pre).Nonempty)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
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
    (fullRow typeRow : List (Fin d))
    (hquery :
      (completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache) =
        (some fullRow, some typeRow)) :
    let result :=
      (physicalTypeStackHitReturnProgram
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
      cache.flatten.length ∧
    IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues result.2.1 ∧
    ArePhysicalReturnedRowsCached
      (n := arity context)
        result.2.2 result.2.1 := by
  obtain ⟨classId, hclass⟩ :=
    hnonemptyPre
  obtain ⟨target, _, htargetPre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      pre classId).1 hclass
  have htypeExact :=
    (partialPrefixTypeQueryProgram_hit_exact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition
      markers hlen rows hrows hframe
      cache hcache pre target htargetPre
      fullRow typeRow hquery).2.2.2
  have hquerySome :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow := by
    rw [hquery]
  have hrowExactChild :
      typeRow.toFinset =
        prefixType (support context)
          (label context) child.2.1 := by
    rw [← hpre]
    exact htypeExact
  have hinvariants :=
    physicalTypeStackHitReturnProgram_preserves_invariants
      contextEncoding d default operation
      arity support label oracle context
      markers rows pre cache child parent
      rest hpre nextValues haligned hcached
      typeRow hquerySome hrowExactChild
  simp only [physicalTypeStackHitReturnProgram_run,
    hquery, Option.getD_some] at hinvariants ⊢
  exact ⟨htypeExact, hcache, hclosed,
    trivial, hinvariants.2.1,
      hinvariants.2.2⟩

end SymPlGH.Problem.CaiChen
