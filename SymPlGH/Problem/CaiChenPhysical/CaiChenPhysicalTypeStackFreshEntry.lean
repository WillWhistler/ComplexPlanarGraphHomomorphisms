module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFreshInsert
public import SymPlGH.Problem.CaiChen.CaiChenPrefixCacheQueryProgram

/-!
# Establishing entered-frame freshness from a source-paid miss

Before the nonterminal branch enters its stack frame, the costed
prefix-cache query has returned no cached type. For a supported
prefix, Type Partition and cache faithfulness make its type disjoint
from every stored same-level type. This is exactly the invariant
carried through deeper child calls.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- A true source-paid cache-query miss makes the current supported
prefix type disjoint from every stored type at its level. -/
theorem prefixCacheQueryProgram_miss_freshAt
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
    (hnonempty :
      (prefixType (support context)
        (label context) pre).Nonempty)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hmiss :
      ((prefixCacheQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows), pre)),
            cache[pre.length]?.getD [])).2 =
        none) :
    ∀ typeSet ∈
      physicalKnownTypesAt cache pre.length,
      Disjoint
        (prefixType (support context)
          (label context) pre) typeSet := by
  obtain ⟨classId, hclass⟩ :=
    hnonempty
  obtain ⟨target, hsupported,
      hpre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      pre classId).1 hclass
  have hpreLength : pre.length ≤
      arity context := by
    have hlen' := congrArg List.length hpre
    simp at hlen'
    omega
  let known := cache[pre.length]?.getD []
  have hlevel : IsFaithfulPhysicalTypeRows
      (support context) (label context)
      pre.length known := by
    let level : Fin (arity context + 1) :=
      ⟨pre.length, by omega⟩
    simpa only [known, level] using
      hcache.2 level
  have hfaithful : ∀ cached ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
        cached.toFinset =
          prefixType (support context)
            (label context) cachedPre := by
    intro cached hknown
    exact levelTypes_member_has_prefix
      (support context) (label context)
      pre.length cached.toFinset
      (hlevel.2 cached hknown).2
  intro typeSet htypeSet
  have hlisted : typeSet ∈
      known.map List.toFinset := by
    simpa only [physicalKnownTypesAt,
      List.mem_toFinset] using htypeSet
  obtain ⟨cached, hknown, heq⟩ :=
    List.mem_map.mp hlisted
  rw [← heq]
  exact (prefixCacheQueryProgram_miss_disjoint
    contextEncoding d default operation
    hmalTsev arity support label oracle
    context hpreserves hpartition markers
    hlen rows hrows hframe pre target
    hsupported hpre known hfaithful hmiss
    cached hknown).symm

/-- Entering a nonterminal stack frame after an actual cache miss
establishes its freshness and preserves all older entered misses. -/
theorem physicalTypeStackEnterFromFrameProgram_preserves_fresh_of_miss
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
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hnonempty :
      (prefixType (support context)
        (label context) top.2.1).Nonempty)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hfresh : ArePhysicalEnteredFramesFresh
      (support context) (label context)
        cache (top :: rest))
    (hmiss :
      ((prefixCacheQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows), top.2.1)),
            cache[top.2.1.length]?.getD [])).2 =
        none) :
    ArePhysicalEnteredFramesFresh
      (support context) (label context)
        cache
        ((physicalTypeStackEnterFromFrameProgram
          d default operation).run
            ((markers, rows),
              top :: rest)) := by
  have htopFresh :=
    prefixCacheQueryProgram_miss_freshAt
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe top.2.1
      hnonempty cache hcache hmiss
  simpa only
    [physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
    using
      physicalTypeStackEnterProgram_preserves_fresh
        (support context) (label context)
        cache top rest hfresh htopFresh _

end SymPlGH.Problem.CaiChen
