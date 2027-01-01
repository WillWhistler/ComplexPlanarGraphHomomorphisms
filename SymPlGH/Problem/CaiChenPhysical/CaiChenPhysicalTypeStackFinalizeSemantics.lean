module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAdjacent

/-!
# Semantic finalization of an aligned physical type frame

The returned child rows of an exhausted frame are aligned with the
scanner's supported next values. Their physical union is therefore
the exact parent type. The same alignment and cached-row invariant
give the child-cache premise needed by the closure update. The
scanner's coverage property remains explicit here.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Any returned row in an aligned child-row sequence belongs to the
type of its associated next value. -/
theorem physicalChildRowsAligned_row
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : PhysicalChildRowsAligned
      support label pre values rows)
    (row : List (Fin d))
    (hrow : row ∈ rows) :
    ∃ value ∈ values,
      row.toFinset =
        prefixType support label
          (pre ++ [value]) := by
  induction haligned with
  | nil => cases hrow
  | @cons firstValue firstRow
      laterValues laterRows hfirst _ ih =>
      rcases List.mem_cons.mp hrow with
        heq | htail
      · subst row
        exact ⟨firstValue, by simp, hfirst⟩
      · obtain ⟨value, hvalue,
          hexact⟩ := ih htail
        exact ⟨value, by simp [hvalue],
          hexact⟩

/-- The source-paid union of the returned rows in an exhausted,
aligned frame prints exactly its parent prefix type. -/
theorem alignedPhysicalTypeStack_final_row_exact
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: rest))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hlen : frame.2.1.length < n)
    (hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈ nextValues frame.2.1) :
    ((typeUnionProgram d).run
      frame.2.2.2).toFinset =
        prefixType support label
          frame.2.1 := by
  classical
  have hrows : PhysicalChildRowsAligned
      support label frame.2.1
        (nextValues frame.2.1)
          frame.2.2.2 :=
    alignedPhysicalTypeFrame_final_children
      support label nextValues frame
        hentered hpending haligned.1
  ext classId
  rw [List.mem_toFinset,
    mem_typeUnionProgram_run,
    prefixType_eq_childUnion
      support label frame.2.1 hlen,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨row, hrow, hclass⟩
    obtain ⟨value, _, hexact⟩ :=
      physicalChildRowsAligned_row
        support label frame.2.1
        (nextValues frame.2.1)
        frame.2.2.2 hrows row hrow
    refine ⟨value, Finset.mem_univ _, ?_⟩
    rw [← hexact]
    simpa only [List.mem_toFinset] using hclass
  · rintro ⟨value, _, hclass⟩
    have hnonempty :
        (prefixType support label
          (frame.2.1 ++ [value])).Nonempty :=
      ⟨classId, hclass⟩
    obtain ⟨row, hrow, hexact⟩ :=
      physicalChildRowsAligned_mem
        support label frame.2.1
        (nextValues frame.2.1)
        frame.2.2.2 hrows value
          (hscanner value hnonempty)
    refine ⟨row, hrow, ?_⟩
    rw [← hexact] at hclass
    simpa only [List.mem_toFinset] using hclass

/-- The aligned stack and cached-row invariant discharge the exact
row and child-cache premises of nonterminal cache finalization.
Only the genuine-miss, cache-faithfulness, and Type Partition
hypotheses remain at this interface. -/
theorem alignedPhysicalTypeStack_finalize_cache_exact_closed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: rest))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈ nextValues frame.2.1)
    (hnonempty :
      (prefixType support label
        frame.2.1).Nonempty)
    (hnew : ∀ cached ∈
      cache[frame.2.1.length]?.getD [],
      Disjoint
        (prefixType support label frame.2.1)
        cached.toFinset) :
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
  obtain ⟨hlen, hchildrenAt⟩ :=
    alignedPhysicalTypeStack_final_children_cached
      support label nextValues frame
        rest haligned cache hcached
          hentered hpending hscanner
  have hrowExact :=
    alignedPhysicalTypeStack_final_row_exact
      support label nextValues frame
        rest haligned hentered hpending
          hlen hscanner
  have hchildren : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      prefixType support label
        (frame.2.1 ++ [value]) ∈
          physicalKnownTypes (n := n) cache
            ⟨frame.2.1.length + 1,
              by omega⟩ := by
    intro value hnonemptyChild
    change prefixType support label
      (frame.2.1 ++ [value]) ∈
        physicalKnownTypesAt cache
          (frame.2.1.length + 1)
    exact hchildrenAt value hnonemptyChild
  exact physicalTypeStackFinalizeProgram_cache_exact_closed
    support label hpartition frame rest
      hlen cache hcache hclosed hrowExact
        hnonempty hnew hchildren

end SymPlGH.Problem.CaiChen
