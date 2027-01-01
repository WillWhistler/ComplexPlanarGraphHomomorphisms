module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheChain

/-!
# Semantic completeness of the physical Cai–Chen type cache

The cache is a physical outer list of levels, each a physical list of
class-label rows. Taking the finite set represented by each row gives
the semantic partial type list from Cai–Chen Lemma 29. If the
physical cache is faithful, successor closed, and complete at the
root, every nonempty prefix type has an actual row in the cache.
The closure and root hypotheses are supplied by the recursive driver.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The semantic type sets represented by a physical cache level. -/
noncomputable def physicalKnownTypes
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (level : Fin (n + 1)) :
    Finset (Finset (Fin d)) := by
  classical
  exact ((cache[level.val]?.getD []).map
    List.toFinset).toFinset

/-- Faithfulness of the physical rows yields the semantic partial
type-list invariant. -/
theorem physicalKnownTypes_partial
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache) :
    IsPartialTypeList support label
      (physicalKnownTypes cache) := by
  classical
  intro level typeSet htype
  obtain ⟨row, hrow, rfl⟩ :=
    List.mem_map.mp
      (List.mem_toFinset.mp htype)
  exact (hcache.2 level).2 row hrow |>.2

/-- Under explicit root and successor-closure hypotheses, the
physical cache represents every semantic type at every level. -/
theorem physicalKnownTypes_complete
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ n⟩ =
        levelTypes support label 0) :
    ∀ level : Fin (n + 1),
      physicalKnownTypes cache level =
        levelTypes support label level.val := by
  exact partialTypeList_complete_of_root_closed
    support label (physicalKnownTypes cache)
    (physicalKnownTypes_partial support label
      cache hcache) hclosed hroot

/-- Every nonempty type of a physical prefix occurs in the semantic
type alphabet at its own prefix length. -/
theorem prefixType_mem_levelTypes
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (hnonempty :
      (prefixType support label pre).Nonempty) :
    prefixType support label pre ∈
      levelTypes support label pre.length := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_image.mpr
    refine ⟨fun index : Fin pre.length =>
      pre[index.val], Finset.mem_univ _, ?_⟩
    simp only [List.ofFn_getElem]
  · exact hnonempty

/-- Every semantic level type has a literal physical prefix
representative of the indicated length. -/
theorem levelTypes_member_has_prefix
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (level : ℕ) (typeSet : Finset (Fin d))
    (htype : typeSet ∈
      levelTypes support label level) :
    ∃ pre : List (Fin d),
      pre.length = level ∧
        typeSet = prefixType support label pre := by
  obtain ⟨pre, _, hpre⟩ :=
    Finset.mem_image.mp
      (Finset.mem_filter.mp htype).1
  exact ⟨List.ofFn pre, by simp, hpre.symm⟩

/-- A complete physical cache contains a concrete row for every
nonempty supported prefix type. The resulting row is ready for the
source-paid first-cache-hit program. -/
theorem physicalCache_contains_prefixType
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ n⟩ =
        levelTypes support label 0)
    (pre : List (Fin d))
    (hpreLength : pre.length ≤ n)
    (hnonempty :
      (prefixType support label pre).Nonempty) :
    ∃ row ∈ cache[pre.length]?.getD [],
      row.toFinset =
        prefixType support label pre := by
  classical
  let level : Fin (n + 1) :=
    ⟨pre.length, by omega⟩
  have hcomplete :=
    physicalKnownTypes_complete support label
      cache hcache hclosed hroot level
  have htype : prefixType support label pre ∈
      physicalKnownTypes cache level := by
    rw [hcomplete]
    exact prefixType_mem_levelTypes
      support label pre hnonempty
  obtain ⟨row, hrow, heq⟩ :=
    List.mem_map.mp
      (List.mem_toFinset.mp htype)
  exact ⟨row, by simpa only [physicalKnownTypes,
      level] using hrow, heq⟩

/-- On a complete physical cache, the source-paid cached-type scan
finds exactly the type of any supported prefix from the label of one
supported complete extension. -/
theorem physicalCache_lookup_prefixType
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ n⟩ =
        levelTypes support label 0)
    (pre : List (Fin d))
    (hpreLength : pre.length ≤ n)
    (tuple : Fin n → Fin d)
    (hsupport : support tuple)
    (hprefix : (List.ofFn tuple).take
      pre.length = pre) :
    ∃ row : List (Fin d),
      (firstCachedTypeProgram d).run
        (label tuple,
          cache[pre.length]?.getD []) =
        some row ∧
      row.toFinset =
        prefixType support label pre := by
  classical
  let known := cache[pre.length]?.getD []
  have htypeNonempty :
      (prefixType support label pre).Nonempty :=
    ⟨label tuple,
      label_mem_prefixType support label pre
        tuple hsupport hprefix⟩
  obtain ⟨existing, hexisting,
      hexistingType⟩ :=
    physicalCache_contains_prefixType
      support label cache hcache hclosed
      hroot pre hpreLength htypeNonempty
  have hexistingKnown : existing ∈ known :=
    hexisting
  have hlabelExisting : label tuple ∈
      existing := by
    have hmem : label tuple ∈
        existing.toFinset := by
      rw [hexistingType]
      exact label_mem_prefixType
        support label pre tuple hsupport
          hprefix
    simpa only [List.mem_toFinset] using hmem
  have hsome :=
    (firstCachedTypeProgram_isSome_iff
      d (label tuple) known).2
        ⟨existing, hexistingKnown,
          hlabelExisting⟩
  have hfaithful : ∀ cached ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
          cached.toFinset =
            prefixType support label
              cachedPre := by
    intro cached hcached
    let level : Fin (n + 1) :=
      ⟨pre.length, by omega⟩
    have htype :=
      (hcache.2 level).2 cached hcached |>.2
    exact levelTypes_member_has_prefix
      support label pre.length
      cached.toFinset htype
  cases hselected :
      (firstCachedTypeProgram d).run
        (label tuple, known) with
  | none =>
      simp [hselected] at hsome
  | some row =>
      refine ⟨row, rfl, ?_⟩
      exact firstCachedTypeProgram_correct_of_partition
        support label hpartition pre tuple
        hsupport hprefix known hfaithful
        row hselected

end SymPlGH.Problem.CaiChen
