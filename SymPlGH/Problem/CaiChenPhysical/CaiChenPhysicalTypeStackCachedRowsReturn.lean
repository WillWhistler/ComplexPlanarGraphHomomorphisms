module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRowsPush

/-!
# Cached-row invariant across child return and cache growth

Cache insertions only add semantic types. Returning a child row to its
parent preserves cached-row membership when that returned row is
already present in the new cache. This covers both a cache hit and a
genuine miss insertion; branch-specific proofs supply the row premise.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Every semantic type known by the old physical cache remains known
by the new one, at each natural level. -/
def ExtendsPhysicalTypeCache
    {d : ℕ}
    (older newer :
      List (List (List (Fin d)))) : Prop :=
  ∀ index,
    physicalKnownTypesAt older index ⊆
      physicalKnownTypesAt newer index

/-- Project a physical insertion at any natural cache level. -/
theorem physicalKnownTypesAt_insert_eq
    {d : ℕ}
    (cache : List (List (List (Fin d))))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d))
    (level : ℕ) :
    physicalKnownTypesAt
        ((insertPhysicalTypeProgram d).run
          ((index, row), cache)) level =
      if level = index then
        insert row.toFinset
          (physicalKnownTypesAt cache level)
      else physicalKnownTypesAt cache level := by
  classical
  by_cases heq : level = index
  · subst index
    simp [physicalKnownTypesAt,
      insertPhysicalTypeProgram_run, hindex]
  · simp [physicalKnownTypesAt,
      insertPhysicalTypeProgram_run,
      heq, Ne.symm heq]

/-- Every in-range source-paid cache insertion extends the old
semantic cache at all levels. -/
theorem insertPhysicalTypeProgram_extends
    (d : ℕ)
    (cache : List (List (List (Fin d))))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d)) :
    ExtendsPhysicalTypeCache cache
      ((insertPhysicalTypeProgram d).run
        ((index, row), cache)) := by
  intro level
  rw [physicalKnownTypesAt_insert_eq
    cache index hindex row level]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- The newly inserted physical type row is present at its cache
level after the source-paid update. -/
theorem insertPhysicalTypeProgram_new_row_mem
    (d : ℕ)
    (cache : List (List (List (Fin d))))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d)) :
    row.toFinset ∈
      physicalKnownTypesAt
        ((insertPhysicalTypeProgram d).run
          ((index, row), cache)) index := by
  rw [physicalKnownTypesAt_insert_eq
    cache index hindex row index]
  simp

/-- Nonterminal finalization only adds a semantic type to the
physical cache, even before its exactness is established. -/
theorem physicalTypeStackFinalizeProgram_extends_cache
    (d : ℕ)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (hindex : frame.2.1.length <
      cache.length) :
    ExtendsPhysicalTypeCache cache
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.2 := by
  rw [physicalTypeStackFinalizeProgram_run]
  exact insertPhysicalTypeProgram_extends
    d cache frame.2.1.length hindex
      ((typeUnionProgram d).run
        frame.2.2.2)

/-- The row returned by nonterminal finalization is already in its
updated physical cache. -/
theorem physicalTypeStackFinalizeProgram_row_cached
    (d : ℕ)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (hindex : frame.2.1.length <
      cache.length) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)
    result.1.toFinset ∈
      physicalKnownTypesAt result.2.2
        frame.2.1.length := by
  rw [physicalTypeStackFinalizeProgram_run]
  exact insertPhysicalTypeProgram_new_row_mem
    d cache frame.2.1.length hindex
      ((typeUnionProgram d).run
        frame.2.2.2)

/-- Returning a cached child row to an entered parent preserves the
membership invariant for that parent and all lower stack frames.
The cache may have grown during the child call. -/
theorem physicalTypeStackPopReturnProgram_preserves_cachedRows
    {d n : ℕ}
    (older newer :
      List (List (List (Fin d))))
    (hextend : ExtendsPhysicalTypeCache
      older newer)
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) older
        (child :: parent :: rest))
    (hparentEntered : parent.1 = true)
    (row : List (Fin d))
    (hrowCached : row.toFinset ∈
      physicalKnownTypesAt newer
        (parent.2.1.length + 1)) :
    ArePhysicalReturnedRowsCached (n := n)
      newer
        ((physicalTypeStackPopReturnProgram
          d).run
            (child :: parent :: rest,
              row)) := by
  rw [physicalTypeStackPopReturnProgram_run,
    physicalTypeStackReturnProgram_run]
  intro frame hframe hentered
  rcases List.mem_cons.mp hframe with
    hparent | hrest
  · subst frame
    have hold := hcached parent
      (by simp) hparentEntered
    refine ⟨hold.1, ?_⟩
    intro returned hreturned
    rcases List.mem_append.mp hreturned with
      hprior | hnew
    · exact hextend _
        (hold.2 returned hprior)
    · have heq : returned = row := by
        simpa only [List.mem_singleton]
          using hnew
      subst returned
      exact hrowCached
  · have hold := hcached frame
      (by simp [hrest]) hentered
    refine ⟨hold.1, ?_⟩
    intro returned hreturned
    exact hextend _
      (hold.2 returned hreturned)

end SymPlGH.Problem.CaiChen
