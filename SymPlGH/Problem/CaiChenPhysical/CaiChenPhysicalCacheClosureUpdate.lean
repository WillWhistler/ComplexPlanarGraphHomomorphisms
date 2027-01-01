module

public import SymPlGH.Problem.CaiChen.CaiChenTypeClosureOnePrefix
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheUpdate

/-!
# Successor closure under physical type-cache insertion

The cache machine inserts a new type row at exactly one level. Its
semantic projection only grows. If that new row represents a
nonterminal parent prefix and every nonempty immediate child of that
prefix has already been cached, the whole successor-closure invariant
is preserved. At the terminal level closure is automatic.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Project one physical insertion to the semantic type list. -/
theorem physicalKnownTypes_insert_eq
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d))
    (level : Fin (n + 1)) :
    physicalKnownTypes
        ((insertPhysicalTypeProgram d).run
          ((index, row), cache)) level =
      if level.val = index then
        insert row.toFinset
          (physicalKnownTypes cache level)
      else physicalKnownTypes cache level := by
  classical
  by_cases heq : level.val = index
  · subst index
    simp [physicalKnownTypes,
      insertPhysicalTypeProgram_run, hindex]
  · simp [physicalKnownTypes,
      insertPhysicalTypeProgram_run,
      heq, Ne.symm heq]

/-- Inserting one physical row never removes a previously known
semantic type at any level. -/
theorem physicalKnownTypes_subset_insert
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d))
    (level : Fin (n + 1)) :
    physicalKnownTypes cache level ⊆
      physicalKnownTypes
        ((insertPhysicalTypeProgram d).run
          ((index, row), cache)) level := by
  rw [physicalKnownTypes_insert_eq
    cache index hindex row level]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- A physical insertion preserves successor closure when the newly
inserted row has all of its actual immediate child types in the old
cache. This condition is vacuous for a terminal-level insertion. -/
theorem physicalKnownTypes_insert_preserves_closed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d))
    (hnewClosed : ∀ level : Fin n,
      level.val = index →
      ∀ child ∈
        levelTypes support label (level.val + 1),
        child ⊆ row.toFinset →
          child ∈ physicalKnownTypes cache level.succ) :
    IsSuccessorClosedTypeList support label
      (physicalKnownTypes
        ((insertPhysicalTypeProgram d).run
          ((index, row), cache))) := by
  intro level parent hparent child hchild hsubset
  have hparent' := hparent
  rw [physicalKnownTypes_insert_eq
    cache index hindex row level.castSucc]
    at hparent'
  have hchildMonotone :=
    physicalKnownTypes_subset_insert
      cache index hindex row level.succ
  by_cases heq : level.val = index
  · simp only [Fin.val_castSucc, heq,
      ↓reduceIte] at hparent'
    rcases Finset.mem_insert.mp hparent' with
      hnew | hold
    · have hparentEq : parent = row.toFinset :=
        hnew
      rw [hparentEq] at hsubset
      exact hchildMonotone
        (hnewClosed level heq child hchild
          hsubset)
    · exact hchildMonotone
        (hclosed level parent hold child
          hchild hsubset)
  · simp only [Fin.val_castSucc,
      ite_eq_right heq] at hparent'
    exact hchildMonotone
      (hclosed level parent hparent'
        child hchild hsubset)

/-- After recursive visits have cached every nonempty child type of
one representative prefix, insertion of its exact nonterminal parent
type preserves the full physical cache's successor closure. -/
theorem physicalKnownTypes_insert_parent_preserves_closed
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
    (pre : List (Fin d))
    (hlen : pre.length < n)
    (row : List (Fin d))
    (hrow : row.toFinset =
      prefixType support label pre)
    (hchildren : ∀ value : Fin d,
      (prefixType support label
        (pre ++ [value])).Nonempty →
      prefixType support label
        (pre ++ [value]) ∈
          physicalKnownTypes (n := n) cache
            ⟨pre.length + 1, by omega⟩) :
    IsSuccessorClosedTypeList support label
      (physicalKnownTypes
        ((insertPhysicalTypeProgram d).run
          ((pre.length, row), cache))) := by
  have hindex : pre.length < cache.length := by
    rw [hcache.1]
    omega
  apply physicalKnownTypes_insert_preserves_closed
    support label cache hclosed
      pre.length hindex row
  intro level heq child hchild hsubset
  have hchild' : child ∈
      levelTypes support label
        (pre.length + 1) := by
    simpa only [heq] using hchild
  have hsubset' : child ⊆
      prefixType support label pre := by
    simpa only [hrow] using hsubset
  have hknown :=
    parentType_successor_closed_of_children_known
      support label hpartition
      (physicalKnownTypes cache) pre hlen
      hchildren child hchild' hsubset'
  have hlevel : level.succ =
      (⟨pre.length + 1, by omega⟩ :
        Fin (n + 1)) := by
    apply Fin.ext
    simpa only [Fin.val_succ] using
      congrArg Nat.succ heq
  simpa only [hlevel] using hknown

/-- Inserting a terminal prefix type cannot introduce a new parent
at any level with successors, so successor closure is preserved. -/
theorem physicalKnownTypes_insert_terminal_preserves_closed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (row : List (Fin d)) :
    IsSuccessorClosedTypeList support label
      (physicalKnownTypes
        ((insertPhysicalTypeProgram d).run
          ((n, row), cache))) := by
  have hindex : n < cache.length := by
    rw [hcache.1]
    omega
  apply physicalKnownTypes_insert_preserves_closed
    support label cache hclosed n hindex row
  intro level heq
  exact False.elim (by omega)

end SymPlGH.Problem.CaiChen
