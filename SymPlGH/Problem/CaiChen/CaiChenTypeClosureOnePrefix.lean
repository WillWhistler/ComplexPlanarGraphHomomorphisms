module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheCompleteness

/-!
# Closing one Cai–Chen parent type from one representative prefix

Type Partition says two prefix types of the same length are equal or
disjoint. Therefore every genuine next-level type contained in the type
of one supported parent prefix is equal to the type of some immediate
child of that particular prefix. This is the semantic fact that makes
the recursive cache's successor-closure invariant compatible with
discovering only one representative prefix of each parent type.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Every next-level type below a parent type occurs as the type of an
immediate child of the chosen parent prefix. The result uses Type
Partition, not merely monotonicity of prefix types. -/
theorem childType_eq_child_of_parent_subset
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (pre : List (Fin d))
    (hlen : pre.length < n)
    (child : Finset (Fin d))
    (hchild : child ∈
      levelTypes support label (pre.length + 1))
    (hsubset : child ⊆
      prefixType support label pre) :
    ∃ value : Fin d,
      child = prefixType support label
        (pre ++ [value]) := by
  classical
  obtain ⟨classId, hclass⟩ :=
    (Finset.mem_filter.mp hchild).2
  have hparent : classId ∈
      prefixType support label pre :=
    hsubset hclass
  rw [prefixType_eq_childUnion
    support label pre hlen] at hparent
  obtain ⟨value, _, hnext⟩ :=
    Finset.mem_biUnion.mp hparent
  obtain ⟨childPre, hchildLength,
      hchildType⟩ :=
    levelTypes_member_has_prefix
      support label (pre.length + 1)
      child hchild
  refine ⟨value, ?_⟩
  rw [hchildType]
  apply prefixType_eq_of_shared_label
    support label hpartition childPre
      (pre ++ [value])
  · simpa using hchildLength
  · rw [← hchildType]
    exact hclass
  · exact hnext

/-- If all nonempty immediate children of one representative prefix
have been cached, every genuine next-level type contained in that
parent type is cached. This is the local successor-closure obligation
for inserting the parent type after recursive child returns. -/
theorem parentType_successor_closed_of_children_known
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (known : Fin (n + 1) →
      Finset (Finset (Fin d)))
    (pre : List (Fin d))
    (hlen : pre.length < n)
    (hchildren : ∀ value : Fin d,
      (prefixType support label
        (pre ++ [value])).Nonempty →
      prefixType support label
        (pre ++ [value]) ∈
          known ⟨pre.length + 1, by omega⟩) :
    ∀ child ∈
      levelTypes support label (pre.length + 1),
      child ⊆ prefixType support label pre →
        child ∈ known
          ⟨pre.length + 1, by omega⟩ := by
  intro child hchild hsubset
  obtain ⟨value, hvalue⟩ :=
    childType_eq_child_of_parent_subset
      support label hpartition pre hlen
        child hchild hsubset
  have hnonempty :
      (prefixType support label
        (pre ++ [value])).Nonempty := by
    rw [← hvalue]
    exact (Finset.mem_filter.mp hchild).2
  rw [hvalue]
  exact hchildren value hnonempty

end SymPlGH.Problem.CaiChen
