module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRowsReturn

/-!
# Adjacent prefix relation in an aligned type-search stack

An active child frame sits directly above its entered parent. The
alignment invariant records that the child prefix is precisely one
domain value longer than the parent's prefix. This relation connects
the child's cache level with the parent frame's returned-row level.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

/-- Adjacent aligned frames are an entered parent and one immediate
child prefix. -/
theorem alignedPhysicalTypeStack_adjacent_prefix
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (child :: parent :: rest)) :
    parent.1 = true ∧
      ∃ value : Fin d,
        child.2.1 = parent.2.1 ++
          [value] := by
  have hparent : IsAlignedPhysicalTypeFrame
      support label nextValues
        (some child.2.1) parent :=
    haligned.2.1
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedPhysicalTypeFrame,
          h] at hparent
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨_, activeValues, _,
    hactive, _, _⟩ := hparent
  obtain ⟨value, hprefix, _⟩ :=
    activePhysicalChild_some_value
      parent.2.1 child.2.1
      activeValues hactive
  exact ⟨hentered, value, hprefix⟩

/-- The child and parent cache levels agree under the one-value
prefix extension. -/
theorem alignedPhysicalTypeStack_adjacent_length
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (child :: parent :: rest)) :
    child.2.1.length =
      parent.2.1.length + 1 := by
  obtain ⟨_, value, hprefix⟩ :=
    alignedPhysicalTypeStack_adjacent_prefix
      support label nextValues
        child parent rest haligned
  rw [hprefix]
  simp

/-- Nonterminal finalization preserves cached membership of every
returned child row. The inserted row is present in the new cache,
and aligned adjacent prefixes identify its level with the parent's
next-coordinate level. -/
theorem physicalTypeStackFinalizeProgram_preserves_cachedRows
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: parent :: rest))
    (cache : List (List (List (Fin d))))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache
        (frame :: parent :: rest))
    (hindex : frame.2.1.length <
      cache.length) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (frame :: parent :: rest,
          cache)
    ArePhysicalReturnedRowsCached (n := n)
      result.2.2 result.2.1 := by
  let result :=
    (physicalTypeStackFinalizeProgram d).run
      (frame :: parent :: rest, cache)
  have hextend : ExtendsPhysicalTypeCache
      cache result.2.2 :=
    physicalTypeStackFinalizeProgram_extends_cache
      d frame (parent :: rest) cache
        hindex
  have hrowCached : result.1.toFinset ∈
      physicalKnownTypesAt result.2.2
        frame.2.1.length :=
    physicalTypeStackFinalizeProgram_row_cached
      d frame (parent :: rest) cache
        hindex
  obtain ⟨hparentEntered, _, _⟩ :=
    alignedPhysicalTypeStack_adjacent_prefix
      support label nextValues frame
        parent rest haligned
  have hlevel :=
    alignedPhysicalTypeStack_adjacent_length
      support label nextValues frame
        parent rest haligned
  have hrowCachedParent :
      result.1.toFinset ∈
        physicalKnownTypesAt result.2.2
          (parent.2.1.length + 1) := by
    rw [← hlevel]
    exact hrowCached
  have hstackEq : result.2.1 =
      (physicalTypeStackPopReturnProgram d).run
        (frame :: parent :: rest,
          result.1) := by
    simp [result,
      physicalTypeStackFinalizeProgram_run,
      physicalTypeStackPopReturnProgram_run]
  change ArePhysicalReturnedRowsCached
    result.2.2 result.2.1
  rw [hstackEq]
  exact physicalTypeStackPopReturnProgram_preserves_cachedRows
    cache result.2.2 hextend
      frame parent rest hcached
        hparentEntered result.1
          hrowCachedParent

end SymPlGH.Problem.CaiChen
