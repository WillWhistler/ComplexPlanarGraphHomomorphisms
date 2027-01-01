module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAlignmentReturn

/-!
# Cached returned child rows in the physical discovery stack

Each returned child type row must already have been found in the
physical cache at the next prefix level. Combined with the alignment
invariant and the pinned scanner's coverage theorem, this proves the
child-cache premise needed when the current nonterminal frame is
finalized. Cache hits and insertions will establish the row premise
for each individual return.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Semantic type sets in a physical cache at a natural index,
defaulting to the empty level beyond its end. -/
noncomputable def physicalKnownTypesAt
    {d : ℕ}
    (cache : List (List (List (Fin d))))
    (index : ℕ) :
    Finset (Finset (Fin d)) := by
  classical
  exact ((cache[index]?.getD []).map
    List.toFinset).toFinset

/-- Every entered frame has a nonterminal prefix and every returned
child row is already represented in the physical cache at the child
level. Unentered frames contain no returned rows by alignment. -/
def ArePhysicalReturnedRowsCached
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  ∀ frame ∈ stack,
    frame.1 = true →
      frame.2.1.length < n ∧
      ∀ row ∈ frame.2.2.2,
        row.toFinset ∈
          physicalKnownTypesAt cache
            (frame.2.1.length + 1)

/-- A finished top frame has every genuine immediate child type in
the physical cache. The scanner coverage and stack alignment are
explicit premises; no recursive computation is hidden here. -/
theorem alignedPhysicalTypeStack_final_children_cached
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: rest))
    (cache : List (List (List (Fin d))))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈ nextValues frame.2.1) :
    frame.2.1.length < n ∧
      ∀ value : Fin d,
        (prefixType support label
          (frame.2.1 ++ [value])).Nonempty →
        prefixType support label
          (frame.2.1 ++ [value]) ∈
            physicalKnownTypesAt cache
              (frame.2.1.length + 1) := by
  have hframeCached :=
    hcached frame (by simp) hentered
  refine ⟨hframeCached.1, ?_⟩
  have hframeAligned :
      IsAlignedPhysicalTypeFrame
        support label nextValues none
          frame := haligned.1
  exact alignedPhysicalTypeFrame_final_children_cached
    support label nextValues frame
      hentered hpending hframeAligned
      (physicalKnownTypesAt cache
        (frame.2.1.length + 1))
      hframeCached.2 hscanner

end SymPlGH.Problem.CaiChen
