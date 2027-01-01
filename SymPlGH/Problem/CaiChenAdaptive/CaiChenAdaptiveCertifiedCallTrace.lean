module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactMissFromFrame
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheQuery
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalCallTreeBound
/-!
# Certified adaptive cache control traces

A call trace records cache states as the recursive type search
visits children and inserts a completed parent row. The constructors
enforce cache threading, at most `d` children for a miss, and one
physical insertion after those children. Thus a certified trace
supplies the call-tree shape and the insertion count needed for the
fixed-domain budget. The certified trace is a hypothesis; no uniform
TM2 scheduler producing it is constructed here.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CacheState (d : ℕ) :=
  List (List (List (Fin d)))

mutual

/-- One call, with its exact entry and exit cache states. A hit
preserves the cache; a miss inserts at its own return, after any
child calls have finished. -/
inductive PhysicalAdaptiveCallTrace (d : ℕ) :
    PhysicalTypeCallTree d →
    CacheState d → CacheState d → Prop
  | hit (cache : CacheState d) :
      PhysicalAdaptiveCallTrace d .hit cache cache
  | terminalMiss (cache : CacheState d)
      (index : ℕ) (row : List (Fin d))
      (hindex : index < cache.length) :
      PhysicalAdaptiveCallTrace d .terminalMiss
        cache ((insertPhysicalTypeProgram d).run
          ((index, row), cache))
  | branchMiss {children : List (PhysicalTypeCallTree d)}
      {before middle : CacheState d}
      (hlen : children.length ≤ d)
      (hruns : PhysicalAdaptiveChildTrace d
        children before middle)
      (index : ℕ) (row : List (Fin d))
      (hindex : index < middle.length) :
      PhysicalAdaptiveCallTrace d
        (.branchMiss children) before
        ((insertPhysicalTypeProgram d).run
          ((index, row), middle))

/-- Child calls execute sequentially, carrying the exit cache of
each child into the next child's entry. -/
inductive PhysicalAdaptiveChildTrace (d : ℕ) :
    List (PhysicalTypeCallTree d) →
    CacheState d → CacheState d → Prop
  | nil (cache : CacheState d) :
      PhysicalAdaptiveChildTrace d [] cache cache
  | cons {child : PhysicalTypeCallTree d}
      {children : List (PhysicalTypeCallTree d)}
      {before middle after : CacheState d}
      (head : PhysicalAdaptiveCallTrace d
        child before middle)
      (tail : PhysicalAdaptiveChildTrace d
        children middle after) :
      PhysicalAdaptiveChildTrace d
        (child :: children) before after

end

/-- The call-tree fanout bound follows from the trace's branch
constructor, including every recursive child. -/
theorem PhysicalAdaptiveCallTrace.bounded
    {d : ℕ} {tree : PhysicalTypeCallTree d}
    {before after : CacheState d}
    (trace : PhysicalAdaptiveCallTrace d
      tree before after) :
    tree.Bounded := by
  exact PhysicalAdaptiveCallTrace.rec
    (motive_1 := fun tree _ _ _ => tree.Bounded)
    (motive_2 := fun trees _ _ _ =>
      ∀ child ∈ trees, child.Bounded)
    (by intro cache; simp [PhysicalTypeCallTree.Bounded])
    (by intro cache index row hindex
        simp [PhysicalTypeCallTree.Bounded])
    (by
      intro children before middle hlen hruns
        index row hindex ih
      simp only [PhysicalTypeCallTree.Bounded]
      exact ⟨hlen, ih⟩)
    (by intro cache child hmem; simp at hmem)
    (by
      intro first rest before middle after head tail
        ihHead ihTail child hmem
      rcases List.mem_cons.mp hmem with
        rfl | htail
      · exact ihHead
      · exact ihTail child htail)
    trace

end SymPlGH.Problem.CaiChen
