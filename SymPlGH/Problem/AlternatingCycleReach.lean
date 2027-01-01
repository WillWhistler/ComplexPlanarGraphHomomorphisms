module

public import SymPlGH.Problem.AlternatingCycleGeometry
public import PlanarHom.ColoredGadgetReindex

/-!
# Propagating shore assignments along an alternating cycle

The two-terminal graph is connected when the conjugate bundle is
nonempty. Agreement with the declared shore can then be propagated
from the first terminal along the edges.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal

/-- A vertex property that agrees across every edge propagates
from the first terminal. -/
def ReachesFromLeft {I E : Type} (G : TwoTerminal I E) : Prop :=
  ∀ p : Bool ⊕ I → Prop, p (.inl false) →
    (∀ e, p (G.src e) ↔ p (G.dst e)) →
      ∀ v, p v

namespace ReachesFromLeft

variable {I J E D : Type} {G : TwoTerminal I E} {H : TwoTerminal J D}

/-- Reachability from the left terminal is preserved by parallel composition. -/
theorem parallel (g : ReachesFromLeft G) (h : ReachesFromLeft H) :
    ReachesFromLeft (G.parallel H) := by
  intro p base edge
  have left := g (p ∘ parallelLeft) base (fun e => edge (.inl e))
  have right := h (p ∘ parallelRight) base (fun e => edge (.inr e))
  rintro (b | v | v)
  · exact left (.inl b)
  · exact left (.inr v)
  · exact right (.inr v)

/-- Reachability from the left terminal is preserved by series composition. -/
theorem series (g : ReachesFromLeft G) (h : ReachesFromLeft H) :
    ReachesFromLeft (G.series H) := by
  intro p base edge
  have left := g (p ∘ seriesLeft) base (fun e => edge (.inl e))
  have right := h (p ∘ seriesRight) (left (.inl true)) (fun e => edge (.inr e))
  rintro (b | c | v | v)
  · cases b
    · exact base
    · exact right (.inl true)
  · cases c
    exact left (.inl true)
  · exact left (.inr v)
  · exact right (.inr v)

/-- A positive number of parallel edges is reachable from the left terminal. -/
theorem parallelEdges {n : ℕ} (positive : 0 < n) :
    ReachesFromLeft (TwoTerminal.parallelEdges n) := by
  intro p base edge
  rintro (b | a)
  · cases b
    · exact base
    · exact (edge ⟨0,positive⟩).mp base
  · exact a.elim

/-- Reindexing the internal vertices and edges preserves reachability from the left terminal. -/
theorem reindexInternal (g : ReachesFromLeft G) (v : I ≃ J) (e : E ≃ D) :
    ReachesFromLeft (G.reindexInternal v e) := by
  intro p base edge
  let f := Equiv.sumCongr (Equiv.refl Bool) v
  have all := g (p ∘ f) base (fun k => by
    simpa [TwoTerminal.reindexInternal, MultiGraph.reindex, f] using edge (e k))
  intro a
  simpa using all (f.symm a)

end ReachesFromLeft

namespace AlternatingPhasePath

end AlternatingPhasePath

end SymPlGH.TwoSorted
