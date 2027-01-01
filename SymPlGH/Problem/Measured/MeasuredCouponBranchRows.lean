module

public import SymPlGH.Problem.Original.OriginalBranchSuccessor
public import SymPlGH.Problem.ReversedRibbonBranch

/-!
# Read a branch from the measured coupon circle at its incoming mate

The strip and head plate determine the same complementary arc
as the actual branch. Its endpoints determine which of the two
original directed rows is read at the head.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlanarityLRRealization

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {T : E → Set Plane}
  (plate : ∀ v, ExactDrawingVertexDisk D v (U v))
  (strip : ∀ e, ExactDrawingEdgeStrip plate e (T e))

/-- A branch cannot return to the same site. Its named tail cap
would be interior to the branch disk. -/
theorem OriginalRibbonBranch.nonloop {a : Dart E} {word : List (Dart E)}
    (B : OriginalRibbonBranch plate strip a word) :
    G.src a.1 ≠ G.dst a.1 := by
  intro loop
  have same : (G.dartPair a).1 = (G.dartPair a).2 := by
    obtain ⟨e,s⟩ := a
    cases s
    · exact loop.symm
    · exact loop
  have inside := (strip a.1).capArc_mem_interior_vertex_strip a.2 half half_inside
  have outside := B.rim.symm.subset (Or.inr (mem_range_self (f := (strip a.1).capArc a.2) half))
  apply outside.2
  rw [B.region,union_comm,← same]
  exact inside

variable [Finite E]

end PlanarHom.MultiGraph.PlaneDrawing
