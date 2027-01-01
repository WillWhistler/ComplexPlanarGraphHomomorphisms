module

public import SymPlGH.Problem.CompletedEntranceOriginalContacts
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# A source cap and its comparison read the same physical lane

The forward lane at an original vertex reaches the reversed
printed slot at that same half-edge's comparison disc. This
uses the actual endpoints of the retained fine strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D) (width : E × Bool → ℕ)

/-- The source end of an original half-edge uses exactly the
false side of its original two-arm midpoint incidence. -/
theorem original_source_half_label (v : V)
    (a : {d : Dart (E × Bool) // (G.subdivide.dartPair d).1 = Sum.inl v})
    (forward : a.val.2 = true) :
    a.val.1 = (a.val.1.1,false) := by
  obtain ⟨⟨⟨e,b⟩,s⟩,owner⟩ := a
  change s = true at forward
  subst s
  cases b
  · rfl
  · change Sum.inr e = Sum.inl v at owner
    cases owner

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
