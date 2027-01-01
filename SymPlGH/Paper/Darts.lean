module

public import PlanarHom.PlanarityLRFacePermutation
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Darts of a multigraph

A dart is an edge with a direction; reversing a dart swaps its ordered endpoints.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization

/-- The tail of the reversed dart is the head of the dart. -/
theorem dartPair_reverse_fst {V E : Type*} {G : PlanarHom.MultiGraph V E} (a : Dart E) :
    (G.dartPair (reversePerm E a)).1 = (G.dartPair a).2 := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

end SymPlGH.Paper
