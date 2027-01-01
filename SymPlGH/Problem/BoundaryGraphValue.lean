module

public import PlanarHom.ColoredSeriesGadget

/-!
# Values at the exposed vertices of a labelled multigraph
-/

@[expose] public section

namespace SymPlGH

open PlanarHom
open scoped Classical

variable {I V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

/-- The tensor with the listed vertices pinned and one weight per private vertex. -/
noncomputable def boundaryGraphValue (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (weights : C → K) (boundary : I → C) : K :=
  ∑ colour : V → C, (∏ v, weights (colour v)) * ∏ e,
    W e (Sum.elim boundary colour (G.src e)) (Sum.elim boundary colour (G.dst e))

end SymPlGH
