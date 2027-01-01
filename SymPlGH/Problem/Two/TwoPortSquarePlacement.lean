module

public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch

/-!
# Put a two-port source on the bottom of a unit square

The two original output vertices use the prescribed direction on
the bottom side. Every private site and every open edge is strictly
inside. The rectangle can then follow a thin measured collar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedPortDrawing

open PlanarHom MultiGraph SymPlGH.PlaneDrawing Kasteleyn Set Metric unitInterval

private def squareChart : Plane ≃ₜ Plane :=
  let L := (Homeomorph.mulLeft₀ (1/2 : ℝ) (by norm_num)).trans (Homeomorph.addRight (1/2))
  L.prodCongr L

variable {V E : Type} {G : MultiGraph V E} {ports : Fin 2 ↪ V} (D : OrderedPortDrawing G ports)

end SymPlGH.OrderedPortDrawing
