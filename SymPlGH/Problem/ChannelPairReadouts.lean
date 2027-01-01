module

public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.BoundaryGraphValue
public import SymPlGH.Core.AdjacentGramChoi
public import SymPlGH.Core.ChannelReadoutProjection

/-!
# Planar graph readouts of channel coefficients

A four-port tensor in cyclic order gives the matrix-unit
coefficients of a channel. Identifying the two pairs across the
cut gives the diagonal readout. Identifying the consecutive pairs
gives the trace readout in the single-sort case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Classical

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- The matrix-unit operator of the four-port word `(x,y,y',x')`. -/
def fourTerminalChoiOperator (G : MultiGraph (Fin 4 ⊕ V) E)
    (W : E → Matrix C C ℂ) (weights : C → ℂ) : Matrix (C × C) (C × C) ℂ :=
  adjacentChoiOperator (Matrix.of fun p q =>
    boundaryGraphValue G W weights ![p.1,p.2,q.2,q.1])

end SymPlGH
