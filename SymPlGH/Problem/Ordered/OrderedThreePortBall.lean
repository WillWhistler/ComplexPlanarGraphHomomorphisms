module

public import SymPlGH.Problem.Ordered.OrderedCirclePlacement
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import PlanarHom.PlanarTrimmedSquarePort
public import PlanarHom.FiniteCirclePointGap
public import PlanarHom.FisherTrianglePermutation

/-!
# Place an ordered three-port graph at named disk ports

With three ports, any numbering of the measured circle is
obtained by a cut change and possibly reflection. Exact
placement therefore requires only distinct named ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedBoundaryDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry PlanarHom.Fisher
open PlanarHom.DiskSquareMap unitInterval
open scoped Classical

variable {V E : Type} {G : MultiGraph (Fin 3 ⊕ V) E}

private def portReindex (G : MultiGraph (Fin 3 ⊕ V) E) (p : Equiv.Perm (Fin 3)) :=
  G.reindex (p.sumCongr (Equiv.refl V)) (Equiv.refl E)

private def reflectedDrawing (D : OrderedBoundaryDrawing G) :
    OrderedBoundaryDrawing (portReindex G Fin.revPerm) := by
  let index := (Fin.revPerm (n := 3)).sumCongr (Equiv.refl V)
  let drawing := D.drawing.transport (G.reindexEquiv index (Equiv.refl E))
  let reflected := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing drawing
    RootHalfPlaneDrawing.reflect RootHalfPlaneDrawing.reflect_injective
  refine ⟨reflected,?_,?_,D.privateVertices,D.privateCurves⟩
  · intro i
    exact D.boundaryAxis i.rev
  · intro i j lt
    change -(D.drawing.point (.inl i.rev)).1 < -(D.drawing.point (.inl j.rev)).1
    exact neg_lt_neg (D.boundaryOrder (Fin.rev_lt_rev.mpr lt))

end SymPlGH.OrderedBoundaryDrawing
