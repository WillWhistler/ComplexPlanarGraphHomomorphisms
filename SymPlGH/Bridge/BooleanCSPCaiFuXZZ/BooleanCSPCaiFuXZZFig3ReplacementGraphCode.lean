module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFiniteGraphCode
public import PlanarHom.PlanarStretchDegree

/-!
# Ordinal edge-occurrence code of the literal XZZ query graph

This is the exact finite graph underlying each two-parameter XZZ
interpolation query. Its code preserves every tagged replacement edge
and its cover count. The planar promise uses separate host and capped
block certificates; a paid word printer remains a separate task.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity

variable {V E : Type} [DecidableEq (Dart E)]
    {G : MultiGraph V E}

/-- The graph code of the replaced graph. -/
noncomputable def xzzFig3ReplacementGraphCode [Fintype E]
    (R : RotationRows G) (s t : ℕ) : GraphCode :=
  xzzFiniteGraphCode (xzzFig3ReplacedGraph R s t)
    (Fintype.equivFin _) (Fintype.equivFin _)

/-- The replacement graph code is planar when the host is. -/
theorem xzzFig3ReplacementGraphCode_planarValid [Fintype E]
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar)
    (hcycle : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock s))
    (hcross : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock t)) :
    (xzzFig3ReplacementGraphCode R s t).PlanarValid :=
  xzzFiniteGraphCode_planarValid _ _ _
    (xzzFig3ReplacedGraph_planar_of_blocks R s t hhost hcycle hcross)

end SymPlGH.Bridge
