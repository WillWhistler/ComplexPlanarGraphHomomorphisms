module

public import SymPlGH.Problem.Twin.TwinSplitExpandedGraph
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.FisherPathCorePlanarity
/-!
# Drawing-derived incidence rows for twin splitting

The Fisher path-core construction supplies an incidence order from an
actual plane drawing. For a graph without isolated vertices, every
Fisher row is nonempty. Subtracting one from its length gives exactly
the row type used by the twin-splitting vertex paths, with the same
edge-end order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- Every Fisher row is nonempty when every old vertex has an edge end. -/
theorem planarHomIncidence_degree_pos {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering)
    (v : V) : 0 < o.degree v := by
  obtain ⟨d, hd⟩ := hinc v
  have hph : (toPlanarHomGraph G).dartVertex d = v := by
    simpa only [PlanarHom.MultiGraph.dartVertex,
      toPlanarHomGraph, endVertex] using hd
  let i := (o.atVertex v).symm ⟨d, hph⟩
  have hi := i.isLt
  omega

/-- The nonempty row length expressed as a successor. -/
theorem planarHomIncidence_tail_add_one {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering)
    (v : V) : o.degree v - 1 + 1 = o.degree v := by
  have hp := planarHomIncidence_degree_pos hinc o v
  omega

/-- Convert a Fisher incidence order to the nonempty row order used
by the physical twin-splitting graph. The underlying endpoint order is
unchanged. -/
def incidencePathOrderingOfPlanarHom {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering) :
    IncidencePathOrdering G where
  tailLength v := o.degree v - 1
  darts :=
    (Equiv.sigmaCongrRight (fun v =>
      finCongr (planarHomIncidence_tail_add_one hinc o v))).trans
      o.darts
  darts_vertex q := by
    have h := o.darts_vertex
      ((Equiv.sigmaCongrRight (fun v =>
        finCongr (planarHomIncidence_tail_add_one hinc o v))) q)
    simpa only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      PlanarHom.MultiGraph.dartVertex, toPlanarHomGraph, endVertex]
      using h

/-- The converted row enumerates the same dart occurrence in the
same position as the Fisher row. -/
theorem incidencePathOrderingOfPlanarHom_darts {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering)
    (v : V) (i : Fin (o.degree v - 1 + 1)) :
    (incidencePathOrderingOfPlanarHom hinc o).darts ⟨v, i⟩ =
      o.darts ⟨v,
        finCongr (planarHomIncidence_tail_add_one hinc o v) i⟩ := by
  rfl

/-- The two edge families before attaching the private vertices of
each moment package. Its vertices are the original edge ends. -/
def twinBaseGraph {V E : Type} {G : MultiGraph V E}
    (o : IncidencePathOrdering G) :
    MultiGraph (E × Bool) (E ⊕ (Σ v : V, Fin (o.tailLength v))) where
  src
    | .inl e => (e, false)
    | .inr ⟨v, i⟩ => o.darts ⟨v, i.castSucc⟩
  dst
    | .inl e => (e, true)
    | .inr ⟨v, i⟩ => o.darts ⟨v, i.succ⟩

end SymPlGH.GHStatement
