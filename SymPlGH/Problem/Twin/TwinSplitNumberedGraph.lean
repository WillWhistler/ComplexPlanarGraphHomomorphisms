module

public import SymPlGH.Problem.Twin.TwinSplitExpandedPlane
public import SymPlGH.Statement.FiniteGraphCode

/-!
# Numbering the physical twin-splitting graph

Every vertex and edge occurrence of the plane expanded graph receives
a public graph-code number. The labelled value still remembers which
of the four physical tables belongs to each numbered edge. Producing
an ordinary fixed-palette oracle query additionally requires effective
availability of those tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- Renaming vertices and edge occurrences preserves the finite
assignment sum when each edge keeps its original table. -/
theorem labelledMultigraphValue_relabel
    {V V' E E' C K : Type}
    [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    [Fintype C] [DecidableEq V] [DecidableEq V']
    [CommSemiring K]
    (G : MultiGraph V E) (table : E → C → C → K)
    (vertices : V ≃ V') (edges : E ≃ E') :
    labelledMultigraphValue (G.relabel vertices edges)
        (fun edge => table (edges.symm edge)) =
      labelledMultigraphValue G table := by
  unfold labelledMultigraphValue
  symm
  apply Fintype.sum_equiv
    (Equiv.arrowCongr vertices (Equiv.refl C))
  intro σ
  apply Fintype.prod_equiv edges
  intro edge
  simp [MultiGraph.relabel, Equiv.arrowCongr,
    Function.comp_def]

/-- The numbered public graph code of the physical expansion. -/
def twinExpandedGraphCode {V E : Type}
    [Fintype V] [Fintype E] {G : MultiGraph V E}
    (package : TwinMomentPackage) (o : IncidencePathOrdering G) :
    GraphCode :=
  (twinExpandedGraph package o).finiteCode

/-- The public code is planar whenever the physical expansion is. -/
def twinExpandedPlaneInput {V E : Type}
    [Fintype V] [Fintype E] {G : MultiGraph V E}
    (package : TwinMomentPackage) (o : IncidencePathOrdering G)
    (hplane : (twinExpandedGraph package o).IsPlane) :
    PlaneGraphInput :=
  (twinExpandedGraph package o).finitePlaneInput hplane

/-- The expanded plane input has the twin expanded graph code. -/
@[simp] theorem twinExpandedPlaneInput_code {V E : Type}
    [Fintype V] [Fintype E] {G : MultiGraph V E}
    (package : TwinMomentPackage) (o : IncidencePathOrdering G)
    (hplane : (twinExpandedGraph package o).IsPlane) :
    (twinExpandedPlaneInput package o hplane).val =
      twinExpandedGraphCode package o := rfl

end SymPlGH.GHStatement
