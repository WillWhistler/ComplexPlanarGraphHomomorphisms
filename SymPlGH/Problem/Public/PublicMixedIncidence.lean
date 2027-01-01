module

public import SymPlGH.Problem.Public.PublicComputedRowsProgram
public import SymPlGH.Problem.Twin.TwinSplitPlanarOrdering
public import PlanarHom.RotationRowsTransport

/-!
# Public GH incidence and one-label mixed incidence

The public graph and its one-label mixed code keep the same vertices and
edge occurrences. This equivalence keeps both ends of a loop distinct.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

variable {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph W F}

/-- Relabeling an edge occurrence preserves its chosen endpoint. -/
theorem IncidenceEquiv.dartVertex_eq (i : IncidenceEquiv G H)
    (d : E × Bool) :
    H.dartVertex (i.darts d) = i.vertex (G.dartVertex d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [IncidenceEquiv.darts, dartVertex,
    i.src_eq, i.dst_eq]

/-- Transport an ordered list of both endpoint occurrences at every vertex
through an incidence equivalence. Port positions are unchanged. -/
def IncidenceOrdering.transport (o : G.IncidenceOrdering)
    (i : IncidenceEquiv G H) : H.IncidenceOrdering where
  degree w := o.degree (i.vertex.symm w)
  atVertex w := (o.atVertex (i.vertex.symm w)).trans {
    toFun := fun d => ⟨i.darts d.val, by
      rw [i.dartVertex_eq, d.property, i.vertex.apply_symm_apply]⟩
    invFun := fun d => ⟨i.darts.symm d.val, by
      have hd := i.symm.dartVertex_eq d.val
      change G.dartVertex (i.darts.symm d.val) =
        i.vertex.symm (H.dartVertex d.val) at hd
      exact hd.trans (congrArg i.vertex.symm d.property)⟩
    left_inv := by
      intro d
      apply Subtype.ext
      exact i.darts.symm_apply_apply d.val
    right_inv := by
      intro d
      apply Subtype.ext
      exact i.darts.apply_symm_apply d.val }

/-- Transporting an incidence ordering keeps degrees. -/
@[simp] theorem IncidenceOrdering.transport_degree
    (o : G.IncidenceOrdering) (i : IncidenceEquiv G H) (w : W) :
    (o.transport i).degree w = o.degree (i.vertex.symm w) := rfl

/-- Transporting an incidence ordering maps darts along the isomorphism. -/
@[simp] theorem IncidenceOrdering.transport_darts
    (o : G.IncidenceOrdering) (i : IncidenceEquiv G H)
    (w : W) (j : Fin ((o.transport i).degree w)) :
    (o.transport i).darts ⟨w, j⟩ =
      i.darts (o.darts ⟨i.vertex.symm w, j⟩) := rfl

end PlanarHom.MultiGraph

namespace PlanarCounting.Statement

/-- The public and PlanarHom graph codes have identical incidence maps. -/
def GraphCode.publicPlanarHomIncidenceEquiv (g : GraphCode) (h : g.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph (g.toGraph h))
      (g.toPlanarHomCode.toMultiGraph (g.to_planar_hom_valid h)) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  src_eq e := by rfl
  dst_eq e := by rfl

/-- The direct public incidence graph is the one-label mixed incidence graph,
with every edge occurrence and both loop ends preserved. -/
def GraphCode.publicMixedIncidenceEquiv (g : GraphCode) (h : g.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph (g.toGraph h))
      (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)) where
  vertex := Equiv.refl _
  edge := finCongr (by simp [GraphCode.toPlanarHomMixedCode])
  src_eq e := by
    apply Fin.ext
    change ((g.edges.map (fun ends => (ends.1, (ends.2, 0)))).get
      ((finCongr (by simp)) e)).1 =
        (g.edges.get e).1
    simp [List.get_eq_getElem]
  dst_eq e := by
    apply Fin.ext
    change ((g.edges.map (fun ends => (ends.1, (ends.2, 0)))).get
      ((finCongr (by simp)) e)).2.1 =
        (g.edges.get e).2
    simp [List.get_eq_getElem]

/-- The typed ordering emitted by the mixed-code machine, interpreted on
the public graph without changing any endpoint position. -/
def GraphCode.publicComputedOrdering (g : GraphCode) (h : g.Valid) :
    (toPlanarHomGraph (g.toGraph h)).IncidenceOrdering :=
  (PlanarHom.FisherContourOrder.ordering
    g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h)).transport
      (g.publicMixedIncidenceEquiv h).symm

/-- The degree of a vertex in the public computed ordering is its degree in the contour ordering of
    the mixed code. -/
@[simp] theorem GraphCode.publicComputedOrdering_degree
    (g : GraphCode) (h : g.Valid) (v : Fin g.vertices) :
    (g.publicComputedOrdering h).degree v =
      (PlanarHom.FisherContourOrder.ordering
        g.toPlanarHomMixedCode
        (g.toPlanarHomMixedCode_valid h)).degree v := by
  rfl

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The computed row order on the source-paid active input, expressed in the
nonempty path-row type required by twin splitting. -/
def publicComputedActivePathOrdering (input : PlaneGraphInput) :
    IncidencePathOrdering
      ((publicPrintedActivePlaneInputProgram.run input).val.toGraph
        (Classical.choose
          (publicPrintedActivePlaneInputProgram.run input).property)) :=
  incidencePathOrderingOfPlanarHom
    (publicPrintedActivePlaneInputProgram_noIsolates input)
    ((publicPrintedActivePlaneInputProgram.run input).val.publicComputedOrdering
      (Classical.choose
        (publicPrintedActivePlaneInputProgram.run input).property))

end SymPlGH.GHStatement
