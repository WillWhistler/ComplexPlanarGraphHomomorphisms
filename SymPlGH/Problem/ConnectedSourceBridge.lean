module

public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.GraphComponentConnectivity

/-!
# Public and PlanarHom connectedness for one-label graphs

The public multigraph counts every edge occurrence, including loops.
PlanarHom's simple support discards loops but has the same paths between
vertices. A connected nonempty public input therefore satisfies the
source connectedness promise used by support-block restriction.
-/

@[expose] public section

namespace PlanarCounting.Statement

private theorem GraphCode.edgeStep_sourceReachable
    (g : GraphCode) (hvalid : g.Valid)
    {u v : Fin g.vertices}
    (hstep : (g.toGraph hvalid).EdgeStep u v) :
    (PlanarHom.GraphComponentCode.support
      g.toPlanarHomMixedCode).Reachable u v := by
  obtain ⟨edge, hends⟩ := hstep
  by_cases heq : u = v
  · subst v
    exact SimpleGraph.Reachable.refl u
  · apply SimpleGraph.Adj.reachable
    change PlanarHom.GraphComponentCode.Adjacent
      g.toPlanarHomMixedCode.edges u.val v.val
    refine ⟨fun huv => heq (Fin.ext huv), ?_⟩
    refine ⟨((g.edges.get edge).1,
      ((g.edges.get edge).2, 0)), ?_, ?_⟩
    · change ((g.edges.get edge).1,
        ((g.edges.get edge).2, 0)) ∈
          g.edges.map (fun ends =>
            (ends.1, (ends.2, 0)))
      exact List.mem_map.mpr
        ⟨g.edges.get edge, List.get_mem _ _, rfl⟩
    · rcases hends with hforward | hbackward
      · left
        exact ⟨by simpa [GraphCode.toGraph] using
          congrArg Fin.val hforward.1,
          by simpa [GraphCode.toGraph] using
            congrArg Fin.val hforward.2⟩
      · right
        exact ⟨by simpa [GraphCode.toGraph] using
          congrArg Fin.val hbackward.1,
          by simpa [GraphCode.toGraph] using
            congrArg Fin.val hbackward.2⟩

/-- Public path connectivity entails preconnectedness of the source
loopless support on exactly the same finite vertex set. -/
theorem GraphCode.sourceSupport_preconnected
    (g : GraphCode) (hvalid : g.Valid)
    (hconnected : (g.toGraph hvalid).Preconnected) :
    (PlanarHom.GraphComponentCode.support
      g.toPlanarHomMixedCode).Preconnected := by
  intro u v
  have hpath := hconnected u v
  induction hpath with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c hpath hstep ih =>
      exact ih.trans (g.edgeStep_sourceReachable hvalid hstep)

/-- A nonempty connected public graph is connected in the exact source
sense required by the support-block evaluator. -/
theorem GraphCode.sourceSupport_connected
    (g : GraphCode) (hvalid : g.Valid)
    (hconnected : (g.toGraph hvalid).Preconnected)
    (hvertices : 0 < g.vertices) :
    (PlanarHom.GraphComponentCode.support
      g.toPlanarHomMixedCode).Connected := by
  exact {
    preconnected := g.sourceSupport_preconnected hvalid hconnected
    nonempty := ⟨⟨0, hvertices⟩⟩
  }

end PlanarCounting.Statement
