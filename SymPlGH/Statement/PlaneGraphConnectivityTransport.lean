module

public import SymPlGH.Statement.ConnectedBipartiteSides
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Connectivity under edge orientation and graph relabeling

The undirected edge-step relation is invariant under reversing any
set of edge occurrences. Bijective vertex and edge renaming transports
its reflexive-transitive closure. These lemmas use the same multigraph
representation as the planar GH public input.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Reorienting any set of occurrences leaves the undirected
connectivity relation unchanged. -/
theorem MultiGraph.Preconnected.reorient
    {V E : Type} {G : MultiGraph V E}
    (hconnected : G.Preconnected) (flip : E → Bool) :
    (G.reorient flip).Preconnected := by
  intro u v
  have hstep : G.EdgeStep ≤ (G.reorient flip).EdgeStep := by
    intro a b hab
    obtain ⟨edge, heq⟩ := hab
    refine ⟨edge, ?_⟩
    cases hflip : flip edge <;>
      simp [MultiGraph.reorient, hflip] at * <;>
      tauto
  exact (Relation.ReflTransGen.mono hstep) u v (hconnected u v)

/-- Bijective vertex and edge relabeling preserves preconnectedness. -/
theorem MultiGraph.Preconnected.relabel
    {V V' E E' : Type} {G : MultiGraph V E}
    (hconnected : G.Preconnected)
    (vertices : V ≃ V') (edges : E ≃ E') :
    (G.relabel vertices edges).Preconnected := by
  intro u v
  have hstep : G.EdgeStep ≤
      (fun a b => (G.relabel vertices edges).EdgeStep
        (vertices a) (vertices b)) := by
    intro a b hab
    obtain ⟨edge, heq⟩ := hab
    refine ⟨edges edge, ?_⟩
    simpa [MultiGraph.relabel, MultiGraph.EdgeStep] using heq
  have h := (Relation.ReflTransGen.lift vertices hstep)
    (vertices.symm u) (vertices.symm v)
    (hconnected (vertices.symm u) (vertices.symm v))
  change Relation.ReflTransGen (G.relabel vertices edges).EdgeStep
    (vertices (vertices.symm u))
    (vertices (vertices.symm v)) at h
  simpa using h

/-- An edge-index equivalence with identical endpoints preserves
preconnectedness. -/
theorem MultiGraph.Preconnected.edgeEquiv
    {V E E' : Type} {G : MultiGraph V E}
    {H : MultiGraph V E'} (hconnected : G.Preconnected)
    (edges : E ≃ E')
    (hsrc : ∀ edge, H.src (edges edge) = G.src edge)
    (hdst : ∀ edge, H.dst (edges edge) = G.dst edge) :
    H.Preconnected := by
  intro u v
  have hstep : G.EdgeStep ≤ H.EdgeStep := by
    intro a b hab
    obtain ⟨edge, heq⟩ := hab
    refine ⟨edges edge, ?_⟩
    simpa [hsrc edge, hdst edge] using heq
  exact (Relation.ReflTransGen.mono hstep) u v (hconnected u v)

end PlanarCounting.Statement
