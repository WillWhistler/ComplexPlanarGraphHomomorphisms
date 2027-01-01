module

public import PlanarHom.PlanarTransport
public import PlanarHom.PottsRandomCluster

/-!
# Connectivity through an incidence equivalence

An incidence equivalence between two multigraphs (bijections of vertices and edges preserving
both ends) carries connectivity from one to the other.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

/-- A multigraph incidence-equivalent to a connected one is connected. -/
theorem connected_of_incidenceEquiv {V E W F : Type} [Fintype E] [Fintype F]
    {G : PlanarHom.MultiGraph V E}
    {H : PlanarHom.MultiGraph W F} (i : PlanarHom.MultiGraph.IncidenceEquiv G H)
    (h : ∀ u v, G.componentSetoid Finset.univ u v) : ∀ u v, H.componentSetoid Finset.univ u v := by
  intro u v
  have key : ∀ a b, G.componentSetoid Finset.univ a b →
      H.componentSetoid Finset.univ (i.vertex a) (i.vertex b) := by
    intro a b hab
    induction hab with
    | rel a b step =>
      obtain ⟨e, -, hs, hd⟩ := step
      exact Relation.EqvGen.rel _ _ ⟨i.edge e, Finset.mem_univ _, by rw [i.src_eq, hs],
        by rw [i.dst_eq, hd]⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  simpa using key _ _ (h (i.vertex.symm u) (i.vertex.symm v))

end SymPlGH.Paper.Witnesses
