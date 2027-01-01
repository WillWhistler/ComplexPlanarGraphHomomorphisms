module

public import SymPlGH.Problem.Public.PublicComputedMap
public import SymPlGH.Problem.ComputedRotationVertexOrbits
public import SymPlGH.Source.Map.MapEvenVertexCheckerboard
public import PlanarHom.FisherIncidenceOrdering

/-!
Checkerboard potentials for public plane graphs: a computed map vertex orbit has the size of the
vertex degree, so an even-degree public plane graph has a checkerboard face potential.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly
open scoped Classical

noncomputable section

private def computedMapDartToVertexDart
    (g : MixedCode) : Fin (2 * g.edges.length) ≃
      PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length) :=
  (dartIndexEquiv g.edges.length).symm.trans
    (reversePerm (Fin g.edges.length))

private theorem computedMapDartToVertexDart_host
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (d : Fin (2 * g.edges.length)) :
    (g.toMultiGraph hg).dartVertex (computedMapDartToVertexDart g d) =
      computedRotationDartHost g hg d := by
  obtain ⟨⟨e, side⟩, rfl⟩ :=
    (dartIndexEquiv g.edges.length).surjective d
  cases side <;>
    simp [computedMapDartToVertexDart, computedRotationDartHost,
      PlanarHom.MultiGraph.dartVertex, PlanarHom.MultiGraph.dartPair,
      reversePerm]

/-- A computed map vertex orbit has exactly the original endpoint-incidence
multiplicity. A loop contributes two darts and parallel occurrences stay distinct. -/
theorem computedRotationMap_vertexOrbit_card_eq_degree
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (d : Fin (2 * g.edges.length)) :
    ((Finset.univ.filter
      (((computedRotationMap g hg).rotationPermutation
        (computedRotationMap_wellFormed g hg)).SameCycle d)).card) =
      (g.toMultiGraph hg).selectedDegree Finset.univ
        (computedRotationDartHost g hg d) := by
  classical
  let : DecidableEq (Fin g.vertices) := instDecidableEqFin g.vertices
  let port := computedMapDartToVertexDart g
  let host := computedRotationDartHost g hg d
  have hpred (e : Fin (2 * g.edges.length)) :
      ((computedRotationMap g hg).rotationPermutation
        (computedRotationMap_wellFormed g hg)).SameCycle d e ↔
      (g.toMultiGraph hg).dartVertex (port e) = host := by
    rw [computedRotationMap_rotation_sameCycle_iff_host_eq]
    rw [computedMapDartToVertexDart_host]
    exact eq_comm
  have hcard :
      ((Finset.univ.filter
        (((computedRotationMap g hg).rotationPermutation
          (computedRotationMap_wellFormed g hg)).SameCycle d)).card) =
        Fintype.card ((g.toMultiGraph hg).VertexDarts host) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv port hpred)
  have hdegree : Fintype.card ((g.toMultiGraph hg).VertexDarts host) =
      (g.toMultiGraph hg).selectedDegree Finset.univ host := by
    simpa only [Fintype.card_subtype] using
      ((g.toMultiGraph hg).degree_eq_dartCard host).symm
  exact hcard.trans hdegree

end
end SymPlGH.Medial

namespace PlanarCounting.Statement

open SymPlGH.Source
open PlanarHom.Complexity
open SymPlGH.Medial
open scoped Classical

noncomputable section

/-- An even-degree public plane graph gives an actual checkerboard potential
on its computed map. No checkerboard bit or embedding is part of the input. -/
theorem GraphCode.computedMap_exists_checkerboard
    (g : GraphCode) (h : g.Valid)
    (hplane : (g.toGraph h).IsPlane) (heven : SymPlGH.GHStatement.GraphCode.EvenDegree g h) :
    let hmap := g.computedMap_isPlanar h hplane
    ∃ checker : Fin (g.computedMap h).dartCount → ZMod 2,
      checker ∈ (g.computedMap h).modTwoFaceSubmodule hmap.1 ∧
        (g.computedMap h).modTwoDelta checker = 1 := by
  let hmap := g.computedMap_isPlanar h hplane
  have horbit : ∀ d : Fin (2 * g.toPlanarHomMixedCode.edges.length),
      Even ((Finset.univ.filter
        (((g.computedMap h).rotationPermutation hmap.1).SameCycle d)).card) := by
    intro d
    have hd : Even ((g.toGraph h).degree
        (computedRotationDartHost g.toPlanarHomMixedCode
          (g.toPlanarHomMixedCode_valid h) d)) :=
      heven _
    have hdegree := g.degree_eq_computedMixedSelectedDegree h
      (computedRotationDartHost g.toPlanarHomMixedCode
        (g.toPlanarHomMixedCode_valid h) d)
    rw [hdegree] at hd
    have hcard := computedRotationMap_vertexOrbit_card_eq_degree
      g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h) d
    exact hcard ▸ hd
  apply (g.computedMap h).exists_checkerboard_of_even_vertex_orbits hmap
  intro d
  convert horbit d using 1
  apply congrArg Finset.card
  ext e
  simp

end
end PlanarCounting.Statement
