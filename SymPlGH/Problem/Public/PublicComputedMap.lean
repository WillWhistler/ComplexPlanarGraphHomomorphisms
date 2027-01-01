module

public import SymPlGH.Problem.ComputedRotationComponents
public import SymPlGH.Problem.ComputedRotationEdgeEquiv
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import SymPlGH.Problem.EvenDegreeMachine

/-!
The computed map of a valid public edge-occurrence graph code, its dart and edge counts, and its
componentwise planarity.
-/

@[expose] public section

namespace PlanarCounting.Statement

open SymPlGH.Source
open PlanarHom.Complexity
open SymPlGH.Medial
open scoped Classical

noncomputable section

/-- The computed map of the public edge-occurrence code. Its dart carrier
has two ports per physical input edge; empty and disconnected graphs are allowed. -/
def GraphCode.computedMap (g : PlanarCounting.Statement.GraphCode) (h : g.Valid) : MapCode :=
  computedRotationMap g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h)

/-- The computed map of a valid graph code has two darts per edge. -/
@[simp] theorem GraphCode.computedMap_dartCount
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid) :
    (g.computedMap h).dartCount = 2 * g.edges.length := by
  simp [GraphCode.computedMap, GraphCode.toPlanarHomMixedCode]

/-- The computed map has one edge per graph edge. -/
@[simp] theorem GraphCode.computedMap_edgeCount
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid) :
    (g.computedMap h).edgeCount = g.edges.length := by
  simp [GraphCode.computedMap, computedRotationMap_edgeCount_eq,
    GraphCode.toPlanarHomMixedCode]

/-- Public planar graph inputs give componentwise planar computed maps,
including isolated vertices, loops and parallel edge occurrences. -/
theorem GraphCode.computedMap_isPlanar
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid)
    (hplane : (g.toGraph h).IsPlane) : (g.computedMap h).IsPlanar := by
  exact computedRotationMap_isPlanar g.toPlanarHomMixedCode
    ((g.toPlanarHomMixedCode_planarValid_iff h).mpr hplane)

/-- Physical map edge orbits retain the original occurrence indices. -/
noncomputable def GraphCode.computedMapEdgeEquiv
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid) :
    SourceEdge (g.computedMap h)
      (computedRotationMap_wellFormed g.toPlanarHomMixedCode
        (g.toPlanarHomMixedCode_valid h)) ≃ Fin g.edges.length :=
  (computedRotationSourceEdgeEquiv g.toPlanarHomMixedCode
    (g.toPlanarHomMixedCode_valid h)).trans
    (finCongr (by simp [GraphCode.toPlanarHomMixedCode]))


/-- The public degree, including both incidences of a loop, is the degree
used by the computed rotation's mixed-code source. -/
theorem GraphCode.degree_eq_computedMixedSelectedDegree
    (g : GraphCode) (h : g.Valid) (v : Fin g.vertices) :
    (g.toGraph h).degree v =
      (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)).selectedDegree Finset.univ v := by
  let vm : Fin g.toPlanarHomMixedCode.vertices :=
    ⟨v.val, by exact v.isLt⟩
  have hdeg := PlanarHom.GraphDegreeMachines.degree_toMultiGraph
    g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h) vm
  have hselected :
      (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)).degree vm =
      (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)).selectedDegree Finset.univ vm := by
    classical
    simp [PlanarHom.MultiGraph.degree, PlanarHom.MultiGraph.selectedDegree,
      Finset.card_filter, Finset.sum_add_distrib]
  calc
    (g.toGraph h).degree v =
        PlanarHom.GraphDegreeMachines.degree g.toPlanarHomMixedCode v.val :=
      SymPlGH.GHStatement.GraphCode.degree_eq_mixedDegree g h v
    _ = (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)).degree vm := hdeg
    _ = (g.toPlanarHomMixedCode.toMultiGraph
        (g.toPlanarHomMixedCode_valid h)).selectedDegree Finset.univ v := by
      simpa [vm, GraphCode.toPlanarHomMixedCode] using hselected

end
end PlanarCounting.Statement
