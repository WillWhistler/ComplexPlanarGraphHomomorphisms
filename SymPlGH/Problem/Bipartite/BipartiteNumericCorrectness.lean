module

public import SymPlGH.Problem.Bipartite.BipartiteNumericCode

/-!
# Correctness of the physical bipartite graph compiler

Under a proper computed side assignment, the costed numeric record is
literally the typed plane graph constructed by canonical shore
numbering. This connects the bit machine to the proved value identity.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted

noncomputable section

private theorem bipartiteNumberEdge_eq_numbered
    (input : PlaneGraphInput)
    (hproper : IsProperSide input (bipartiteSide input))
    (edge : Fin input.val.edges.length) :
    bipartiteNumberEdge (bipartiteCompilerContext input)
      (input.val.edges.get edge) =
      (leftTagNumber (shoreTag input (bipartiteSide input)
          ((orientedGraph input (bipartiteSide input)).src edge)),
       rightTagNumber (shoreTag input (bipartiteSide input)
          ((orientedGraph input (bipartiteSide input)).dst edge))) := by
  let original := input.val.toGraph (Classical.choose input.property)
  have hfirst : (input.val.edges.get edge).1 = (original.src edge).val := rfl
  have hsecond : (input.val.edges.get edge).2 = (original.dst edge).val := rfl
  have hne := hproper edge
  change bipartiteSide input (original.src edge) ≠
    bipartiteSide input (original.dst edge) at hne
  cases hsrc : bipartiteSide input (original.src edge) with
  | false =>
      have hdst : bipartiteSide input (original.dst edge) = true := by
        cases h : bipartiteSide input (original.dst edge) <;>
          simp_all
      have horientSrc :
          (orientedGraph input (bipartiteSide input)).src edge =
          original.src edge := by
        simp [orientedGraph, edgeFlip,
          MultiGraph.reorient, hsrc, original]
      have horientDst :
          (orientedGraph input (bipartiteSide input)).dst edge =
          original.dst edge := by
        simp [orientedGraph, edgeFlip,
          MultiGraph.reorient, hsrc, original]
      rw [horientSrc, horientDst]
      have hl := bipartiteLeftRank_eq_tag input
        (original.src edge) hsrc
      have hr := bipartiteRightRank_eq_tag input
        (original.dst edge) hdst
      have hlookupOrig :
          PlanarHom.PlanarityParitySolver.lookup
            (bipartiteColoring input).2
            (original.src edge).val = false := by
        change bipartiteSide input (original.src edge) = false
        exact hsrc
      simp only [List.get_eq_getElem] at hfirst hsecond
      simp [bipartiteNumberEdge, bipartiteCompilerContext,
        hlookupOrig, hfirst, hsecond]
      exact ⟨hl, hr⟩
  | true =>
      have hdst : bipartiteSide input (original.dst edge) = false := by
        cases h : bipartiteSide input (original.dst edge) <;>
          simp_all
      have horientSrc :
          (orientedGraph input (bipartiteSide input)).src edge =
          original.dst edge := by
        simp [orientedGraph, edgeFlip,
          MultiGraph.reorient, hsrc, original]
      have horientDst :
          (orientedGraph input (bipartiteSide input)).dst edge =
          original.src edge := by
        simp [orientedGraph, edgeFlip,
          MultiGraph.reorient, hsrc, original]
      rw [horientSrc, horientDst]
      have hl := bipartiteLeftRank_eq_tag input
        (original.dst edge) hdst
      have hr := bipartiteRightRank_eq_tag input
        (original.src edge) hsrc
      have hlookupOrig :
          PlanarHom.PlanarityParitySolver.lookup
            (bipartiteColoring input).2
            (original.src edge).val = true := by
        change bipartiteSide input (original.src edge) = true
        exact hsrc
      simp only [List.get_eq_getElem] at hfirst hsecond
      simp [bipartiteNumberEdge, bipartiteCompilerContext,
        hlookupOrig, hfirst, hsecond]
      exact ⟨hl, hr⟩

/-- The physical numeric graph is the canonical numbered graph exactly,
including isolates and repeated edge occurrences. -/
theorem bipartiteNumericCode_eq_numberedCode
    (input : PlaneGraphInput)
    (hproper : IsProperSide input (bipartiteSide input)) :
    bipartiteNumericCode input =
      numberedCode input (bipartiteSide input) := by
  unfold bipartiteNumericCode numberedCode
  rw [SymPlGH.TwoSorted.GraphCode.mk.injEq]
  refine ⟨printedLeftCount_eq_shoreCount input,
    printedRightCount_eq_shoreCount input, ?_⟩
  unfold bipartiteNumberedEdges
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext edge
  exact bipartiteNumberEdge_eq_numbered input hproper edge

end
end SymPlGH.GHStatement
