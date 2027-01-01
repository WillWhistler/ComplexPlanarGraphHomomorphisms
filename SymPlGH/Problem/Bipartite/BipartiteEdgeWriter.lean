module

public import SymPlGH.Problem.Bipartite.BipartiteCompilerContext
public import PlanarHom.ConditionalMachines
public import PlanarHom.ListContextMachines

/-!
# Costed edge pass for the bipartite typed graph compiler

For each original edge occurrence, inspect the colour of its first
endpoint. Orient it from false to true, then replace each endpoint by
its first index in the corresponding increasing shore list.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BipartiteRankTwoTractability
open PlanarHom.PlanarityParitySolver

noncomputable section

abbrev BipartiteEdgeWriter.N := BitEncoding.nat
open BipartiteEdgeWriter
abbrev Edge_bipartiteEdgeWriter := N.prod N
abbrev BipartiteEdgeWriter.CompilerContext :=
  assignmentCode.prod (N.list.prod N.list)

/-- The endpoint pair produced by one edge pass. The public proper-side
promise ensures the other endpoint is on the opposite shore. -/
def bipartiteNumberEdge
    (context : PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ))
    (edge : ℕ × ℕ) : ℕ × ℕ :=
  if lookup context.1 edge.1 then
    (context.2.1.idxOf edge.2, context.2.2.idxOf edge.1)
  else
    (context.2.1.idxOf edge.1, context.2.2.idxOf edge.2)

/-- One endpoint rewrite has a standard polynomial-time bit program
in the framed product encoding. -/
theorem bipartiteNumberEdge_fp :
    FP (CompilerContext.prod Edge_bipartiteEdgeWriter) Edge_bipartiteEdgeWriter
      (fun pair => bipartiteNumberEdge pair.1 pair.2) := by
  let source := CompilerContext.prod Edge_bipartiteEdgeWriter
  let context : FP source CompilerContext Prod.fst :=
    fp_fst CompilerContext Edge_bipartiteEdgeWriter
  let edge : FP source Edge_bipartiteEdgeWriter Prod.snd :=
    fp_snd CompilerContext Edge_bipartiteEdgeWriter
  let assignment : FP source assignmentCode
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.1) :=
    context.comp (fp_fst assignmentCode (N.list.prod N.list))
  let shoreLists : FP source (N.list.prod N.list)
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2) :=
    context.comp (fp_snd assignmentCode (N.list.prod N.list))
  let leftList : FP source N.list
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.1) :=
    shoreLists.comp (fp_fst N.list N.list)
  let rightList : FP source N.list
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.2) :=
    shoreLists.comp (fp_snd N.list N.list)
  let first : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.2.1) :=
    edge.comp (fp_fst N N)
  let second : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.2.2) :=
    edge.comp (fp_snd N N)
  let firstSide : FP source BitEncoding.bool
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        lookup pair.1.1 pair.2.1) :=
    (first.pair assignment).comp fp_lookup
  let leftFirst : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.1.idxOf pair.2.1) :=
    (first.pair leftList).comp PlanarHom.GraphComponentMachines.fp_index
  let leftSecond : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.1.idxOf pair.2.2) :=
    (second.pair leftList).comp PlanarHom.GraphComponentMachines.fp_index
  let rightFirst : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.2.idxOf pair.2.1) :=
    (first.pair rightList).comp PlanarHom.GraphComponentMachines.fp_index
  let rightSecond : FP source N
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        pair.1.2.2.idxOf pair.2.2) :=
    (second.pair rightList).comp PlanarHom.GraphComponentMachines.fp_index
  exact (firstSide.pair
    ((leftSecond.pair rightFirst).pair
      (leftFirst.pair rightSecond))).comp
    (PlanarHom.ConditionalMachines.fp_select Edge_bipartiteEdgeWriter)

/-- Every public edge occurrence receives one numeric typed edge. -/
def bipartiteNumberedEdges (input : PlaneGraphInput) :
    List (ℕ × ℕ) :=
  input.val.edges.map
    (bipartiteNumberEdge (bipartiteCompilerContext input))

/-- The numbered edges are computable in polynomial time. -/
theorem bipartiteNumberedEdges_fp :
    FP publicInputBits Edge_bipartiteEdgeWriter.list bipartiteNumberedEdges := by
  have hsource := bipartiteCompilerContext_fp.pair publicEdges_fp
  have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
    CompilerContext Edge_bipartiteEdgeWriter Edge_bipartiteEdgeWriter
    (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
      bipartiteNumberEdge pair.1 pair.2)
    bipartiteNumberEdge_fp
  exact hsource.comp hmap

end
end SymPlGH.GHStatement
