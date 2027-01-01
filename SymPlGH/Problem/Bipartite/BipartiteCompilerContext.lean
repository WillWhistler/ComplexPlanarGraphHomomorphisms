module

public import SymPlGH.Problem.Bipartite.BipartiteRankIndex
public import PlanarHom.ListMapMachines

/-!
# Costed source data for the bipartite typed graph compiler

The exact public GH word pays for the edge occurrence list. The
bipartition solver pays for its assignment, and the sorted shore
writers pay for both numbering lists. This module gathers those data
in a product encoding for the edgewise numeric compiler.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BipartiteRankTwoTractability
open PlanarHom.PlanarityParitySolver

noncomputable section

abbrev BipartiteCompilerContext.N := BitEncoding.nat
open BipartiteCompilerContext
abbrev Edge_bipartiteCompilerContext := N.prod N
private abbrev Triple := N.prod (N.prod N)

/-- The public graph's ordered endpoint pairs are available at
polynomial bit cost. Edge occurrences remain distinct. -/
theorem publicEdges_fp :
    FP publicInputBits Edge_bipartiteCompilerContext.list
      (fun input : PlaneGraphInput => input.val.edges) := by
  have hsrc : FP Triple Edge_bipartiteCompilerContext
      (fun edge : ℕ × (ℕ × ℕ) => (edge.1, edge.2.1)) := by
    have hfirst : FP Triple N Prod.fst := fp_fst N (N.prod N)
    have htail : FP Triple (N.prod N) Prod.snd := fp_snd N (N.prod N)
    exact hfirst.pair (htail.comp (fp_fst N N))
  have hedges : FP MixedCode.encoding Edge_bipartiteCompilerContext.list
      (fun graph : MixedCode =>
        graph.edges.map (fun edge => (edge.1, edge.2.1))) :=
    MixedCode.fp_edges.comp
      (PlanarHom.ListMapMachines.fp_map Triple Edge_bipartiteCompilerContext
        (fun edge : ℕ × (ℕ × ℕ) => (edge.1, edge.2.1)) hsrc)
  have h := publicMixedCode_fp.comp hedges
  apply h.congr
  intro input
  simp [GraphCode.toPlanarHomMixedCode, List.map_map,
    Function.comp_def]

/-- The parity solver's sparse assignment is physically printed from
the public graph word. -/
theorem bipartiteAssignment_fp :
    FP publicInputBits assignmentCode
      (fun input : PlaneGraphInput =>
        (bipartiteColoring input).2) := by
  have h := (publicMixedCode_fp.comp fp_coloring).comp
    (fp_snd BitEncoding.bool assignmentCode)
  change FP publicInputBits assignmentCode
    (fun input : PlaneGraphInput =>
      (coloring input.val.toPlanarHomMixedCode).2) at h
  exact h

abbrev BipartiteCompilerContext.CompilerContext :=
  assignmentCode.prod (N.list.prod N.list)

/-- Assignment and both increasing shore lists, encoded together for
one edgewise pass. -/
def bipartiteCompilerContext (input : PlaneGraphInput) :
    PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ) :=
  ((bipartiteColoring input).2,
    (bipartiteVertexNumbers input false,
     bipartiteVertexNumbers input true))

/-- The bipartite compiler context is computable in polynomial time. -/
theorem bipartiteCompilerContext_fp :
    FP publicInputBits CompilerContext
      bipartiteCompilerContext := by
  exact bipartiteAssignment_fp.pair
    ((bipartiteVertexNumbers_fp false).pair
      (bipartiteVertexNumbers_fp true))

end
end SymPlGH.GHStatement
