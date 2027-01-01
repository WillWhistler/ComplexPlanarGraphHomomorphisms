module

public import SymPlGH.Problem.Bipartite.BipartiteEdgeWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedNumericWriter
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.LocalProductRecode
public import PlanarHom.LocalListRecode

/-!
# Physical numeric word for the two-sorted bipartite graph

The two unary shore counts and the ordered edge rewrite are assembled
in the numeric two-sorted graph encoding. Every byte is
produced by a standard polynomial-time bit machine from the public GH
word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

noncomputable section

private abbrev N := BitEncoding.nat
private abbrev U :=
  BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding
private abbrev Edge := N.prod N
private abbrev LocalEdge :=
  PlanarHom.LocalProductRecode.localProductEncoding N N
private abbrev LocalEdges :=
  PlanarHom.LocalListRecode.localListEncoding LocalEdge
private abbrev LocalInner :=
  PlanarHom.LocalProductRecode.localProductEncoding U LocalEdges

/-- The graph-code fields emitted by the bipartition compiler. -/
def bipartiteNumericCode (input : PlaneGraphInput) :
    SymPlGH.TwoSorted.GraphCode where
  leftVertices := printedLeftCount input
  rightVertices := printedRightCount input
  edges := bipartiteNumberedEdges input

/-- Costed numeric two-sorted graph writer for every public GH input.
Correctness of the plane promise is asserted separately on a
successful bipartition. -/
theorem bipartiteNumericCode_fp :
    FP publicInputBits
      (BitEncoding.ofLocal SymPlGH.TwoSorted.graphNumericEncoding)
      bipartiteNumericCode := by
  have hleft : FP publicInputBits U printedLeftCount :=
    printedLeftCount_fp.comp PlanarHom.LocalUnaryRecode.fp_recode
  have hright : FP publicInputBits U printedRightCount :=
    printedRightCount_fp.comp PlanarHom.LocalUnaryRecode.fp_recode
  have hitem : FP Edge LocalEdge (id : ℕ × ℕ → ℕ × ℕ) :=
    PlanarHom.LocalProductRecode.fp_recode N N
  have hmap : FP publicInputBits LocalEdge.list
      bipartiteNumberedEdges := by
    have h := bipartiteNumberedEdges_fp.comp
      (PlanarHom.ListMapMachines.fp_map Edge LocalEdge id hitem)
    exact h.congr (fun input => by simp)
  have hedges : FP publicInputBits LocalEdges
      bipartiteNumberedEdges :=
    hmap.comp (PlanarHom.LocalListRecode.fp_recode LocalEdge)
  have hinner : FP publicInputBits LocalInner
      (fun input => (printedRightCount input,
        bipartiteNumberedEdges input)) :=
    (hright.pair hedges).comp
      (PlanarHom.LocalProductRecode.fp_recode U LocalEdges)
  have houter := (hleft.pair hinner).comp
    (PlanarHom.LocalProductRecode.fp_recode U LocalInner)
  exact houter.transportOutput
    (ec := BitEncoding.ofLocal
      SymPlGH.TwoSorted.graphNumericEncoding)
    (g := bipartiteNumericCode)
    (fun _ => rfl)

end
end SymPlGH.GHStatement
