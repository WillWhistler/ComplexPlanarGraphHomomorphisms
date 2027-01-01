module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSource
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Paid selected-site loop list for a mixed singleton and trace roster

The second roster label marks exactly those sites carrying the
one-loop trace of the first. The writer appends one physical self-loop
at each marked vertex. It retains every source edge in its original
position, including both incidences of existing loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

abbrev U_binaryMixedTraceSelectedLoops := SymPlGH.unaryNatBitEncoding
abbrev BinaryMixedTraceSelectedLoops.N := SymPlGH.natBitEncoding
open BinaryMixedTraceSelectedLoops
abbrev BinaryMixedTraceSelectedLoops.NN := SymPlGH.prodBitEncoding N N
abbrev BinaryMixedTraceSelectedLoops.Edges := SymPlGH.listBitEncoding NN
abbrev BinaryMixedTraceSelectedLoops.Labels := SymPlGH.listBitEncoding N
abbrev BinaryMixedTraceSelectedLoops.Graph := SymPlGH.prodBitEncoding U_binaryMixedTraceSelectedLoops Edges
abbrev BinaryMixedTraceSelectedLoops.Source := SymPlGH.prodBitEncoding Graph Labels

/-- Physical vertex numbers with the second roster label, in source
order. The source label row is complete; no vertex is inferred from
edge incidence, so isolates are included. -/
def binaryMixedTraceSelectedVertices (labels : List ℕ) : List ℕ :=
  ((labels.mapIdx fun index label => (index, label)).filter
    (fun entry => decide (entry.2 = 1))).map Prod.fst

/-- A marked index is genuinely inside the complete label word. -/
theorem binaryMixedTraceSelectedVertices_lt (labels : List ℕ)
    (vertex : ℕ) (present : vertex ∈ binaryMixedTraceSelectedVertices labels) :
    vertex < labels.length := by
  obtain ⟨entry, member, equal⟩ := List.mem_map.mp present
  obtain ⟨index, bound, indexed⟩ := List.mem_mapIdx.mp
    ((List.mem_filter.mp member).1)
  cases indexed
  have same : index = vertex := equal
  exact same ▸ bound

/-- Standard-TM2 scanner for exactly the selected physical indices. -/
def binaryMixedTraceSelectedVerticesProgram :
    Program (List ℕ) (List ℕ) Labels Labels := by
  let numbered := enumerateFramedList N
  let label := projectSecond N N
  let one := constant NN N 1
  let marked : Program (ℕ × ℕ) Bool NN SymPlGH.boolBitEncoding :=
    equal.comp (label.fanout one)
  exact (mapFramedList (projectFirst N N)).comp
    ((filterFramedList marked).comp numbered)

/-- Running `binaryMixedTraceSelectedVerticesProgram` on `labels` returns
    `binaryMixedTraceSelectedVertices labels`. -/
@[simp] theorem binaryMixedTraceSelectedVerticesProgram_run
    (labels : List ℕ) :
    binaryMixedTraceSelectedVerticesProgram.run labels =
      binaryMixedTraceSelectedVertices labels := by
  simp only [binaryMixedTraceSelectedVerticesProgram,
    Program.comp_run, mapFramedList_run, filterFramedList_run,
    enumerateFramedList_run]
  change (((labels.mapIdx fun index label => (index, label)).filter
    (fun entry => (equal.comp ((projectSecond N N).fanout
      (constant NN N 1))).run entry)).map Prod.fst) = _
  congr 1

/-- Source edge order followed by one loop for every trace-labelled
site. Every original edge occurrence is copied literally. -/
def binaryMixedTraceSelectedLoopGraph
    (graph : ℕ × List (ℕ × ℕ)) (labels : List ℕ) :
    ℕ × List (ℕ × ℕ) :=
  (graph.1, graph.2 ++
    (binaryMixedTraceSelectedVertices labels).map (fun vertex => (vertex, vertex)))

/-- Paid graph-word writer on unary vertex counts, framed source
edges and a complete framed numeric roster. -/
def binaryMixedTraceSelectedLoopGraphProgram :
    Program ((ℕ × List (ℕ × ℕ)) × List ℕ)
      (ℕ × List (ℕ × ℕ)) Source Graph := by
  let sourceGraph := projectFirst Graph Labels
  let labels := projectSecond Graph Labels
  let vertices := (projectFirst U_binaryMixedTraceSelectedLoops Edges).comp sourceGraph
  let sourceEdges := (projectSecond U_binaryMixedTraceSelectedLoops Edges).comp sourceGraph
  let selected := binaryMixedTraceSelectedVerticesProgram.comp labels
  let loopEdge : Program ℕ (ℕ × ℕ) N NN :=
    (Program.identity N).fanout (Program.identity N)
  let loops := (mapFramedList loopEdge).comp selected
  let allEdges := (appendFramedList NN).comp (sourceEdges.fanout loops)
  exact vertices.fanout allEdges

/-- The selected loop graph program adds the selected loops. -/
@[simp] theorem binaryMixedTraceSelectedLoopGraphProgram_run
    (graph : ℕ × List (ℕ × ℕ)) (labels : List ℕ) :
    binaryMixedTraceSelectedLoopGraphProgram.run (graph, labels) =
      binaryMixedTraceSelectedLoopGraph graph labels := by
  simp [binaryMixedTraceSelectedLoopGraphProgram,
    binaryMixedTraceSelectedLoopGraph]

end SymPlGH.GHStatement
