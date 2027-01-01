module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedEvaluator
public import SymPlGH.Problem.TwoSorted.TwoSortedSwap
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed numeric shore swap

The two unary shore counts are exchanged and each ordered edge endpoint
pair is exchanged in place. This is the numeric core of the reverse
two-sorted block presentation.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Complexity.Structured

noncomputable section

abbrev U_twoSortedNumericSwap := SymPlGH.unaryNatBitEncoding
abbrev TwoSortedNumericSwap.N := SymPlGH.natBitEncoding
open TwoSortedNumericSwap
abbrev TwoSortedNumericSwap.NN := SymPlGH.prodBitEncoding N N
abbrev TwoSortedNumericSwap.LNN := SymPlGH.listBitEncoding NN
abbrev TwoSortedNumericSwap.SourceBits :=
  SymPlGH.prodBitEncoding U_twoSortedNumericSwap
    (SymPlGH.prodBitEncoding U_twoSortedNumericSwap LNN)

/-- A complete framed numeric record is shore-swapped by product routing
and a checked row map over its ordered edge occurrences. -/
def swapNumericTupleProgram :
    Program (ℕ × (ℕ × List (ℕ × ℕ)))
      (ℕ × (ℕ × List (ℕ × ℕ))) SourceBits SourceBits := by
  let tail := projectSecond U_twoSortedNumericSwap (SymPlGH.prodBitEncoding U_twoSortedNumericSwap LNN)
  let left := projectFirst U_twoSortedNumericSwap (SymPlGH.prodBitEncoding U_twoSortedNumericSwap LNN)
  let right := (projectFirst U_twoSortedNumericSwap LNN).comp tail
  let edges := (projectSecond U_twoSortedNumericSwap LNN).comp tail
  let swappedEdges := (mapFramedList (swapProduct N N)).comp edges
  exact (right.fanout (left.fanout swappedEdges)).transport
    (fun graph => (graph.2.1, (graph.1, graph.2.2.map Prod.swap)))
    (by
      intro graph
      simp [right, left, edges, swappedEdges, tail,
        mapFramedList_run, swapProduct_run])

/-- Running `swapNumericTupleProgram` on `graph` returns `(graph.2.1, (graph.1, graph.2.2.map
    Prod.swap))`. -/
@[simp] theorem swapNumericTupleProgram_run
    (graph : ℕ × (ℕ × List (ℕ × ℕ))) :
    swapNumericTupleProgram.run graph =
      (graph.2.1, (graph.1, graph.2.2.map Prod.swap)) := rfl

/-- The numeric graph code performs the same shore swap as the semantic
two-sorted graph operation. -/
def GraphCode.swapNumericProgram :
    Program GraphCode GraphCode graphNumericEncoding
      graphNumericEncoding where
  run := GraphCode.swapShores
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.swapShores)
      (raw := swapNumericTupleProgram.outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.swapShores)
      (raw := swapNumericTupleProgram.polytime)
    · intro _; rfl
    · intro _; rfl

/-- Running `GraphCode.swapNumericProgram` on `graph` returns `graph.swapShores`. -/
@[simp] theorem GraphCode.swapNumericProgram_run (graph : GraphCode) :
    GraphCode.swapNumericProgram.run graph = graph.swapShores := rfl

end
end SymPlGH.TwoSorted
