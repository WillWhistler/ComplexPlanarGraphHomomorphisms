module

public import SymPlGH.Problem.NumericGraphDegreeProgram
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid even-degree test for numeric graph words

The vertex count is unary, so its frames pay for enumerating every vertex.
Each vertex degree is counted from the complete edge-occurrence row. This
test applies to unrestricted finite graph codes, including loops and
parallel edges.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_numericGraphParityProgram := SymPlGH.unaryNatBitEncoding
abbrev NumericGraphParityProgram.N := SymPlGH.natBitEncoding
open NumericGraphParityProgram
abbrev NumericGraphParityProgram.NN := SymPlGH.prodBitEncoding N N
abbrev NumericGraphParityProgram.Row := SymPlGH.listBitEncoding NN
abbrev B_numericGraphParityProgram := SymPlGH.boolBitEncoding
private abbrev GraphBits := SymPlGH.prodBitEncoding U_numericGraphParityProgram Row

/-- Read the edge-occurrence row from the numeric graph word. -/
noncomputable def numericIsingGraphEdgesProgram :
    Program GraphCode (List (ℕ × ℕ)) isingGraphNumericEncoding Row where
  run graph := graph.edges
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.vertices, graph.edges))
      (function := GraphCode.edges)
      (raw := (projectSecond U_numericGraphParityProgram Row).outputSize)
    · intro graph; rfl
    · intro graph; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.vertices, graph.edges))
      (function := GraphCode.edges)
      (raw := (projectSecond U_numericGraphParityProgram Row).polytime)
    · intro graph; rfl
    · intro graph; rfl

/-- The edges program returns the edge list of a graph code. -/
@[simp] theorem numericIsingGraphEdgesProgram_run
    (graph : GraphCode) :
    numericIsingGraphEdgesProgram.run graph = graph.edges := rfl

noncomputable def numericGraphVertexEvenProgram :
    Program (List (ℕ × ℕ) × ℕ) Bool
      (SymPlGH.prodBitEncoding Row N) B_numericGraphParityProgram :=
  (ofFiniteDomain B_numericGraphParityProgram B_numericGraphParityProgram Bool.not).comp
    (parity.comp
      (numericGraphVertexDegreeProgram.comp
        (swapProduct Row N)))

@[simp] theorem numericGraphVertexEvenProgram_run
    (edges : List (ℕ × ℕ)) (vertex : ℕ) :
    numericGraphVertexEvenProgram.run (edges, vertex) =
      ! decide (numericGraphVertexDegree edges vertex % 2 = 1) := by
  simp [numericGraphVertexEvenProgram]

end SymPlGH.Medial
