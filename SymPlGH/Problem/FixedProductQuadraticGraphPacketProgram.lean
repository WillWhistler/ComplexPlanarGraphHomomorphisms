module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductGraphEdgePacket
public import SymPlGH.Problem.NumericGraphParityProgram
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Graph-wide packet printer for any fixed finite product group

The graph vertex count is unary paid. Multiplication by the fixed
factor count prints the entire common-modulus coordinate width in
unary, and a retained-word scan prints one local packet per ordered
edge occurrence. The fixed scalar and q/B rows remain construction
time data. The source still owes an exact table-extension certificate
for its actual quadratic edge phase.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev U_fixedProductQuadraticGraphPacketProgram := SymPlGH.unaryNatBitEncoding
abbrev N_fixedProductQuadraticGraphPacketProgram := SymPlGH.natBitEncoding
abbrev Pair_fixedProductQuadraticGraphPacketProgram := SymPlGH.prodBitEncoding N_fixedProductQuadraticGraphPacketProgram N_fixedProductQuadraticGraphPacketProgram

/-- One source-paid network word on the fixed product coordinates of
every graph vertex, with one packet per original edge occurrence. -/
noncomputable def fixedProductGraphLocalNetworkProgram
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P : Presentation d)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K)) :
    Program GraphCode (FixedProductLocalQuadraticNetworkWord P)
      isingGraphNumericEncoding
      (fixedProductLocalQuadraticNetworkEncoding P) := by
  let vertices : Program GraphCode ℕ
      isingGraphNumericEncoding U_fixedProductQuadraticGraphPacketProgram :=
    numericIsingGraphVertexCountProgram
  let factorCount : Program GraphCode ℕ
      isingGraphNumericEncoding U_fixedProductQuadraticGraphPacketProgram :=
    constant isingGraphNumericEncoding U_fixedProductQuadraticGraphPacketProgram C.factorCount
  let width : Program GraphCode ℕ
      isingGraphNumericEncoding U_fixedProductQuadraticGraphPacketProgram :=
    mulUnary.comp (vertices.fanout factorCount)
  let edges : Program GraphCode (List (ℕ × ℕ))
      isingGraphNumericEncoding (listBitEncoding Pair_fixedProductQuadraticGraphPacketProgram) :=
    numericIsingGraphEdgesProgram
  let packets : Program GraphCode
      (List (FixedProductLocalQuadraticPacket P))
      isingGraphNumericEncoding
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P)) :=
    (retainedWordRow
      (C.graphEdgeScopedPacketProgram
        P scalar phases polarRows)).comp
          (width.fanout edges)
  exact vertices.fanout (width.fanout packets)

/-- The local network of a graph keeps its vertex count, has `vertices * factorCount` local
    vertices, and has one scoped packet per edge. -/
@[simp] theorem fixedProductGraphLocalNetworkProgram_run
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P : Presentation d)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K))
    (graph : GraphCode) :
    (fixedProductGraphLocalNetworkProgram
      C P scalar phases polarRows).run graph =
      (graph.vertices,
        (graph.vertices * C.factorCount,
          graph.edges.map fun edge =>
            (C.graphEdgeScopedPacketProgram
              P scalar phases polarRows).run
                (graph.vertices * C.factorCount, edge))) := by
  simp [fixedProductGraphLocalNetworkProgram]

end SymPlGH.Medial
