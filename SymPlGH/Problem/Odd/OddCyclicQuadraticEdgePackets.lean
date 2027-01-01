module

public import SymPlGH.Bridge.Presented.PresentedQuadraticOddCyclicEdgeLocalPacket
public import SymPlGH.Problem.NumericGraphParityProgram

/-!
# A paid graph-source packet compiler for a fixed cyclic quadratic edge

This is the cyclic source case of the odd-group edge form. The actual `GraphCode` vertex count is unary-paid and
its ordered edge occurrences are read without sorting or
deduplication. Thus parallel edges and loops get distinct two-port
local packets, and isolated vertices remain in the declared width.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Classical

private abbrev N := SymPlGH.natBitEncoding
private abbrev Pair := SymPlGH.prodBitEncoding N N

/-- Compile each original graph edge to its paid two-port local
quadratic packet, in the source's edge-list order. -/
noncomputable def oddCyclicGraphLocalPacketsProgram
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K) :
    Program GraphCode
      (List (FixedProductLocalQuadraticPacket P))
      isingGraphNumericEncoding
      (SymPlGH.listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P)) :=
  (oddCyclicEdgePacketsProgram
    P modulus scalar theta).comp
      (numericIsingGraphVertexCountProgram.fanout
        numericIsingGraphEdgesProgram)

/-- The graph local packets program writes one edge packet per edge. -/
@[simp] theorem oddCyclicGraphLocalPacketsProgram_run
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K)
    (graph : GraphCode) :
    (oddCyclicGraphLocalPacketsProgram
      P modulus scalar theta).run graph =
      graph.edges.map fun edge =>
        (oddCyclicEdgeLocalPacketProgram
          P modulus scalar theta).run
          (graph.vertices, edge) := by
  rfl

end SymPlGH.Medial
