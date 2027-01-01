module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalForwardTour
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Paid ordered local index of a physical half-edge

The public edge list induces a canonical source-end then target-end
port order at each vertex. The first-index scanner locates one physical
port in that order. Its typed bound includes either end of a loop.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalLocalIndex := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalLocalIndex.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalLocalIndex N_binaryLowDegreePhysicalLocalIndex
open BinaryLowDegreePhysicalLocalIndex
abbrev BinaryLowDegreePhysicalLocalIndex.Edges := SymPlGH.listBitEncoding NN
abbrev Input_binaryLowDegreePhysicalLocalIndex := SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalLocalIndex

/-- Total numeric position of a physical port in its endpoint's
source-before-target ordered incidence row. -/
def binaryLowDegreeNumericLocalPortIndex
    (edges : List (ℕ × ℕ)) (port : ℕ) : ℕ :=
  (binaryMixedNumericPhysicalPorts
    (binaryLowDegreeNumericEndpoint edges port) edges).idxOf port

/-- Standard-TM2 lookup of the literal local incidence position. -/
noncomputable def binaryLowDegreeNumericLocalPortIndexProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalLocalIndex N_binaryLowDegreePhysicalLocalIndex := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalLocalIndex Edges := projectFirst Edges N_binaryLowDegreePhysicalLocalIndex
  let port : Program _ _ Input_binaryLowDegreePhysicalLocalIndex N_binaryLowDegreePhysicalLocalIndex := projectSecond Edges N_binaryLowDegreePhysicalLocalIndex
  let vertex := binaryLowDegreeNumericEndpointProgram
  let ports := binaryMixedNumericPhysicalPortsProgram.comp
    (vertex.fanout edges)
  exact (firstIndexFramedList N_binaryLowDegreePhysicalLocalIndex).comp (port.fanout ports)

/-- Running `binaryLowDegreeNumericLocalPortIndexProgram` on `(edges, port)` returns
    `binaryLowDegreeNumericLocalPortIndex edges port`. -/
@[simp] theorem binaryLowDegreeNumericLocalPortIndexProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeNumericLocalPortIndexProgram.run (edges, port) =
      binaryLowDegreeNumericLocalPortIndex edges port := by
  simp [binaryLowDegreeNumericLocalPortIndexProgram,
    binaryLowDegreeNumericLocalPortIndex]

end SymPlGH.GHStatement
