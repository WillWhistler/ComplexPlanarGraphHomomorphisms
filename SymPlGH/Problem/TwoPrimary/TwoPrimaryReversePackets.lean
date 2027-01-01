module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseQuery

/-!
# Local packet laws for the odd factor

The network has one packet per original edge occurrence and one
per vertex on either shore. Pointwise local readings suffice for
the whole network value, also when a packet's support is empty.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  {O : TwoPrimaryOriginalBlock D} (F : WholeWordOddFields O)
  {A : Type} [AddCommGroup A] (C : FixedAffineProductPresentation A)

abbrev TwoPrimaryReversePackets.Codec := P.field.cyclicNetworkCodecPresentation m
open TwoPrimaryReversePackets

abbrev Packet_twoPrimaryReversePackets := FixedProductLocalQuadraticPacket (Codec (P := P) (m := m))

abbrev TwoPrimaryReversePackets.Network := FixedProductLocalQuadraticNetworkWord (Codec (P := P) (m := m))

/-- The exact support and coefficient read at an actual assignment. -/
def oddPacketRead (basis : Fin m ≃ A) {vertices : ℕ}
    (assignment : Fin vertices → Fin m) (packet : Packet_twoPrimaryReversePackets (P := P) (m := m)) : P.field.K :=
  let word := C.encodeLabelWord basis (List.ofFn fun i => (assignment i).val)
  if SystemSolution C.commonModulus (vertices * C.factorCount, packet.1) word then
    packet.2.1 * ((Codec (P := P) (m := m)).fieldQuadraticCoefficientWordProgram C.commonModulus).run
      (word,(packet.2.2.1,packet.2.2.2))
  else 0

def oddPacketNetwork (g : GraphCode)
    (edges : Fin g.edges.length → Packet_twoPrimaryReversePackets (P := P) (m := m))
    (left : Fin g.leftVertices → Packet_twoPrimaryReversePackets (P := P) (m := m))
    (right : Fin g.rightVertices → Packet_twoPrimaryReversePackets (P := P) (m := m)) : Network (P := P) (m := m) :=
  (g.leftVertices + g.rightVertices,
    ((g.leftVertices + g.rightVertices) * C.factorCount,
      List.ofFn edges ++ List.ofFn left ++ List.ofFn right))

def TwoPrimaryReversePackets.leftEnd (g : GraphCode) (valid : g.Valid) (e : Fin g.edges.length) : Fin g.leftVertices :=
  ⟨(g.edges.get e).1,(valid e).1⟩

def TwoPrimaryReversePackets.rightEnd (g : GraphCode) (valid : g.Valid) (e : Fin g.edges.length) : Fin g.rightVertices :=
  ⟨(g.edges.get e).2,(valid e).2⟩

/-- The source-specific proofs are local assignment reads and
quadratic phase laws on the successful affine support cosets. -/
structure WholeWordOddLocalPackets (basis : Fin m ≃ A) where
  edge : (input : ResidueInput R) → Fin input.val.graph.val.edges.length → Packet_twoPrimaryReversePackets (P := P) (m := m)
  left : (input : ResidueInput R) → Fin input.val.graph.val.leftVertices → Packet_twoPrimaryReversePackets (P := P) (m := m)
  right : (input : ResidueInput R) → Fin input.val.graph.val.rightVertices → Packet_twoPrimaryReversePackets (P := P) (m := m)
  printer : Program (ResidueInput R) (Network (P := P) (m := m)) (residueInputBits R)
    (fixedProductLocalQuadraticNetworkEncoding (Codec (P := P) (m := m)))
  printed : ∀ input,
    printer.run input = oddPacketNetwork C input.val.graph.val (edge input) (left input) (right input)
  quadratic : ∀ input,
    C.FixedProductLocalNetworkEasy (Codec (P := P) (m := m))
      (qbarComplexEmbedding.comp P.field.intoQbar) (printer.run input)
  edge_read : ∀ (input : ResidueInput R)
    (a : Fin (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices) → Fin m) e,
      oddPacketRead C basis a (edge input e) =
        O.oddBlock
          (a (Fin.castAdd _ (leftEnd input.val.graph.val (Classical.choose input.val.graph.property) e)))
          (a (Fin.natAdd _ (rightEnd input.val.graph.val (Classical.choose input.val.graph.property) e)))
  left_read : ∀ (input : ResidueInput R)
    (a : Fin (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices) → Fin m) v,
      oddPacketRead C basis a (left input v) =
        F.weight false (input.val.leftMarks v) (input.val.graph.val.leftDegree v) (a (Fin.castAdd _ v))
  right_read : ∀ (input : ResidueInput R)
    (a : Fin (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices) → Fin m) v,
      oddPacketRead C basis a (right input v) =
        F.weight true (input.val.rightMarks v) (input.val.graph.val.rightDegree v) (a (Fin.natAdd _ v))

namespace WholeWordOddLocalPackets

variable {F C} {basis : Fin m ≃ A} (L : WholeWordOddLocalPackets F C basis)

end WholeWordOddLocalPackets
end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
