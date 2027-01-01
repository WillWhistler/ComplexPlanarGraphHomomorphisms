module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePhysicalRows
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Paid tagged path or cycle packet from a public mixed source

For an open component, its paid forward tour has the two open ports
at its ends. The corresponding endpoint unary vectors and matrices
at the interior ports form a path packet. A closed component uses
the complete ordered cycle matrix row. The packet is printed solely
from the public graph and label word plus one paid component seed.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePhysicalPacket := SymPlGH.natBitEncoding
abbrev NN_binaryMixedHolantCaseOnePhysicalPacket := SymPlGH.prodBitEncoding N_binaryMixedHolantCaseOnePhysicalPacket N_binaryMixedHolantCaseOnePhysicalPacket
abbrev Edges_binaryMixedHolantCaseOnePhysicalPacket := SymPlGH.listBitEncoding NN_binaryMixedHolantCaseOnePhysicalPacket
abbrev Labels_binaryMixedHolantCaseOnePhysicalPacket := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalPacket
abbrev Row_binaryMixedHolantCaseOnePhysicalPacket := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalPacket
noncomputable abbrev BinaryMixedHolantCaseOnePhysicalPacket.RawPort :=
  SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalPacket
open BinaryMixedHolantCaseOnePhysicalPacket
abbrev P_binaryMixedHolantCaseOnePhysicalPacket (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

/-- The paid physical edge list and the chosen numeric seed, retaining
the original public graph word for every later lookup. -/
noncomputable def binaryMixedCaseOnePhysicalEdgeSeedProgram :
    Program (BinaryMixedHolantRaw × ℕ) (List (ℕ × ℕ) × ℕ)
      RawPort (SymPlGH.prodBitEncoding Edges_binaryMixedHolantCaseOnePhysicalPacket N_binaryMixedHolantCaseOnePhysicalPacket) := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalPacket
  let seed : Program _ _ RawPort N_binaryMixedHolantCaseOnePhysicalPacket :=
    projectSecond binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalPacket
  let graph : Program _ _ RawPort ghBits :=
    (projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalPacket).comp raw
  let edges : Program _ _ RawPort Edges_binaryMixedHolantCaseOnePhysicalPacket :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      (binaryMixedPublicGraphNumericProgram.comp graph)
  exact edges.fanout seed

/-- Running `binaryMixedCaseOnePhysicalEdgeSeedProgram` on `(raw, seed)` returns `(raw.1.val.edges,
    seed)`. -/
@[simp] theorem binaryMixedCaseOnePhysicalEdgeSeedProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalEdgeSeedProgram.run (raw, seed) =
      (raw.1.val.edges, seed) := by
  have hgraph :
      ((projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalPacket).comp
        (projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalPacket)).run
          (raw, seed) = raw.1 := rfl
  simp [binaryMixedCaseOnePhysicalEdgeSeedProgram, hgraph]

/-- Paid source-derived open starting port and other open end. -/
noncomputable def binaryMixedCaseOnePhysicalOpenStartProgram :
    Program (BinaryMixedHolantRaw × ℕ) ℕ RawPort N_binaryMixedHolantCaseOnePhysicalPacket :=
  binaryLowDegreePhysicalOpenStartProgram.comp
    binaryMixedCaseOnePhysicalEdgeSeedProgram

/-- The polynomial-time program sending `(raw, seed)` to
    `binaryLowDegreePhysicalOtherOpenProgram.run (raw.1.val.edges, seed)`. -/
noncomputable def binaryMixedCaseOnePhysicalOtherOpenProgram :
    Program (BinaryMixedHolantRaw × ℕ) ℕ RawPort N_binaryMixedHolantCaseOnePhysicalPacket :=
  binaryLowDegreePhysicalOtherOpenProgram.comp
    binaryMixedCaseOnePhysicalEdgeSeedProgram

/-- Running `binaryMixedCaseOnePhysicalOpenStartProgram` on `(raw, seed)` returns
    `binaryLowDegreePhysicalOpenStartProgram.run (raw.1.val.edges, seed)`. -/
@[simp] theorem binaryMixedCaseOnePhysicalOpenStartProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalOpenStartProgram.run (raw, seed) =
      binaryLowDegreePhysicalOpenStartProgram.run
        (raw.1.val.edges, seed) := by
  simp [binaryMixedCaseOnePhysicalOpenStartProgram]

/-- Running `binaryMixedCaseOnePhysicalOtherOpenProgram` on `(raw, seed)` returns
    `binaryLowDegreePhysicalOtherOpenProgram.run (raw.1.val.edges, seed)`. -/
@[simp] theorem binaryMixedCaseOnePhysicalOtherOpenProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalOtherOpenProgram.run (raw, seed) =
      binaryLowDegreePhysicalOtherOpenProgram.run
        (raw.1.val.edges, seed) := by
  simp [binaryMixedCaseOnePhysicalOtherOpenProgram]

/-- True exactly when the reoriented paid tour has an open port
after its first entry. This is the source-paid path tag. -/
noncomputable def binaryMixedCaseOnePhysicalHasOtherOpenProgram :
    Program (BinaryMixedHolantRaw × ℕ) Bool RawPort
      SymPlGH.boolBitEncoding := by
  let edgeSeed := binaryMixedCaseOnePhysicalEdgeSeedProgram
  let edges : Program _ _ RawPort Edges_binaryMixedHolantCaseOnePhysicalPacket :=
    (projectFirst Edges_binaryMixedHolantCaseOnePhysicalPacket N_binaryMixedHolantCaseOnePhysicalPacket).comp edgeSeed
  let start := binaryMixedCaseOnePhysicalOpenStartProgram
  let opens := binaryLowDegreeOpenPortsOnTourProgram.comp
    (edges.fanout start)
  let others := (dropFirstFramedList N_binaryMixedHolantCaseOnePhysicalPacket).comp opens
  let count := (lengthFramedList N_binaryMixedHolantCaseOnePhysicalPacket).comp others
  exact lessThan.comp ((constant RawPort N_binaryMixedHolantCaseOnePhysicalPacket 0).fanout count)

/-- The other-open test reports whether the tour of the seed contains a second open port, so that
    the component is a path. -/
@[simp] theorem binaryMixedCaseOnePhysicalHasOtherOpenProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalHasOtherOpenProgram.run (raw, seed) =
      decide (0 <
        ((binaryLowDegreeOpenPortsOnTourProgram.run
          (raw.1.val.edges,
            binaryLowDegreePhysicalOpenStartProgram.run
              (raw.1.val.edges, seed))).drop 1).length) := by
  simp [binaryMixedCaseOnePhysicalHasOtherOpenProgram]

/-- The literal interior of an open forward tour removes its two
endpoint physical ports. -/
noncomputable def binaryMixedCaseOnePhysicalInteriorProgram :
    Program (BinaryMixedHolantRaw × ℕ) (List ℕ) RawPort Row_binaryMixedHolantCaseOnePhysicalPacket :=
  (dropLastFramedList N_binaryMixedHolantCaseOnePhysicalPacket).comp
    ((dropFirstFramedList N_binaryMixedHolantCaseOnePhysicalPacket).comp
      binaryMixedCaseOnePhysicalForwardTourProgram)

/-- Running `binaryMixedCaseOnePhysicalInteriorProgram` on `(raw, seed)` returns
    `((binaryLowDegreePhysicalForwardTourProgram.run (raw.1.val.edges, seed)).drop 1).dropLast`. -/
@[simp] theorem binaryMixedCaseOnePhysicalInteriorProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalInteriorProgram.run (raw, seed) =
      ((binaryLowDegreePhysicalForwardTourProgram.run
        (raw.1.val.edges, seed)).drop 1).dropLast := by
  simp [binaryMixedCaseOnePhysicalInteriorProgram]

/-- The source-paid open component packet with both exact unary
endpoint vectors and ordered interior transfer matrices. -/
noncomputable def binaryMixedCaseOnePhysicalPathPacketProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ)
      (BinaryTransferPathPacket (P_binaryMixedHolantCaseOnePhysicalPacket E)) RawPort
      (SymPlGH.prodBitEncoding
        (SymPlGH.prodBitEncoding
          (binaryTransferVectorBits (P_binaryMixedHolantCaseOnePhysicalPacket E))
          (SymPlGH.listBitEncoding (binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalPacket E))))
        (binaryTransferVectorBits (P_binaryMixedHolantCaseOnePhysicalPacket E))) := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalPacket
  let vector := binaryMixedCaseOnePhysicalUnaryVectorProgram E roster hcase
  let first := vector.comp
    (raw.fanout binaryMixedCaseOnePhysicalOpenStartProgram)
  let last := vector.comp
    (raw.fanout binaryMixedCaseOnePhysicalOtherOpenProgram)
  let matrices := (binaryMixedCaseOnePhysicalStepRowProgram
    E roster hcase).comp
      (raw.fanout binaryMixedCaseOnePhysicalInteriorProgram)
  exact (first.fanout matrices).fanout last

/-- The closed packet contains every ordered matrix on one chosen
successor orientation. Its cyclic trace closes the two colours. -/
noncomputable def binaryMixedCaseOnePhysicalCyclePacketProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ)
      (List (Matrix (Fin 2) (Fin 2) E.K)) RawPort
      (SymPlGH.listBitEncoding (binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalPacket E))) :=
  binaryMixedCaseOnePhysicalForwardMatricesProgram E roster hcase

/-- Standard-TM2 tagged component packet, with no abstract
connected-component oracle. -/
noncomputable def binaryMixedCaseOnePhysicalComponentPacketProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ)
      (BinaryTransferComponentPacket (P_binaryMixedHolantCaseOnePhysicalPacket E)) RawPort
      (binaryTransferComponentBits (P_binaryMixedHolantCaseOnePhysicalPacket E)) := by
  let V := binaryTransferVectorBits (P_binaryMixedHolantCaseOnePhysicalPacket E)
  let M := binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalPacket E)
  let C := SymPlGH.listBitEncoding M
  let Path := SymPlGH.prodBitEncoding
    (SymPlGH.prodBitEncoding V C) V
  let path := (sumInl Path C).comp
    (binaryMixedCaseOnePhysicalPathPacketProgram E roster hcase)
  let cycle := (sumInr Path C).comp
    (binaryMixedCaseOnePhysicalCyclePacketProgram E roster hcase)
  exact (selectByBool (binaryTransferComponentBits (P_binaryMixedHolantCaseOnePhysicalPacket E))).comp
    (binaryMixedCaseOnePhysicalHasOtherOpenProgram.fanout
      (path.fanout cycle))

/-- The component packet program emits a path packet when the component has two open ports and a
    cycle packet otherwise. -/
@[simp] theorem binaryMixedCaseOnePhysicalComponentPacketProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    (binaryMixedCaseOnePhysicalComponentPacketProgram E roster hcase).run
      (raw, seed) =
        if binaryMixedCaseOnePhysicalHasOtherOpenProgram.run (raw, seed)
        then .inl ((binaryMixedCaseOnePhysicalPathPacketProgram
          E roster hcase).run (raw, seed))
        else .inr ((binaryMixedCaseOnePhysicalCyclePacketProgram
          E roster hcase).run (raw, seed)) := by
  dsimp only [binaryMixedCaseOnePhysicalComponentPacketProgram,
    Program.comp, Program.fanout, Program.transport, Function.comp]
  simp only [sumInl_run, sumInr_run, selectByBool_run]

end SymPlGH.GHStatement
