module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlocksProgram
public import SymPlGH.Bridge.Gaussian.GaussianCertifiedMatrixProgram
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Costed ordinary bordered sparse data

The concrete compiler collects every placed local block and every
oriented unit wire record into the exact sparse-matrix input format.
It also prints the product of the fixed-field chart scalars. The
matrix row construction and Pfaffian sign identity are subsequent
steps; this file certifies the physical input-paid packet.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

/-- Exact sparse records in the augmented ordinary mode order. -/
noncomputable def rawCodeOrdinarySparseDataProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (SparseMatrixData P.K)
      rawCodeBitEncoding (sparseMatrixDataEncoding P) := by
  let modes := rawCodeOrdinaryEvenModeRangeProgram tables
  let blocks := (flattenFramedList
    (ordinaryGlobalEdgeEncoding P)).comp
      (rawCodeOrdinaryPlacedBlocksProgram tables)
  let wire := rawCodeOrdinaryWireRecordsProgram P
  exact modes.fanout (blocks.fanout wire)

/-- The sparse data program collects the placed local blocks of the raw code. -/
@[simp] theorem rawCodeOrdinarySparseDataProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinarySparseDataProgram tables).run code =
      ((rawCodeOrdinaryEvenModeRangeProgram tables).run code,
        (((rawCodeOrdinaryPlacedBlocksProgram tables).run code).flatten,
          (rawCodeOrdinaryWireRecordsProgram P).run code)) := rfl

/-- The public proof-bearing input has the same physical raw bytes,
so this composition pays for every printed matrix record. -/
noncomputable def planeInputOrdinarySparseDataProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) (SparseMatrixData P.K)
      (planeInputBitEncoding P) (sparseMatrixDataEncoding P) :=
  (rawCodeOrdinarySparseDataProgram tables).comp
    (Program.ofPolytime
      (planeInputBitEncoding P)
      rawCodeBitEncoding Subtype.val
      (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime
        P))

/-- The sparse data program on a plane input runs the raw-code sparse data program on its code. -/
@[simp] theorem planeInputOrdinarySparseDataProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinarySparseDataProgram tables).run input =
      (rawCodeOrdinarySparseDataProgram tables).run input.val := rfl

noncomputable def ordinaryPacketScalarProgram
    (P : Presentation 2) :
    Program (OrdinaryLocalBorderedPacket P) P.K
      (ordinaryLocalPacketEncoding P) P.bitEncoding :=
  (projectFirst P.bitEncoding
    (ordinaryGlobalBlockEncoding P)).comp
    (projectSecond natBitEncoding
      (prodBitEncoding P.bitEncoding
        (ordinaryGlobalBlockEncoding P)))

/-- Multiply exactly one chart scalar per public vertex in the
printed left-then-right packet order. -/
noncomputable def rawCodeOrdinaryScalarProductProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode P.K rawCodeBitEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList
      (ordinaryPacketScalarProgram P)).comp
        (rawCodeOrdinaryLocalPacketsProgram tables))

/-- The scalar product program multiplies the chart scalars of the rows. -/
@[simp] theorem rawCodeOrdinaryScalarProductProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryScalarProductProgram tables).run code =
      (((rawCodeOrdinaryLocalPacketsProgram tables).run code).map
        fun packet => packet.2.1).prod := rfl

/-- The polynomial-time program sending `input` to `(rawCodeOrdinaryScalarProductProgram
    tables).run input.val`. -/
noncomputable def planeInputOrdinaryScalarProductProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) P.bitEncoding :=
  (rawCodeOrdinaryScalarProductProgram tables).comp
    (Program.ofPolytime
      (planeInputBitEncoding P)
      rawCodeBitEncoding Subtype.val
      (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime
        P))

/-- On a plane input, the scalar product program computes the scalar product of its raw code. -/
@[simp] theorem planeInputOrdinaryScalarProductProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryScalarProductProgram tables).run input =
      (rawCodeOrdinaryScalarProductProgram tables).run input.val := rfl

end SymPlGH.Bridge.Gaussian
