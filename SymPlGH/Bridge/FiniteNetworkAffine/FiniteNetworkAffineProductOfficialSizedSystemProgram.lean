module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialSystemProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductRowSemantics
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Dimension-paid official affine product system

The official source physically pays for every edge. Multiplying its
bit length by the fixed factor count pays for the unary product
dimension consumed by the cyclic Smith solver, including zero factors.
The equation rows are copied byte for byte from the binary system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialSizedSystemProgram := natBitEncoding
abbrev Pair_finiteNetworkAffineProductOfficialSizedSystemProgram := prodBitEncoding N_finiteNetworkAffineProductOfficialSizedSystemProgram N_finiteNetworkAffineProductOfficialSizedSystemProgram
abbrev Equation_finiteNetworkAffineProductOfficialSizedSystemProgram := prodBitEncoding
  (listBitEncoding Pair_finiteNetworkAffineProductOfficialSizedSystemProgram) N_finiteNetworkAffineProductOfficialSizedSystemProgram
abbrev FiniteNetworkAffineProductOfficialSizedSystemProgram.Equations := listBitEncoding Equation_finiteNetworkAffineProductOfficialSizedSystemProgram
open FiniteNetworkAffineProductOfficialSizedSystemProgram

/-- The exact official system with a source-paid unary variable count. -/
noncomputable def FixedAffineProductPaletteCertificate.officialSizedSystemProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) SystemWord
      (planeInputBitEncoding P) sizedSystemEncoding := by
  let In := planeInputBitEncoding P
  let old := C.officialSystemProgram P G nonAffine
    leftMask rightMask
  let dimension : Program _ ℕ In N_finiteNetworkAffineProductOfficialSizedSystemProgram :=
    (projectFirst N_finiteNetworkAffineProductOfficialSizedSystemProgram Equations).comp old
  let rows : Program _ (List NumericRow) In Equations :=
    (projectSecond N_finiteNetworkAffineProductOfficialSizedSystemProgram Equations).comp old
  let sourceBits : Program _ ℕ In unaryNatBitEncoding :=
    physicalEncodingSizeUnary In
  let fixedCount : Program _ ℕ In unaryNatBitEncoding :=
    constant In unaryNatBitEncoding C.product.factorCount
  let budget : Program _ ℕ In unaryNatBitEncoding :=
    mulUnary.comp (sourceBits.fanout fixedCount)
  let unaryDimension : Program _ ℕ In unaryNatBitEncoding :=
    boundedBinaryToUnary.comp (dimension.fanout budget)
  exact unaryDimension.fanout rows

/-- The sized system program computes the official system. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialSizedSystemProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialSizedSystemProgram P G nonAffine
      leftMask rightMask).run input =
      C.officialSystem leftMask rightMask input := by
  have hbound := fixedAffineProduct_officialDimension_le_sourceBits
    P C.product input
  simp [officialSizedSystemProgram, officialSystem,
    Nat.min_eq_left hbound]

end SymPlGH.Bridge
