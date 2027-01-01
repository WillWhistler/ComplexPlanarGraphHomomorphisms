module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOptionalPinRowsProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialSizedSystemProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPinnedSystemExact
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize

/-!
# Source-paid official affine and non-affine pin system

The official input and cup witness print the fixed affine product
system and the optional physical non-affine wire equations. A unary
edge count derived from the official source pays for the factor rows
of every optional pin. The final system retains the source-paid unary
product dimension and exact row order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialPinnedSystemProgram := natBitEncoding
abbrev QL_finiteNetworkAffineProductOfficialPinnedSystemProgram := listBitEncoding ratBitEncoding
abbrev Pair_finiteNetworkAffineProductOfficialPinnedSystemProgram := prodBitEncoding N_finiteNetworkAffineProductOfficialPinnedSystemProgram N_finiteNetworkAffineProductOfficialPinnedSystemProgram
abbrev OptionalPair := optionBitEncoding Pair_finiteNetworkAffineProductOfficialPinnedSystemProgram
abbrev OptionalPairs := listBitEncoding OptionalPair
abbrev Row_finiteNetworkAffineProductOfficialPinnedSystemProgram := prodBitEncoding (listBitEncoding Pair_finiteNetworkAffineProductOfficialPinnedSystemProgram) N_finiteNetworkAffineProductOfficialPinnedSystemProgram
abbrev Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram := listBitEncoding Row_finiteNetworkAffineProductOfficialPinnedSystemProgram

/-- The complete official input pays for its physical edge count. -/
theorem officialAffineProduct_edgeCount_le_sourceBits
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P × List ℚ) :
    input.1.val.edgeCount ≤
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedSystemProgram).size input := by
  have hedge := edgeCount_le_encodePlaneInput_length P input.1
  have hplane : input.1.val.edgeCount ≤
      (planeInputBitEncoding P).size input.1 := by
    simp only [planeInputBitEncoding, bitizedEncoding_size]
    omega
  simp only [prodBitEncoding_size]
  omega

/-- The official source-paid pinned system. Its fixed factor and
label tables are compiled into the standard machine. -/
noncomputable def FixedAffineProductPaletteCertificate.officialPinnedSystemProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ) SystemWord
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedSystemProgram)
      sizedSystemEncoding := by
  let In := prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedSystemProgram
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedSystemProgram
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let edgeCount : Program _ ℕ In N_finiteNetworkAffineProductOfficialPinnedSystemProgram :=
    SidePortSort.rawEdgeCountProgram.comp (erase.comp plane)
  let budget : Program _ ℕ In unaryNatBitEncoding :=
    physicalEncodingSizeUnary In
  let unaryEdgeCount : Program _ ℕ In unaryNatBitEncoding :=
    boundedBinaryToUnary.comp (edgeCount.fanout budget)
  let optionalEquations : Program _ (List (Option (ℕ × ℕ)))
      In OptionalPairs :=
    finiteNetworkOfficialCupNonAffineWireEquationsProgram
      P tables leftMask rightMask
  let pinRows : Program _ (List NumericRow) In Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram :=
    (C.product.optionalPinRowsWordProgram C.affine.basis).comp
      (unaryEdgeCount.fanout optionalEquations)
  let base : Program _ SystemWord In sizedSystemEncoding :=
    (C.officialSizedSystemProgram P G nonAffine
      leftMask rightMask).comp plane
  let dimension : Program _ ℕ In unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram).comp base
  let baseRows : Program _ (List NumericRow) In Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram).comp base
  let joined : Program _ (List NumericRow) In Rows_finiteNetworkAffineProductOfficialPinnedSystemProgram :=
    (appendFramedList Row_finiteNetworkAffineProductOfficialPinnedSystemProgram).comp (baseRows.fanout pinRows)
  exact dimension.fanout joined

/-- The pinned system program computes the pinned system. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialPinnedSystemProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P × List ℚ) :
    (C.officialPinnedSystemProgram P G nonAffine tables
      leftMask rightMask).run input =
      C.officialPinnedSystem leftMask rightMask input.1
        ((finiteNetworkOfficialCupNonAffineWireEquationsProgram
          P tables leftMask rightMask).run input) := by
  have hbound := officialAffineProduct_edgeCount_le_sourceBits P input
  simp [officialPinnedSystemProgram,
    FixedAffineProductPaletteCertificate.officialPinnedSystem,
    SidePortSort.rawEdgeCountProgram]
  rw [Nat.min_eq_left (by
    simpa only [prodBitEncoding_size, listBitEncoding_size]
      using hbound)]

end SymPlGH.Bridge
