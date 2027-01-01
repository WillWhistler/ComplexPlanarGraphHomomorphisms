module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialRowsProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductAnnihilatorSemantics

/-!
# Official common-modulus affine product system

One fixed finite-product presentation and its coupon certificates are
compiled into a standard machine. Its source is the official planar
input. The output first constrains each edge-factor coordinate to its
physical cyclic factor, then prints every fixed affine coupon row in
official occurrence order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialSystemProgram := natBitEncoding
abbrev Pair_finiteNetworkAffineProductOfficialSystemProgram := prodBitEncoding N_finiteNetworkAffineProductOfficialSystemProgram N_finiteNetworkAffineProductOfficialSystemProgram
abbrev Row_finiteNetworkAffineProductOfficialSystemProgram := prodBitEncoding (listBitEncoding Pair_finiteNetworkAffineProductOfficialSystemProgram) N_finiteNetworkAffineProductOfficialSystemProgram
abbrev Rows_finiteNetworkAffineProductOfficialSystemProgram := listBitEncoding Row_finiteNetworkAffineProductOfficialSystemProgram

/-- Numeric system before its source-paid printer is applied. -/
noncomputable def FixedAffineProductPaletteCertificate.officialSystem
    {d : ℕ} {P : Presentation d}
    {G : Type*} [AddCommGroup G] [Fintype G]
    {nonAffine : FiniteNetworkPalettePairTemplate.Coupon P → Prop}
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) : SystemWord :=
  (input.val.edgeCount * C.product.factorCount,
    C.product.annihilatorRows input.val.edgeCount ++
      (officialAffineProductRowsProgram P C.product.factorCount
        (fixedAffineProductTemplateTables P G nonAffine C
          leftMask rightMask)).run input)

/-- Standard-TM2 printer for the fixed affine product system. -/
noncomputable def FixedAffineProductPaletteCertificate.officialSystemProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : FiniteNetworkPalettePairTemplate.Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) SystemWord
      (planeInputBitEncoding P) systemEncoding := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let count : Program _ ℕ (planeInputBitEncoding P) N_finiteNetworkAffineProductOfficialSystemProgram :=
    SidePortSort.rawEdgeCountProgram.comp erase
  let factorCount : Program _ ℕ (planeInputBitEncoding P) N_finiteNetworkAffineProductOfficialSystemProgram :=
    constant (planeInputBitEncoding P) N_finiteNetworkAffineProductOfficialSystemProgram C.product.factorCount
  let dimension : Program _ ℕ (planeInputBitEncoding P) N_finiteNetworkAffineProductOfficialSystemProgram :=
    multiplication.comp (count.fanout factorCount)
  let annihilators : Program _ (List NumericRow)
      (planeInputBitEncoding P) Rows_finiteNetworkAffineProductOfficialSystemProgram :=
    C.product.officialAnnihilatorRowsProgram P
  let affine : Program _ (List NumericRow)
      (planeInputBitEncoding P) Rows_finiteNetworkAffineProductOfficialSystemProgram :=
    officialAffineProductRowsProgram P C.product.factorCount
      (fixedAffineProductTemplateTables P G nonAffine C
        leftMask rightMask)
  let rows : Program _ (List NumericRow)
      (planeInputBitEncoding P) Rows_finiteNetworkAffineProductOfficialSystemProgram :=
    (appendFramedList Row_finiteNetworkAffineProductOfficialSystemProgram).comp (annihilators.fanout affine)
  exact dimension.fanout rows

/-- The system program computes the official system. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialSystemProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : FiniteNetworkPalettePairTemplate.Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialSystemProgram P G nonAffine leftMask rightMask).run
      input = C.officialSystem leftMask rightMask input := by
  simp [officialSystemProgram, officialSystem,
    SidePortSort.rawEdgeCountProgram]

end SymPlGH.Bridge
