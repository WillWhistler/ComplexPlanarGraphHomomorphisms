module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimaryScalarFieldRows
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithFieldPhaseTableProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Official source to a fixed-primary numeric phase packet

The official Smith field table has polarization rows first and
normalized generator phases second. For each construction-time prime
factor, this program swaps that packet, applies the fixed primary
projection formulas, and guards the prime-power root lookup. The
outer option retains Smith inconsistency, while the inner option
retains a failed root check.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable abbrev FieldRow_presentedGroupCopyPrimaryNumericPacketProgram (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev FieldRows_presentedGroupCopyPrimaryNumericPacketProgram (P : Presentation d) :=
  listBitEncoding (FieldRow_presentedGroupCopyPrimaryNumericPacketProgram P)
noncomputable abbrev PresentedGroupCopyPrimaryNumericPacketProgram.PrimaryPacket (P : Presentation d) :=
  prodBitEncoding (FieldRow_presentedGroupCopyPrimaryNumericPacketProgram P)
    (optionBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)))
open PresentedGroupCopyPrimaryNumericPacketProgram

/-- The costed official source packet for one fixed primary factor.
No factorization is performed on the input: the source exponent and
its prime factor are construction-time parameters. -/
noncomputable def FixedAffineProductPaletteCertificate.officialGroupCopyPrimaryNumericPacketProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (e : ℕ) (he : 0 < e)
    (p : e.primeFactors) (root : P.K) :
    Program (PlaneInput P)
      (Option (List P.K × Option (List (List ℕ))))
      (planeInputBitEncoding P)
      (optionBitEncoding (PrimaryPacket P)) :=
  (mapOptionProgram
    ((P.primaryScalarNumericTableProgram
      (fixedExponentPrimaryProjectionScalar e he p)
      (p.val ^ e.factorization p.val)
      (root ^ (e / (p.val ^ e.factorization p.val)))).comp
        (swapProduct (FieldRows_presentedGroupCopyPrimaryNumericPacketProgram P) (FieldRow_presentedGroupCopyPrimaryNumericPacketProgram P)))
    ([], [])).comp
      (C.officialGroupCopyFieldPhaseTableProgram P nonAffine
        tables leftMask rightMask)

/-- The primary numeric packet program writes the primary packet. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialGroupCopyPrimaryNumericPacketProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (e : ℕ) (he : 0 < e)
    (p : e.primeFactors) (root : P.K)
    (input : PlaneInput P) :
    (C.officialGroupCopyPrimaryNumericPacketProgram P nonAffine
      tables leftMask rightMask e he p root).run input =
      ((C.officialGroupCopyFieldPhaseTableProgram P nonAffine
        tables leftMask rightMask).run input).map
        (fun table =>
          (P.primaryScalarNumericTableProgram
            (fixedExponentPrimaryProjectionScalar e he p)
            (p.val ^ e.factorization p.val)
            (root ^ (e / (p.val ^ e.factorization p.val)))).run
              (table.2, table.1)) := by
  simp only [FixedAffineProductPaletteCertificate.officialGroupCopyPrimaryNumericPacketProgram,
    Program.comp_run, mapOptionProgram_run]
  cases h : (C.officialGroupCopyFieldPhaseTableProgram P
    nonAffine tables leftMask rightMask).run input with
  | none => rfl
  | some table =>
      cases table with
      | mk rows phases => rfl

end SymPlGH.Bridge
