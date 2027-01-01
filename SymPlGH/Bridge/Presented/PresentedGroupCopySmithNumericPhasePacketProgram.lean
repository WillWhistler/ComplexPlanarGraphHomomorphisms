module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithFieldPhaseTableProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarNumericRowsProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Official Smith field and numeric phase packet

The official field table is optionally present after Smith solving.
Within the successful branch, every polarization is checked against
the fixed presented root. An absent numeric square records a failed
root-power check separately from an inconsistent Smith system. The
field polarization square and normalized generator phases remain in
the packet for exact semantic comparison and even-order blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev N_presentedGroupCopySmithNumericPhasePacketProgram := natBitEncoding
abbrev NL_presentedGroupCopySmithNumericPhasePacketProgram := listBitEncoding N_presentedGroupCopySmithNumericPhasePacketProgram
abbrev NLL_presentedGroupCopySmithNumericPhasePacketProgram := listBitEncoding NL_presentedGroupCopySmithNumericPhasePacketProgram
noncomputable abbrev E_presentedGroupCopySmithNumericPhasePacketProgram (P : Presentation d) := P.bitEncoding
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.EL (P : Presentation d) :=
  listBitEncoding (E_presentedGroupCopySmithNumericPhasePacketProgram P)
open PresentedGroupCopySmithNumericPhasePacketProgram
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.ELL (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.FieldTable (P : Presentation d) :=
  prodBitEncoding (ELL P) (EL P)
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.MaybeFieldTable (P : Presentation d) :=
  optionBitEncoding (FieldTable P)
noncomputable abbrev MaybeNumeric :=
  optionBitEncoding NLL_presentedGroupCopySmithNumericPhasePacketProgram
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.Packet (P : Presentation d) :=
  prodBitEncoding MaybeNumeric (FieldTable P)
noncomputable abbrev PresentedGroupCopySmithNumericPhasePacketProgram.MaybePacket (P : Presentation d) :=
  optionBitEncoding (Packet P)

/-- A successful official Smith phase table is paired with its
guarded numeric Gram conversion. The nested optional result records
the two different failure modes. -/
noncomputable def FixedAffineProductPaletteCertificate.officialGroupCopyNumericPhasePacketProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (m : ℕ) (root : P.K) :
    Program (PlaneInput P)
      (Option (Option (List (List ℕ)) ×
        (List (List P.K) × List P.K)))
      (planeInputBitEncoding P) (MaybePacket P) := by
  let In := MaybeFieldTable P
  let present : Program _ Bool In boolBitEncoding :=
    optionIsSome (FieldTable P)
  let fieldTable : Program _ (List (List P.K) × List P.K)
      In (FieldTable P) :=
    optionGetD (FieldTable P) ([], [])
  let polar : Program _ (List (List P.K)) In (ELL P) :=
    (projectFirst (ELL P) (EL P)).comp fieldTable
  let numeric : Program _ (Option (List (List ℕ)))
      In MaybeNumeric :=
    (quadraticAcceptPolarRootRowsProgram m).comp
      ((P.quadraticPolarRootRowsProgram m root).comp polar)
  let packet : Program _
      (Option (List (List ℕ)) ×
        (List (List P.K) × List P.K))
      In (Packet P) :=
    numeric.fanout fieldTable
  let some : Program _
      (Option (Option (List (List ℕ)) ×
        (List (List P.K) × List P.K)))
      In (MaybePacket P) :=
    (optionSome (Packet P)).comp packet
  let none : Program _
      (Option (Option (List (List ℕ)) ×
        (List (List P.K) × List P.K)))
      In (MaybePacket P) :=
    constant In (MaybePacket P) none
  let dispatch : Program _
      (Option (Option (List (List ℕ)) ×
        (List (List P.K) × List P.K)))
      In (MaybePacket P) :=
    (selectByBool (MaybePacket P)).comp
      (present.fanout (some.fanout none))
  exact dispatch.comp
    (C.officialGroupCopyFieldPhaseTableProgram P nonAffine
      tables leftMask rightMask)

/-- The numeric phase packet program writes the phase packet. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialGroupCopyNumericPhasePacketProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (m : ℕ) (root : P.K) (input : PlaneInput P) :
    (C.officialGroupCopyNumericPhasePacketProgram P nonAffine
      tables leftMask rightMask m root).run input =
      ((C.officialGroupCopyFieldPhaseTableProgram P nonAffine
        tables leftMask rightMask).run input).map fun table =>
          ((quadraticAcceptPolarRootRowsProgram m).run
              ((P.quadraticPolarRootRowsProgram m root).run
                table.1), table) := by
  simp only [officialGroupCopyNumericPhasePacketProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, optionIsSome_run,
    optionGetD_run, optionSome_run,
    constant_run, selectByBool_run]
  cases h : (C.officialGroupCopyFieldPhaseTableProgram
      P nonAffine tables leftMask rightMask).run input <;> simp

end SymPlGH.Bridge
