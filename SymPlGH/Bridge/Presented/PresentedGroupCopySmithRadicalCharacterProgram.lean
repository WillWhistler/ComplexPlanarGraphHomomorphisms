module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithRadicalCharacterProgram
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithNumericPhasePacketProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Official paid radical-character packet

The official planar group-copy phase packet supplies an accepted
numeric Gram square and its fixed-field phase table. The physical
homogeneous Gram solver and radical-character tester consume that
same packet. The outer option records Smith inconsistency; the inner
option records a rejected root table or a failed homogeneous solve.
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

abbrev N_presentedGroupCopySmithRadicalCharacterProgram := natBitEncoding
abbrev NL_presentedGroupCopySmithRadicalCharacterProgram := listBitEncoding N_presentedGroupCopySmithRadicalCharacterProgram
abbrev NLL_presentedGroupCopySmithRadicalCharacterProgram := listBitEncoding NL_presentedGroupCopySmithRadicalCharacterProgram
noncomputable abbrev E_presentedGroupCopySmithRadicalCharacterProgram (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev EL_presentedGroupCopySmithRadicalCharacterProgram (P : Presentation d) :=
  listBitEncoding (E_presentedGroupCopySmithRadicalCharacterProgram P)
noncomputable abbrev ELL_presentedGroupCopySmithRadicalCharacterProgram (P : Presentation d) :=
  listBitEncoding (EL_presentedGroupCopySmithRadicalCharacterProgram P)
noncomputable abbrev Field_presentedGroupCopySmithRadicalCharacterProgram (P : Presentation d) :=
  prodBitEncoding (ELL_presentedGroupCopySmithRadicalCharacterProgram P) (EL_presentedGroupCopySmithRadicalCharacterProgram P)
noncomputable abbrev Packet_presentedGroupCopySmithRadicalCharacterProgram (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding NLL_presentedGroupCopySmithRadicalCharacterProgram) (Field_presentedGroupCopySmithRadicalCharacterProgram P)
private noncomputable abbrev MaybePacket
    (P : Presentation d) :=
  optionBitEncoding (Packet_presentedGroupCopySmithRadicalCharacterProgram P)
abbrev MaybeBool := optionBitEncoding boolBitEncoding
abbrev MaybeMaybeBool := optionBitEncoding MaybeBool

/-- Consume one present official packet, preserving root rejection
and otherwise solving the homogeneous Gram system and testing its
printed radical generators. -/
noncomputable def groupCopyRadicalCharacterPacketProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (Option (List (List ℕ)) ×
      (List (List P.K) × List P.K))
      (Option Bool) (Packet_presentedGroupCopySmithRadicalCharacterProgram P) MaybeBool := by
  let rowsOption : Program _ (Option (List (List ℕ)))
      (Packet_presentedGroupCopySmithRadicalCharacterProgram P) (optionBitEncoding NLL_presentedGroupCopySmithRadicalCharacterProgram) :=
    projectFirst (optionBitEncoding NLL_presentedGroupCopySmithRadicalCharacterProgram) (Field_presentedGroupCopySmithRadicalCharacterProgram P)
  let present : Program _ Bool (Packet_presentedGroupCopySmithRadicalCharacterProgram P)
      boolBitEncoding :=
    (optionIsSome NLL_presentedGroupCopySmithRadicalCharacterProgram).comp rowsOption
  let rows : Program _ (List (List ℕ))
      (Packet_presentedGroupCopySmithRadicalCharacterProgram P) NLL_presentedGroupCopySmithRadicalCharacterProgram :=
    (optionGetD NLL_presentedGroupCopySmithRadicalCharacterProgram []).comp rowsOption
  let field : Program _ (List (List P.K) × List P.K)
      (Packet_presentedGroupCopySmithRadicalCharacterProgram P) (Field_presentedGroupCopySmithRadicalCharacterProgram P) :=
    projectSecond (optionBitEncoding NLL_presentedGroupCopySmithRadicalCharacterProgram) (Field_presentedGroupCopySmithRadicalCharacterProgram P)
  let accepted : Program _ (Option Bool)
      (Packet_presentedGroupCopySmithRadicalCharacterProgram P) MaybeBool :=
    (quadraticGramRadicalCharacterProgram P modulus
      hpositive).comp (field.fanout rows)
  let rejected : Program _ (Option Bool)
      (Packet_presentedGroupCopySmithRadicalCharacterProgram P) MaybeBool :=
    constant (Packet_presentedGroupCopySmithRadicalCharacterProgram P) MaybeBool none
  exact (selectByBool MaybeBool).comp
    (present.fanout (accepted.fanout rejected))

/-- The radical character program computes the radical character packet. -/
@[simp] theorem groupCopyRadicalCharacterPacketProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : Option (List (List ℕ)))
    (field : List (List P.K) × List P.K) :
    (groupCopyRadicalCharacterPacketProgram P modulus
      hpositive).run (rows, field) =
      rows.bind fun accepted =>
        (quadraticGramRadicalCharacterProgram P modulus
          hpositive).run (field, accepted) := by
  cases rows <;>
    simp [groupCopyRadicalCharacterPacketProgram]

/-- Source-paid official planar radical-character program with
separate inconsistent and root-rejected outcomes. -/
noncomputable def FixedAffineProductPaletteCertificate.officialGroupCopyRadicalCharacterProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (root : P.K) :
    Program (PlaneInput P) (Option (Option Bool))
      (planeInputBitEncoding P) MaybeMaybeBool :=
  (mapOptionProgram
    (groupCopyRadicalCharacterPacketProgram P
      C.product.commonModulus C.product.commonPositive)
    (none, ([], []))).comp
      (C.officialGroupCopyNumericPhasePacketProgram P
        nonAffine tables leftMask rightMask
        C.product.commonModulus root)

/-- The radical character program computes the radical character test of the input. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialGroupCopyRadicalCharacterProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (root : P.K) (input : PlaneInput P) :
    (C.officialGroupCopyRadicalCharacterProgram P
      nonAffine tables leftMask rightMask root).run input =
      ((C.officialGroupCopyNumericPhasePacketProgram P
        nonAffine tables leftMask rightMask
        C.product.commonModulus root).run input).map
          (fun packet => packet.1.bind fun rows =>
            (quadraticGramRadicalCharacterProgram P
              C.product.commonModulus
              C.product.commonPositive).run
                (packet.2, rows)) := by
  unfold FixedAffineProductPaletteCertificate.officialGroupCopyRadicalCharacterProgram
  simp only [Program.comp_run, mapOptionProgram_run]
  cases hpacket :
      (C.officialGroupCopyNumericPhasePacketProgram P
        nonAffine tables leftMask rightMask
        C.product.commonModulus root).run input with
  | none => rfl
  | some packet =>
      rcases packet with ⟨rows, field⟩
      simpa only [Option.map_some] using
        congrArg some
          (groupCopyRadicalCharacterPacketProgram_run
            P C.product.commonModulus
            C.product.commonPositive rows field)

end SymPlGH.Bridge
