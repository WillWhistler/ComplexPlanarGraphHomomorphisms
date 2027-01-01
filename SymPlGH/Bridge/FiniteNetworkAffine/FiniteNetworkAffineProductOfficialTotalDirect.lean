module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialPinnedDirect
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Input-only fixed-product supported-word coset program

The source-paid cup program supplies a rational witness when it finds
one. The fixed non-affine presence guard checks that witness. Only a
successful guarded branch invokes the direct fixed-product coset
program. Missing cup answers and failed guards return `none`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkCyclicSmith

abbrev QL_finiteNetworkAffineProductOfficialTotalDirect := listBitEncoding ratBitEncoding

/-- A total standard-TM2 program on the official planar input. -/
noncomputable def FixedAffineProductPaletteCertificate.officialTotalDirectProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) (Option CosetWord)
      (planeInputBitEncoding P)
      (optionBitEncoding cosetEncoding) := by
  let In := prodBitEncoding (planeInputBitEncoding P)
    (optionBitEncoding QL_finiteNetworkAffineProductOfficialTotalDirect)
  let Out := optionBitEncoding cosetEncoding
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) (optionBitEncoding QL_finiteNetworkAffineProductOfficialTotalDirect)
  let answer : Program _ (Option (List ℚ)) In
      (optionBitEncoding QL_finiteNetworkAffineProductOfficialTotalDirect) :=
    projectSecond (planeInputBitEncoding P) (optionBitEncoding QL_finiteNetworkAffineProductOfficialTotalDirect)
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome QL_finiteNetworkAffineProductOfficialTotalDirect).comp answer
  let witness : Program _ (List ℚ) In QL_finiteNetworkAffineProductOfficialTotalDirect :=
    (optionGetD QL_finiteNetworkAffineProductOfficialTotalDirect []).comp answer
  let pair : Program _ (PlaneInput P × List ℚ) In
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialTotalDirect) :=
    plane.fanout witness
  let guard : Program _ Bool In boolBitEncoding :=
    (finiteNetworkOfficialCupNonAffinePresenceProgram
      P tables leftMask rightMask).comp pair
  let solved : Program _ (Option CosetWord) In Out :=
    (C.officialPinnedSolveDirectProgram P G nonAffine tables
      leftMask rightMask).comp pair
  let absent : Program _ (Option CosetWord) In Out :=
    constant In Out none
  let guarded : Program _ (Option CosetWord) In Out :=
    (selectByBool Out).comp
      (guard.fanout (solved.fanout absent))
  let dispatch : Program _ (Option CosetWord) In Out :=
    (selectByBool Out).comp
      (present.fanout (guarded.fanout absent))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (finiteNetworkFixedPaletteDomainsCupProgram P tables))

/-- The direct total program returns `none` when the palette-domain cup program finds no witness;
    on a witness it runs the direct pinned solver if the non-affine presence test passes, and
    returns `none` otherwise. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialTotalDirectProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialTotalDirectProgram P G nonAffine tables
      leftMask rightMask).run input =
      match (finiteNetworkFixedPaletteDomainsCupProgram P tables).run
          input with
      | none => none
      | some witness =>
          if (finiteNetworkOfficialCupNonAffinePresenceProgram
            P tables leftMask rightMask).run (input, witness)
          then (C.officialPinnedSolveDirectProgram P G nonAffine
            tables leftMask rightMask).run (input, witness)
          else none := by
  simp [officialTotalDirectProgram]
  cases (finiteNetworkFixedPaletteDomainsCupProgram P tables).run
      input with
  | none => simp
  | some witness =>
      cases (finiteNetworkOfficialCupNonAffinePresenceProgram
        P tables leftMask rightMask).run (input, witness) <;> simp

end SymPlGH.Bridge
