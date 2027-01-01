module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialTotalDirect
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupNonAffinePresenceProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupAffineFrame
public import SymPlGH.Core.Finite.FiniteOrderedCupComponentIncidence
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkSelectedFlagSection
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
public import SymPlGH.Core.Finite.FiniteOrderedCupMap
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import SymPlGH.Core.Finite.FiniteOrderedCupIncidentVertices
public import SymPlGH.Core.Finite.FiniteOrderedCupEulerExact
public import SymPlGH.Core.Finite.FiniteOrderedCupTopCycleRank
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.GeneratedComponents
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.OrbitCountRotation
public import SymPlGH.Source.Permutation.PermutationOrbitSum
public import Mathlib.Data.List.FinRange
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelled
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPaletteReducedDomainsFinite
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundSection
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialPinnedDirect
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialLabels
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetOffset
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid physical witness from a fixed-product coset

The total official coset program returns `none` for an empty support
set. A successful canonical coset supplies its offset, which the
fixed-product decoder converts to a physical edge-label word. The
output remains optional and the whole construction is a standard TM2.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialWitnessProgram := natBitEncoding
abbrev FiniteNetworkAffineProductOfficialWitnessProgram.LN := listBitEncoding N_finiteNetworkAffineProductOfficialWitnessProgram
open FiniteNetworkAffineProductOfficialWitnessProgram
abbrev FiniteNetworkAffineProductOfficialWitnessProgram.LLN := listBitEncoding LN
noncomputable abbrev FiniteNetworkAffineProductOfficialWitnessProgram.MaybeCoset := optionBitEncoding cosetEncoding
noncomputable abbrev FiniteNetworkAffineProductOfficialWitnessProgram.In {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P) MaybeCoset

/-- A total source-paid physical edge-label witness program. -/
noncomputable def FixedAffineProductPaletteCertificate.officialWitnessProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) (Option (List ℕ))
      (planeInputBitEncoding P) (optionBitEncoding LN) := by
  let Source := In P
  let plane : Program _ (PlaneInput P) Source
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) MaybeCoset
  let answer : Program _ (Option CosetWord) Source MaybeCoset :=
    projectSecond (planeInputBitEncoding P) MaybeCoset
  let present : Program _ Bool Source boolBitEncoding :=
    (optionIsSome cosetEncoding).comp answer
  let coset : Program _ CosetWord Source cosetEncoding :=
    (optionGetD cosetEncoding (0, ([], []))).comp answer
  let tail : Program _ (List ℕ × List (List ℕ)) Source
      (prodBitEncoding LN LLN) :=
    (projectSecond N_finiteNetworkAffineProductOfficialWitnessProgram (prodBitEncoding LN LLN)).comp coset
  let offset : Program _ (List ℕ) Source LN :=
    (projectFirst LN LLN).comp tail
  let decoded : Program _ (List ℕ) Source LN :=
    (C.product.officialDecodeLabelWordProgram
      P C.affine.basis).comp (plane.fanout offset)
  let some : Program _ (Option (List ℕ)) Source
      (optionBitEncoding LN) :=
    (optionSome LN).comp decoded
  let none : Program _ (Option (List ℕ)) Source
      (optionBitEncoding LN) :=
    constant Source (optionBitEncoding LN) none
  let dispatch : Program _ (Option (List ℕ)) Source
      (optionBitEncoding LN) :=
    (selectByBool (optionBitEncoding LN)).comp
      (present.fanout (some.fanout none))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask))

/-- The witness program computes the witness from the certificate. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialWitnessProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialWitnessProgram P G nonAffine tables
      leftMask rightMask).run input =
      ((C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask).run input).map
          (fun coset =>
            (C.product.officialDecodeLabelWordProgram P
              C.affine.basis).run (input, coset.2.1)) := by
  simp only [officialWitnessProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    projectFirst_run, projectSecond_run,
    optionIsSome_run, optionGetD_run, optionSome_run,
    constant_run, selectByBool_run]
  cases h : (C.officialTotalDirectProgram P G nonAffine tables
      leftMask rightMask).run input <;> simp

end SymPlGH.Bridge
