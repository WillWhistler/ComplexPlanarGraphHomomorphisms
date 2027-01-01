module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithCostedPhaseTriples
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetAllPairIndicesProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Complete optional Smith phase triples on an official input

The fixed-product Smith solver supplies a physical coset. On success,
the program enumerates its complete square of generator pairs and
prints all three normalized field phases for every pair. The two
one-generator values retain the extra phase data required at even
orders. On failure the program returns `none`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev N_presentedGroupCopySmithTotalPhaseTriples := natBitEncoding
abbrev Pair_presentedGroupCopySmithTotalPhaseTriples := prodBitEncoding N_presentedGroupCopySmithTotalPhaseTriples N_presentedGroupCopySmithTotalPhaseTriples
abbrev LP_presentedGroupCopySmithTotalPhaseTriples := listBitEncoding Pair_presentedGroupCopySmithTotalPhaseTriples
noncomputable abbrev PresentedGroupCopySmithTotalPhaseTriples.MaybeCoset :=
  optionBitEncoding cosetEncoding
open PresentedGroupCopySmithTotalPhaseTriples
noncomputable abbrev Triple_presentedGroupCopySmithTotalPhaseTriples (P : Presentation d) :=
  prodBitEncoding P.bitEncoding
    (prodBitEncoding P.bitEncoding P.bitEncoding)
noncomputable abbrev Triples_presentedGroupCopySmithTotalPhaseTriples (P : Presentation d) :=
  listBitEncoding (Triple_presentedGroupCopySmithTotalPhaseTriples P)
noncomputable abbrev PresentedGroupCopySmithTotalPhaseTriples.Stage (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P) MaybeCoset

/-- Source-paid complete phase data for all ordered Smith generator
pairs, using a fixed presented field and palette certificate. -/
noncomputable def FixedAffineProductPaletteCertificate.officialTotalGroupCopyPhaseTripleProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) (Option (List (P.K × (P.K × P.K))))
      (planeInputBitEncoding P)
      (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P)) := by
  let In := Stage P
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) MaybeCoset
  let answer : Program _ (Option CosetWord) In MaybeCoset :=
    projectSecond (planeInputBitEncoding P) MaybeCoset
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome cosetEncoding).comp answer
  let coset : Program _ CosetWord In cosetEncoding :=
    (optionGetD cosetEncoding (0, ([], []))).comp answer
  let pairs : Program _ (List (ℕ × ℕ)) In LP_presentedGroupCopySmithTotalPhaseTriples :=
    cosetAllGeneratorPairsProgram.comp coset
  let phases : Program _ (List (P.K × (P.K × P.K))) In
      (Triples_presentedGroupCopySmithTotalPhaseTriples P) :=
    (C.product.officialCosetPairPhaseTripleRowProgram P
      C.affine.basis).comp
        (plane.fanout (coset.fanout pairs))
  let some : Program _ (Option (List (P.K × (P.K × P.K)))) In
      (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P)) :=
    (optionSome (Triples_presentedGroupCopySmithTotalPhaseTriples P)).comp phases
  let none : Program _ (Option (List (P.K × (P.K × P.K)))) In
      (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P)) :=
    constant In (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P)) none
  let dispatch : Program _ (Option (List (P.K × (P.K × P.K)))) In
      (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P)) :=
    (selectByBool (optionBitEncoding (Triples_presentedGroupCopySmithTotalPhaseTriples P))).comp
      (present.fanout (some.fanout none))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask))

/-- The total phase triple program computes the optional Smith phase triple of an official input. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialTotalGroupCopyPhaseTripleProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialTotalGroupCopyPhaseTripleProgram P nonAffine
      tables leftMask rightMask).run input =
      ((C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask).run input).map fun coset =>
        (C.product.officialCosetPairPhaseTripleRowProgram P
          C.affine.basis).run
            (input, (coset,
              cosetAllGeneratorPairsProgram.run coset)) := by
  simp only [officialTotalGroupCopyPhaseTripleProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run, optionIsSome_run,
    optionGetD_run, optionSome_run,
    constant_run, selectByBool_run]
  cases h : (C.officialTotalDirectProgram P G nonAffine tables
      leftMask rightMask).run input <;> simp

end SymPlGH.Bridge
