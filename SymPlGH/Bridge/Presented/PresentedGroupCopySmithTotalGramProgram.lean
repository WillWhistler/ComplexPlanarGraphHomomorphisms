module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithCostedGramRow
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetAllPairIndicesProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Complete optional Smith Gram row on an official planar input

The fixed-product solver first prints an optional Smith coset. In the
successful branch, the program enumerates every ordered generator pair
from that printed coset and runs the costed official Gram printer. An
failed Smith solve returns `none`. Every intermediate word is written
by a standard TM2 and paid for by the official input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev N_presentedGroupCopySmithTotalGramProgram := natBitEncoding
abbrev Pair_presentedGroupCopySmithTotalGramProgram := prodBitEncoding N_presentedGroupCopySmithTotalGramProgram N_presentedGroupCopySmithTotalGramProgram
abbrev LP_presentedGroupCopySmithTotalGramProgram := listBitEncoding Pair_presentedGroupCopySmithTotalGramProgram
noncomputable abbrev PresentedGroupCopySmithTotalGramProgram.MaybeCoset :=
  optionBitEncoding cosetEncoding
open PresentedGroupCopySmithTotalGramProgram
noncomputable abbrev Row_presentedGroupCopySmithTotalGramProgram (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev PresentedGroupCopySmithTotalGramProgram.Stage (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P) MaybeCoset

/-- Complete source-paid fixed-field Gram row for a fixed-product
palette certificate. -/
noncomputable def FixedAffineProductPaletteCertificate.officialTotalGroupCopyGramProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P) (Option (List P.K))
      (planeInputBitEncoding P)
      (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P)) := by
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
  let pairs : Program _ (List (ℕ × ℕ)) In LP_presentedGroupCopySmithTotalGramProgram :=
    cosetAllGeneratorPairsProgram.comp coset
  let gram : Program _ (List P.K) In (Row_presentedGroupCopySmithTotalGramProgram P) :=
    (C.product.officialCosetPairGramRowProgram P
      C.affine.basis).comp
        (plane.fanout (coset.fanout pairs))
  let some : Program _ (Option (List P.K)) In
      (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P)) :=
    (optionSome (Row_presentedGroupCopySmithTotalGramProgram P)).comp gram
  let none : Program _ (Option (List P.K)) In
      (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P)) :=
    constant In (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P)) none
  let dispatch : Program _ (Option (List P.K)) In
      (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P)) :=
    (selectByBool (optionBitEncoding (Row_presentedGroupCopySmithTotalGramProgram P))).comp
      (present.fanout (some.fanout none))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask))

/-- The total Gram program computes the total Gram data. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialTotalGroupCopyGramProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialTotalGroupCopyGramProgram P nonAffine tables
      leftMask rightMask).run input =
      ((C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask).run input).map fun coset =>
        (C.product.officialCosetPairGramRowProgram P
          C.affine.basis).run
            (input, (coset,
              cosetAllGeneratorPairsProgram.run coset)) := by
  simp only [officialTotalGroupCopyGramProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run, optionIsSome_run,
    optionGetD_run, optionSome_run,
    constant_run, selectByBool_run]
  cases h : (C.officialTotalDirectProgram P G nonAffine tables
      leftMask rightMask).run input <;> simp

end SymPlGH.Bridge
