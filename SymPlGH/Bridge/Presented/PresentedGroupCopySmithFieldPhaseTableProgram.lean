module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithTotalPhaseTriples
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Official Smith input to a framed quadratic field table

The official fixed-product solver and complete phase-triple printer
are paired on the same physical planar input. On success the printed
generator words determine the square width, and the triples produce
the field polarization square and normalized generator phases. The
result stays optional: failed Smith solving has no phase table.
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

abbrev N_presentedGroupCopySmithFieldPhaseTableProgram := natBitEncoding
abbrev LN_presentedGroupCopySmithFieldPhaseTableProgram := listBitEncoding N_presentedGroupCopySmithFieldPhaseTableProgram
abbrev LLN_presentedGroupCopySmithFieldPhaseTableProgram := listBitEncoding LN_presentedGroupCopySmithFieldPhaseTableProgram
noncomputable abbrev E_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) := P.bitEncoding
noncomputable abbrev Triple_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) :=
  prodBitEncoding (E_presentedGroupCopySmithFieldPhaseTableProgram P) (prodBitEncoding (E_presentedGroupCopySmithFieldPhaseTableProgram P) (E_presentedGroupCopySmithFieldPhaseTableProgram P))
noncomputable abbrev Triples_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) :=
  listBitEncoding (Triple_presentedGroupCopySmithFieldPhaseTableProgram P)
noncomputable abbrev MaybeTriples (P : Presentation d) :=
  optionBitEncoding (Triples_presentedGroupCopySmithFieldPhaseTableProgram P)
noncomputable abbrev PresentedGroupCopySmithFieldPhaseTableProgram.MaybeCoset :=
  optionBitEncoding cosetEncoding
open PresentedGroupCopySmithFieldPhaseTableProgram
noncomputable abbrev FieldRow_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) :=
  listBitEncoding (E_presentedGroupCopySmithFieldPhaseTableProgram P)
noncomputable abbrev FieldRows_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) :=
  listBitEncoding (FieldRow_presentedGroupCopySmithFieldPhaseTableProgram P)
noncomputable abbrev PresentedGroupCopySmithFieldPhaseTableProgram.FieldTable (P : Presentation d) :=
  prodBitEncoding (FieldRows_presentedGroupCopySmithFieldPhaseTableProgram P) (FieldRow_presentedGroupCopySmithFieldPhaseTableProgram P)
noncomputable abbrev PresentedGroupCopySmithFieldPhaseTableProgram.MaybeFieldTable (P : Presentation d) :=
  optionBitEncoding (FieldTable P)
noncomputable abbrev Source_presentedGroupCopySmithFieldPhaseTableProgram (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P)
    (prodBitEncoding MaybeCoset (MaybeTriples P))

/-- Source-paid official field-table printer. The two costed
Smith subprograms run on the same input; duplicate solving remains
polynomial and introduces no choice-selected data. -/
noncomputable def FixedAffineProductPaletteCertificate.officialGroupCopyFieldPhaseTableProgram
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P)
      (Option (List (List P.K) × List P.K))
      (planeInputBitEncoding P) (MaybeFieldTable P) := by
  let In := Source_presentedGroupCopySmithFieldPhaseTableProgram P
  let options : Program _
      (Option CosetWord × Option (List (P.K × (P.K × P.K))))
      In (prodBitEncoding MaybeCoset (MaybeTriples P)) :=
    projectSecond (planeInputBitEncoding P)
      (prodBitEncoding MaybeCoset (MaybeTriples P))
  let cosetOption : Program _ (Option CosetWord) In MaybeCoset :=
    (projectFirst MaybeCoset (MaybeTriples P)).comp options
  let tripleOption : Program _
      (Option (List (P.K × (P.K × P.K))))
      In (MaybeTriples P) :=
    (projectSecond MaybeCoset (MaybeTriples P)).comp options
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome cosetEncoding).comp cosetOption
  let coset : Program _ CosetWord In cosetEncoding :=
    (optionGetD cosetEncoding (0, ([], []))).comp cosetOption
  let tail : Program _ (List ℕ × List (List ℕ))
      In (prodBitEncoding LN_presentedGroupCopySmithFieldPhaseTableProgram LLN_presentedGroupCopySmithFieldPhaseTableProgram) :=
    (projectSecond N_presentedGroupCopySmithFieldPhaseTableProgram (prodBitEncoding LN_presentedGroupCopySmithFieldPhaseTableProgram LLN_presentedGroupCopySmithFieldPhaseTableProgram)).comp coset
  let generators : Program _ (List (List ℕ)) In LLN_presentedGroupCopySmithFieldPhaseTableProgram :=
    (projectSecond LN_presentedGroupCopySmithFieldPhaseTableProgram LLN_presentedGroupCopySmithFieldPhaseTableProgram).comp tail
  let triples : Program _ (List (P.K × (P.K × P.K)))
      In (Triples_presentedGroupCopySmithFieldPhaseTableProgram P) :=
    (optionGetD (Triples_presentedGroupCopySmithFieldPhaseTableProgram P) []).comp tripleOption
  let table : Program _ (List (List P.K) × List P.K)
      In (FieldTable P) :=
    P.quadraticSmithPhaseTableProgram.comp
      (generators.fanout triples)
  let some : Program _ (Option (List (List P.K) × List P.K))
      In (MaybeFieldTable P) :=
    (optionSome (FieldTable P)).comp table
  let none : Program _ (Option (List (List P.K) × List P.K))
      In (MaybeFieldTable P) :=
    constant In (MaybeFieldTable P) none
  let dispatch : Program _ (Option (List (List P.K) × List P.K))
      In (MaybeFieldTable P) :=
    (selectByBool (MaybeFieldTable P)).comp
      (present.fanout (some.fanout none))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      ((C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask).fanout
       (C.officialTotalGroupCopyPhaseTripleProgram P nonAffine
        tables leftMask rightMask)))

/-- The field phase table program computes the field phase table of the input. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialGroupCopyFieldPhaseTableProgram_run
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) :
    (C.officialGroupCopyFieldPhaseTableProgram P nonAffine
      tables leftMask rightMask).run input =
      ((C.officialTotalDirectProgram P G nonAffine tables
        leftMask rightMask).run input).map fun coset =>
        P.quadraticSmithPhaseTableProgram.run
          (coset.2.2,
            ((C.officialTotalGroupCopyPhaseTripleProgram P
              nonAffine tables leftMask rightMask).run input).getD []) := by
  simp only [officialGroupCopyFieldPhaseTableProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run, optionIsSome_run,
    optionGetD_run, optionSome_run,
    constant_run, selectByBool_run]
  cases h : (C.officialTotalDirectProgram P G nonAffine tables
      leftMask rightMask).run input <;> simp

end SymPlGH.Bridge
