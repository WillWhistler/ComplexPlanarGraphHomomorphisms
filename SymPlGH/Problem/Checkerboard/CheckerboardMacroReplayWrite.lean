module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackOrders
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Commit a paid move with its macro placement

A measured cut produces a successor word state and an edit of its
placed region. The two replies are installed together. A rejected
preparation commits neither.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- The local incidence edit and the contact orders that it writes. -/
abbrev CheckerboardMacroReplayEdit := CheckerboardMacroRegionEdit × List CheckerboardMacroTrackOrder

/-- The bit encoding of `CheckerboardMacroReplayEdit`. -/
abbrev checkerboardMacroReplayEditBits : BitEncoding CheckerboardMacroReplayEdit :=
  prodBitEncoding checkerboardMacroRegionEditBits (listBitEncoding checkerboardMacroTrackOrderBits)

/-- A move can emit the placement on which its edit was measured. -/
abbrev checkerboardMacroReplayPreparedBits {Word : Type} (word : BitEncoding Word) :
    BitEncoding ((Word × CheckerboardMacroReplayEdit) × CheckerboardMacroPlacement) :=
  prodBitEncoding (prodBitEncoding word checkerboardMacroReplayEditBits) checkerboardMacroPlacementBits

/-- The charge of a macro replay edit. -/
def CheckerboardMacroReplayEdit.charge (edit : CheckerboardMacroReplayEdit) : ℕ :=
  edit.1.charge + checkerboardMacroTrackOrdersCharge edit.2

/-- Commit the new sockets before reading the new track positions.
The edited contact lists use the same sparse site names as the edit. -/
def checkerboardMacroReplayEditProgram :
    Program (CheckerboardMacroPlacement × CheckerboardMacroReplayEdit) CheckerboardMacroPlacement
      (prodBitEncoding checkerboardMacroPlacementBits checkerboardMacroReplayEditBits)
          checkerboardMacroPlacementBits := by
  let layout := projectFirst checkerboardMacroPlacementBits checkerboardMacroReplayEditBits
  let input := projectSecond checkerboardMacroPlacementBits checkerboardMacroReplayEditBits
  let orders := listBitEncoding checkerboardMacroTrackOrderBits
  let edit := (projectFirst checkerboardMacroRegionEditBits orders).comp input
  let rank := (projectSecond checkerboardMacroRegionEditBits orders).comp input
  let placed := checkerboardMacroPlacementReplaceProgram.comp (layout.fanout edit)
  exact checkerboardMacroTrackOrdersProgram.comp (placed.fanout rank)

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ}
  (kindBits : BitEncoding Kind)

local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WordBits" => checkerboardPaidWordStateBits G k a w cols kindBits
private abbrev Placement := checkerboardMacroPlacementBits
/-- The bit encoding of a macro replay edit. -/
abbrev checkerboardMacroReplayWriteEdit := checkerboardMacroReplayEditBits
private abbrev Step := fieldedCheckerboardStepBits

local notation "Runtime" => Word × CheckerboardMacroPlacement
local notation "RuntimeBits" => prodBitEncoding (WordBits) Placement
local notation "Prepared" => prodBitEncoding (WordBits) checkerboardMacroReplayWriteEdit
local notation "Cut" => prodBitEncoding (RuntimeBits) Step
local notation "OnLayout" => checkerboardMacroReplayPreparedBits (WordBits)
local notation "Written" => optionBitEncoding (RuntimeBits)

local notation "Preparation" => Program (Runtime × FieldedCheckerboardStep)
  (Option (Word × CheckerboardMacroReplayEdit)) (Cut) (optionBitEncoding (Prepared))

local notation "LayoutPreparation" => Program (Runtime × FieldedCheckerboardStep)
  (Option ((Word × CheckerboardMacroReplayEdit) × CheckerboardMacroPlacement)) (Cut) (optionBitEncoding (OnLayout))

local notation "CutWordLayout" => Program
  (Word × (Runtime × FieldedCheckerboardStep)) (Option (CheckerboardMacroReplayEdit × CheckerboardMacroPlacement))
  (prodBitEncoding (WordBits) (Cut)) (optionBitEncoding (prodBitEncoding checkerboardMacroReplayWriteEdit Placement))

section Dispatch

local notation "Reply" => optionBitEncoding (RuntimeBits)
local notation "Advance" => Program (Runtime × FieldedCheckerboardStep) (Option Runtime) (Cut) (Reply)

end Dispatch

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev InputBits := fieldedNonzeroConnectedInputBits D.residuePalette

end SymPlGH.Record
