module

public import SymPlGH.Problem.Checkerboard.CheckerboardNumberedClosedFold
public import SymPlGH.Problem.Checkerboard.CheckerboardBlackLeafWordOwner
public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram
public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows

/-!
# Dispatch all paid cuts on the common numbered word state
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted

abbrev CheckerboardPaidWordReplay.Step := fieldedCheckerboardStepBits
open CheckerboardPaidWordReplay
abbrev CheckerboardPaidWordReplay.Numbered := numberedFoldedReplayOwnersBits
abbrev B_checkerboardPaidWordReplay := originalDecoderOccurrencesBits

section Retained

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev State_checkerboardPaidWordReplay := checkerboardReplayStateBits G k
abbrev CheckerboardPaidWordReplay.Measured := CheckerboardReplayState G k × NumberedFoldedReplayOwners
abbrev MeasuredBits := prodBitEncoding (State_checkerboardPaidWordReplay (G := G) (k := k)) Numbered
local notation "Core" => CheckerboardReplayState G k

def keepNumberedAtCut (core : CheckerboardReplayCutProgram G k) :
    Program (Measured (G := G) (k := k) × FieldedCheckerboardStep) (Option (Measured (G := G) (k := k)))
      (prodBitEncoding (MeasuredBits (G := G) (k := k)) Step) (optionBitEncoding (MeasuredBits (G := G) (k := k))) := by
  let data := projectFirst (MeasuredBits (G := G) (k := k)) Step
  let state := (projectFirst (State_checkerboardPaidWordReplay (G := G) (k := k)) Numbered).comp data
  let owners := (projectSecond (State_checkerboardPaidWordReplay (G := G) (k := k)) Numbered).comp data
  let paid := core.comp (state.fanout (projectSecond (MeasuredBits (G := G) (k := k)) Step))
  exact (mapOptionWithRetained (projectSecond (State_checkerboardPaidWordReplay (G := G) (k := k)) Numbered) default).comp
    (paid.fanout owners)

end Retained

/-- The state of the paid word replay. -/
abbrev CheckerboardPaidWordState (G : Type) [CommGroup G] (k : ℕ) (Kind : Type) (a w cols : ℕ) :=
  CheckerboardReplayState G k × NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols

/-- The bit encoding of `CheckerboardPaidWordState G k Kind a w cols`. -/
abbrev checkerboardPaidWordStateBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ)
    {Kind : Type} (a w cols : ℕ) (kindBits : BitEncoding Kind) :
    BitEncoding (CheckerboardPaidWordState G k Kind a w cols) :=
  prodBitEncoding (checkerboardReplayStateBits G k) (numberedWordReplayOwnersBits B_checkerboardPaidWordReplay kindBits)

/-- Programs performing one paid cut. -/
abbrev CheckerboardPaidWordCutProgram (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k a w cols : ℕ)
    {Kind : Type}
    (kindBits : BitEncoding Kind) :=
  Program (CheckerboardPaidWordState G k Kind a w cols × FieldedCheckerboardStep)
    (Option (CheckerboardPaidWordState G k Kind a w cols))
    (prodBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits) Step)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)

local notation "Paired" => CheckerboardPaidWordState G k Kind a w cols
local notation "Cut" => CheckerboardPaidWordCutProgram G k a w cols kindBits
local notation "Pair" => checkerboardPaidWordStateBits G k a w cols kindBits
local notation "Result" => optionBitEncoding (Pair)

variable (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)
  (turn : ScalarLedger G k →* ScalarLedger G k) (left right : ScalarLedger G k)
  (menu : List (NativePassageFactors (ScalarLedger G k)))
  (blackBigon whiteBigon : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) ×
      FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k × NumberedFoldedReplayOwners))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)
        fieldedCheckerboardStepBits)
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)))
  (blackLeaf : Program ((CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols) ×
      FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
      (blackLeafReplayOwnerTapeBits kindBits)) fieldedCheckerboardStepBits)
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) (blackLeafReplayOwnerTapeBits kindBits))))
  (openFold : CheckerboardPaidWordCutProgram G k a w cols kindBits)

local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation "Both" => checkerboardNumberedCommonWordCutProgram kindBits B_checkerboardPaidWordReplay kinds ports (Letter) (Route)
local notation "DegreeTwo" => checkerboardDegreeTwoReplayProgram turn left right menu
local notation "Close" => checkerboardClosedFoldWordOwnerCutProgram kindBits B_checkerboardPaidWordReplay kinds ports (Letter) (Route)

/-- Both ordinary bigons use the retained writer. The black leaf
adds its paid COPY suffix, and open and terminal folds use their
own receipt writers. -/
def checkerboardPaidWordBranches (column : Fin cols) : Fin 5 → Cut
  | ⟨0,_⟩ => Both (keepNumberedAtCut (DegreeTwo)) column
  | ⟨1,_⟩ => Both blackBigon column
  | ⟨2,_⟩ => checkerboardBlackLeafWordOwnerCutProgram kindBits B_checkerboardPaidWordReplay kinds ports (Letter) (Route) blackLeaf column
  | ⟨3,_⟩ => Both whiteBigon column
  | ⟨4,_⟩ =>
    let terminal := foldedWhiteTerminalBitProgram.comp (projectSecond (Pair) Step)
    (selectByBool (Result)).comp (terminal.fanout ((Close column).fanout openFold))

local notation "Branches" => checkerboardPaidWordBranches kindBits kinds ports stencil route
  turn left right menu blackBigon whiteBigon blackLeaf openFold

attribute [local irreducible] checkerboardDegreeTwoReplayProgram checkerboardDegreeTwoWordOwnerWriter
  checkerboardNumberedCommonWordCutProgram checkerboardClosedFoldWordOwnerCutProgram

variable (cuts : Fin 5 → CheckerboardPaidWordCutProgram G k a w cols kindBits)

/-- The program performing one paid move. -/
def checkerboardPaidWordMoveProgram :
    Program (Option Paired × FieldedCheckerboardStep) (Option Paired)
      (prodBitEncoding (Result) Step) (Result) :=
  fieldedCheckerboardMoveProgram (Result) (fun tag => bindOptionWithRetained (cuts tag) default) none

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardPaidWordReplay.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette

variable (seed : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (Option (CheckerboardPaidWordState G k Kind a w cols)) (Ibits D)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))

end SymPlGH.Record
