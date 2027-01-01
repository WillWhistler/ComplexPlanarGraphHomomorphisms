module

public import SymPlGH.Problem.Checkerboard.CheckerboardPlacedLiveCut
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidReplayBudget
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveReplayValue
public import SymPlGH.Problem.Checkerboard.CheckerboardCalibratedReplay
public import SymPlGH.Problem.ScopedOwnerOriginalLeaves

/-!
# The paid invariant on reachable checkerboard cuts

Each of the five move tags has the same successor obligation.
The terminal fold supplies the separate closing step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

universe u

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.TM2ThreadedListFold

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

abbrev Input_routeSReplayInvariant := FieldedNonzeroConnectedInput D.residuePalette
abbrev Bits_routeSReplayInvariant := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev RouteSReplayInvariant.trace (x : Input_routeSReplayInvariant D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open RouteSReplayInvariant
abbrev RouteSReplayInvariant.source (x : Input_routeSReplayInvariant D) := publicBlockFaceMap x.val.val.val.val.graph

local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Ledger" => ScalarLedger G k
local notation "Runtime" => State × ((CheckerboardMacroPlacement × CheckerboardCornerCalibrations G k) × Ledger)
local notation "LayoutBits" => prodBitEncoding checkerboardMacroPlacementBits (checkerboardCornerCalibrationBits G k)
local notation "RuntimeBits" =>
  prodBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)
      (prodBitEncoding (LayoutBits) (scalarLedgerBits G k))
local notation "Output" => optionBitEncoding (RuntimeBits)
local notation "Move" => Program (Option Runtime × FieldedCheckerboardStep) (Option Runtime)
  (prodBitEncoding (Output) fieldedCheckerboardStepBits) (Output)
local notation "Seed" => Program (Input_routeSReplayInvariant D) (Option Runtime) (Bits_routeSReplayInvariant D) (Output)
local notation "Scalar" => D.presentation.field.K
local notation "Live" => CheckerboardLiveReplayRead (G := G) (k := k) D kindBits kinds ports stencil route column
local notation
    "Last" => checkerboardClosedFoldWordOwnerCutProgram (G := G) (k := k) kindBits originalDecoderOccurrencesBits
  kinds ports (originalDecoderOwnerLetterProgram kindBits kinds stencil) (originalDecoderRouteProgram route) column

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  CheckerboardLiveReplayRead checkerboardClosedFoldWordOwnerCutProgram

/-- One physical placed cut on the actual trace and word state, with
the COPY and old-owner directories on that same placement. -/
structure RouteSPlacedCut (x : Input_routeSReplayInvariant D) (clock : ℕ) (state : Runtime) where
  active : clock < (trace D x).length
  cut : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩)
  placed : CheckerboardPlacedLiveCut kindBits kinds ports stencil route column D.residuePalette state.1 cut state.2.1.1
  ownerSites : Set placed.Site
  oldLanes : Set placed.Wire
  directories : CheckerboardPlacedCutDirectories kindBits kinds ports stencil route column D.residuePalette
    placed ownerSites oldLanes
  activeOwners : state.2.1.1.ActiveOwnerCensus state.1.2.1
  originalResidualOwners : directories.ownerSockets.ReadsOriginalResidualOwners
    (checkerboardNativeCouponCount ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val) state.1.2.1

/-- Executable replay and its maintained witnesses. Each local
transition reads the current trace tag, preserves the paid value,
and pays its increase in encoded size from an input-polynomial charge.
The corner calibrations and accumulated scalar are stored in that state.
The witness type can carry the local geometry used to prove the step. -/
structure RouteSLiveInvariant
    (scalar : ScalarLedger G k →* D.presentation.field.K)
    (entrance : Program (Input_routeSReplayInvariant D) (InitialPaidEntranceReport D) (Bits_routeSReplayInvariant D) (initialPaidEntranceReportBits D))
    (chartScale : D.presentation.field.K) where
  move : Move
  seed : Seed
  Carry : Input_routeSReplayInvariant D → ℕ → Runtime → Type u
  place : ∀ {x clock old}, Carry x clock old → RouteSPlacedCut (G := G)
      (k := k) D kindBits kinds ports stencil route column x clock old
  charge : Input_routeSReplayInvariant D → ℕ
  chargeCoefficient : ℕ
  chargeDegree : ℕ
  chargeBound : ∀ x, charge x ≤ chargeCoefficient*((Bits_routeSReplayInvariant D).size x+1)^chargeDegree
  start : ∀ x : Input_routeSReplayInvariant D, ∃ old : Runtime, seed.run x = some old ∧ (Live) x 0 old.1 ∧
    ∃ carried : Carry x 0 old,
      scalar old.2.2 * (place carried).placed.contract = residueValue D.residuePalette (entrance.run x).2.1.1
  entranceValue : ∀ x : Input_routeSReplayInvariant D, (fieldedOriginalEntranceDecodeProgram D chartScale).run
    (x,(entrance.run x).2.1.2,residueValue D.residuePalette (entrance.run x).2.1.1) =
      fieldedValue D.presentation x.val.val.val.val
  step : ∀ (tag : Fin 5) (x : Input_routeSReplayInvariant D) clock (live : clock+1 < (trace D x).length),
    let row := (trace D x).get ⟨clock,Nat.lt_of_succ_lt live⟩
    ∀ (cut : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 row),
      cut.physicalTag = tag →
      ∀ old : Runtime, fieldedCheckerboardReplayPrefix D move.run (seed.run x) x clock = some old →
        (Live) x clock old.1 → ∀ carried : Carry x clock old,
        ∃ (next : Runtime) (retained : Carry x (clock+1) next),
          move.run (some old,row) = some next ∧ (Live) x (clock+1) next.1 ∧
          (Output).size (some next) ≤ (Output).size (some old)+charge x ∧
          scalar old.2.2 * (place carried).placed.contract =
            scalar next.2.2 * (place retained).placed.contract
  finish : ∀ (old : Runtime) (step : FieldedCheckerboardStep) (dart origin : ℕ),
    step.2.1 = some (4,dart,origin) → foldedWhiteTerminalBitProgram.run step = true →
    (move.run (some old,step)).map Prod.fst = (Last).run (old.1,step)

namespace RouteSLiveInvariant

variable {D kindBits kinds ports stencil route column}
  {scalar : ScalarLedger G k →* D.presentation.field.K}
  {entrance : Program (Input_routeSReplayInvariant D) (InitialPaidEntranceReport D) (Bits_routeSReplayInvariant D) (initialPaidEntranceReportBits D)}
  {chartScale : D.presentation.field.K}
  (I : RouteSLiveInvariant D kindBits kinds ports stencil route column scalar entrance chartScale)

/-- Inhabitants name actual prefixes of the executable replay and
retain the local data on that cut. -/
def Reached (x : Input_routeSReplayInvariant D) (clock : ℕ) (old : Runtime) :=
  {_carried : I.Carry x clock old // fieldedCheckerboardReplayPrefix D I.move.run (I.seed.run x) x clock = some old}

/-- The value of the placed contraction at a reached cut. -/
def valueAt {x : Input_routeSReplayInvariant D} {clock : ℕ} {old : Runtime} (atCut : I.Reached x clock old) : Scalar :=
  (I.place atCut.val).placed.contract

end RouteSLiveInvariant
end SymPlGH.Record
