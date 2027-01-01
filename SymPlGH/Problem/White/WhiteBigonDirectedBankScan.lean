module

public import SymPlGH.Problem.Original.OriginalCarrierDirections
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.AttachedArcComplement
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import Mathlib.Data.Fintype.Sort
public import SymPlGH.Problem.White.WhiteBigonStraddlerScan
public import SymPlGH.Problem.Fielded.FieldedChronologicalWhiteBigonContact
/-!
# Read white-bigon contact addresses from the directed bank rosters

The forward address comes from the current published mate row and
physical direction bits. The two labelled banks use that same row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev WhiteBigonDirectedBankScan.Names := listBitEncoding natBitEncoding
open WhiteBigonDirectedBankScan
abbrev Bits_whiteBigonDirectedBankScan := listBitEncoding boolBitEncoding
abbrev Gate_whiteBigonDirectedBankScan := prodBitEncoding natBitEncoding natBitEncoding
abbrev RightGate := prodBitEncoding Names Gate_whiteBigonDirectedBankScan

/-- Current orientation bits, right-bank marks and selected gate,
together with the ordered original left-bank marks. -/
abbrev WhiteBigonDirectedBanks := (List Bool × (List ℕ × SweptWireAddress)) × List ℕ

/-- The bit encoding of `WhiteBigonDirectedBanks`. -/
abbrev whiteBigonDirectedBanksBits : BitEncoding WhiteBigonDirectedBanks :=
  prodBitEncoding (prodBitEncoding Bits_whiteBigonDirectedBankScan RightGate) Names

/-- Select the straddlers and print the original forward edge names,
using only the same original mate and orientation rows. -/
def whiteBigonDirectedBankScanProgram :
    Program (List ℕ × WhiteBigonDirectedBanks) (List NumericSweptContact)
      (prodBitEncoding Names whiteBigonDirectedBanksBits) (listBitEncoding numericSweptContactBits) := by
  let mates := projectFirst Names whiteBigonDirectedBanksBits
  let rows := projectSecond Names whiteBigonDirectedBanksBits
  let directions := (projectFirst (prodBitEncoding Bits_whiteBigonDirectedBankScan RightGate) Names).comp rows
  let flags := (projectFirst Bits_whiteBigonDirectedBankScan RightGate).comp directions
  let right := (projectSecond Bits_whiteBigonDirectedBankScan RightGate).comp directions
  let left := (projectSecond (prodBitEncoding Bits_whiteBigonDirectedBankScan RightGate) Names).comp rows
  let forward := originalCarrierForwardFlagsProgram.comp (mates.fanout flags)
  exact whiteBigonStraddlerRequestsProgram.comp ((mates.fanout (forward.fanout right)).fanout left)

namespace FieldedCheckerboardCutRead

open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization unitInterval

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
