module

public import SymPlGH.Problem.BoundHostSlots
public import SymPlGH.Problem.Folded.FoldedWhiteHostInterval

/-!
# Splice the numbered host rows with typed occurrence slots

The costed splice keeps the actual old corner order and returns
the same branch of each surviving slot after the round trip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_savedHostSplice := natBitEncoding
abbrev SavedHostSplice.Step := fieldedCheckerboardStepBits
open SavedHostSplice
abbrev SavedHostSplice.Clock := prodBitEncoding Step N_savedHostSplice
abbrev RawSlot := sumBitEncoding checkerboardSocketPairBits N_savedHostSplice
abbrev RawWord := listBitEncoding RawSlot
abbrev RawHosts := listBitEncoding RawWord
private abbrev Word := boundHostWordBits
abbrev SavedHostSplice.Hosts := boundHostRosterBits
abbrev Input_savedHostSplice := prodBitEncoding Clock (prodBitEncoding N_savedHostSplice Hosts)

def spliceAddressesProgram :
    Program (List (List BoundHostSlot)) (List (List DegreeTwoHostSlot)) Hosts RawHosts :=
  mapFramedList (mapFramedList spliceAddressProgram)

def decodeSpliceRowsProgram :
    Program (List (List DegreeTwoHostSlot)) (List (List BoundHostSlot)) RawHosts Hosts :=
  mapFramedList (mapFramedList ofSpliceAddressProgram)

def spliceInputs :
    Program ((FieldedCheckerboardStep × ℕ) × (ℕ × List (List BoundHostSlot))) DegreeTwoHostRosterInput
      Input_savedHostSplice degreeTwoHostRosterInputBits := by
  let clock := projectFirst Clock (prodBitEncoding N_savedHostSplice Hosts)
  let data := projectSecond Clock (prodBitEncoding N_savedHostSplice Hosts)
  let next := twoMulAddOne.comp ((projectFirst N_savedHostSplice Hosts).comp data)
  let rows := spliceAddressesProgram.comp ((projectSecond N_savedHostSplice Hosts).comp data)
  exact clock.fanout (next.fanout rows)

/-- Replace the measured M2 host interval by its whole passage
occurrence address. -/
def degreeTwoStepBoundHostRosterProgram :
    Program ((FieldedCheckerboardStep × ℕ) × (ℕ × List (List BoundHostSlot))) (List (List BoundHostSlot)) Input_savedHostSplice Hosts :=
  decodeSpliceRowsProgram.comp (degreeTwoStepHostRosterProgram.comp spliceInputs)

end SymPlGH.Record
