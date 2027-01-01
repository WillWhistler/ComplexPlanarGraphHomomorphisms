module

public import SymPlGH.Problem.BoundHostDirectory
public import SymPlGH.Problem.SavedHostSplice
public import SymPlGH.Problem.Degree.DegreeTwoMeasuredWordTransfer

/-!
# Save the whole measured degree-two host passage

The ordered input word is taken from the measured interval writer.
The new host slot names the binding of that input and its paid owner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- The bound host state. -/
abbrev BoundHostState := HostOccurrenceStorage × List (List BoundHostSlot)

/-- The bit encoding of `BoundHostState`, as pairs of `hostOccurrenceStorageBits` and
    `boundHostRosterBits`. -/
abbrev boundHostStateBits : BitEncoding BoundHostState :=
  prodBitEncoding hostOccurrenceStorageBits boundHostRosterBits

abbrev N_measuredHostOccurrenceReplay := natBitEncoding
abbrev B_measuredHostOccurrenceReplay := boolBitEncoding
abbrev MeasuredHostOccurrenceReplay.Step := fieldedCheckerboardStepBits
open MeasuredHostOccurrenceReplay
abbrev MeasuredHostOccurrenceReplay.Clock := prodBitEncoding Step N_measuredHostOccurrenceReplay
abbrev MeasuredHostOccurrenceReplay.Storage := hostOccurrenceStorageBits
abbrev MeasuredHostOccurrenceReplay.Hosts := boundHostRosterBits
abbrev State_measuredHostOccurrenceReplay := boundHostStateBits
abbrev MeasuredHostOccurrenceReplay.Owners := listBitEncoding hostPassageBindingBits
private abbrev Pair := prodBitEncoding N_measuredHostOccurrenceReplay N_measuredHostOccurrenceReplay

/-- The input of the bound host replay. -/
abbrev DegreeTwoBoundHostReplayInput (Name : Type) :=
  ((FieldedCheckerboardStep × ℕ) × (ℕ × BoundHostState)) × MeasuredHostIntervalInput Name

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

/-- The bit encoding of `DegreeTwoBoundHostReplayInput Name`. -/
abbrev degreeTwoBoundHostReplayInputBits : BitEncoding (DegreeTwoBoundHostReplayInput Name) :=
  prodBitEncoding (prodBitEncoding Clock (prodBitEncoding N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay)) (measuredHostIntervalBits encoding)

/-- The measured interval editor supplies the saved word handle.
The owner recipe is the already placed operator at those two flags. -/
def degreeTwoStepBoundHostReplayProgram : Program (DegreeTwoBoundHostReplayInput Name)
    (AddressedWord × BoundHostState) (degreeTwoBoundHostReplayInputBits encoding)
    (prodBitEncoding addressedWordBits State_measuredHostOccurrenceReplay) := by
  let side := prodBitEncoding Clock (prodBitEncoding N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay)
  let placed := projectFirst side (measuredHostIntervalBits encoding)
  let control := (projectFirst Clock (prodBitEncoding N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay)).comp placed
  let step := (projectFirst Step N_measuredHostOccurrenceReplay).comp control
  let data := (projectSecond Clock (prodBitEncoding N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay)).comp placed
  let owner := (projectFirst N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay).comp data
  let old := (projectSecond N_measuredHostOccurrenceReplay State_measuredHostOccurrenceReplay).comp data
  let store := (projectFirst Storage Hosts).comp old
  let hosts := (projectSecond Storage Hosts).comp old
  let index := (lengthFramedList hostPassageBindingBits).comp ((projectSecond rootFringeDirectoryBits Owners).comp
      store)
  let read := (measuredHostIntervalProgram encoding).comp (projectSecond side (measuredHostIntervalBits encoding))
  let words := (projectFirst addressedWordBits (prodBitEncoding N_measuredHostOccurrenceReplay (prodBitEncoding N_measuredHostOccurrenceReplay N_measuredHostOccurrenceReplay))).comp read
  let cuts := (projectSecond addressedWordBits (prodBitEncoding N_measuredHostOccurrenceReplay (prodBitEncoding N_measuredHostOccurrenceReplay N_measuredHostOccurrenceReplay))).comp read
  let middle := ((projectFirst N_measuredHostOccurrenceReplay N_measuredHostOccurrenceReplay).comp (projectSecond N_measuredHostOccurrenceReplay (prodBitEncoding N_measuredHostOccurrenceReplay N_measuredHostOccurrenceReplay))).comp cuts
  let flags := (degreeTwoStepAnchorProgram.comp step).fanout (degreeTwoStepFollowingHostProgram.comp step)
  let prov := (constant (degreeTwoBoundHostReplayInputBits encoding) B_measuredHostOccurrenceReplay false).fanout flags
  let payload := (owner.fanout middle).fanout prov
  let keep := appendHostPassageBindingProgram.comp (store.fanout payload)
  let newHosts := degreeTwoStepBoundHostRosterProgram.comp (control.fanout (index.fanout hosts))
  exact words.fanout (keep.fanout newHosts)

attribute [local irreducible] measuredHostIntervalProgram degreeTwoStepBoundHostRosterProgram

end SymPlGH.Record

namespace PlanarHom.MultiGraph.OrderedRedexCollar

open PlanarHom.MultiGraph Kasteleyn PlaneDrawing SymPlGH SymPlGH.NativeOwner SymPlGH SymPlGH.Record
open SymPlGH.Record.BoundHostSlot

variable {V E : Type} {G : MultiGraph V E} {drawing : PlaneDrawing G}
  {redex common : SelectedSubgraph G} {site : Dart E → Plane} {filled region : Set Plane}
  (C : OrderedRedexCollar drawing redex common site filled region)

end PlanarHom.MultiGraph.OrderedRedexCollar
