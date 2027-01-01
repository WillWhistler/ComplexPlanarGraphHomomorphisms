module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls
public import SymPlGH.Problem.Initial.InitialDegreeTwoHostRoster
public import SymPlGH.Problem.Degree.DegreeTwoAddressedHostProgram

/-!
# Replace the ordered interval of the selected old host

The two original host controls locate the row and cut it in its
existing cyclic orientation. One word handle takes the place of
the absorbed interval. Other host rows are passed through.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_fieldedDegreeTwoForwardedHost := natBitEncoding
abbrev FieldedDegreeTwoForwardedHost.Step := fieldedCheckerboardStepBits
open FieldedDegreeTwoForwardedHost
abbrev FieldedDegreeTwoForwardedHost.Socket := checkerboardSocketPairBits
abbrev FieldedDegreeTwoForwardedHost.Slot := sumBitEncoding Socket N_fieldedDegreeTwoForwardedHost
abbrev FieldedDegreeTwoForwardedHost.Host := listBitEncoding Slot
abbrev FieldedDegreeTwoForwardedHost.Hosts := listBitEncoding Host
abbrev FieldedDegreeTwoForwardedHost.Controls := prodBitEncoding Slot (prodBitEncoding Slot N_fieldedDegreeTwoForwardedHost)
abbrev FieldedDegreeTwoForwardedHost.Clock := prodBitEncoding Step N_fieldedDegreeTwoForwardedHost

def spliceHostRow :
    Program ((DegreeTwoHostSlot × (DegreeTwoHostSlot × ℕ)) × List DegreeTwoHostSlot)
      (List DegreeTwoHostSlot) (prodBitEncoding Controls Host) Host := by
  let controls := projectFirst Controls Host
  let row := projectSecond Controls Host
  let incoming := (projectFirst Slot (prodBitEncoding Slot N_fieldedDegreeTwoForwardedHost)).comp controls
  let following := (projectFirst Slot N_fieldedDegreeTwoForwardedHost).comp ((projectSecond Slot (prodBitEncoding Slot N_fieldedDegreeTwoForwardedHost)).comp controls)
  let ref := (projectSecond Slot N_fieldedDegreeTwoForwardedHost).comp ((projectSecond Slot (prodBitEncoding Slot N_fieldedDegreeTwoForwardedHost)).comp controls)
  let owns := (rootWordHasPortProgram Slot).comp (incoming.fanout row)
  let opened := (degreeTwoPhysicalVisitsProgram Slot).comp (row.fanout incoming)
  let atFollow := (firstIndexFramedList Slot).comp (following.fanout opened)
  let tail := (dropVariableFramedList Slot).comp (atFollow.fanout opened)
  let new := (consFramedList Slot).comp (((sumInr Socket N_fieldedDegreeTwoForwardedHost).comp ref).fanout tail)
  exact (selectByBool Host).comp (owns.fanout (new.fanout row))

/-- The input of the host roster. -/
abbrev DegreeTwoHostRosterInput :=
  (FieldedCheckerboardStep × ℕ) × (ℕ × List (List DegreeTwoHostSlot))

/-- The bit encoding of `DegreeTwoHostRosterInput`. -/
abbrev degreeTwoHostRosterInputBits : BitEncoding DegreeTwoHostRosterInput :=
  prodBitEncoding Clock (prodBitEncoding N_fieldedDegreeTwoForwardedHost Hosts)

/-- Transfer one whole word to the clock's selected host row
using its two original physical corner marks. -/
def degreeTwoStepHostRosterProgram :
    Program DegreeTwoHostRosterInput (List (List DegreeTwoHostSlot)) degreeTwoHostRosterInputBits Hosts := by
  let input := projectFirst Clock (prodBitEncoding N_fieldedDegreeTwoForwardedHost Hosts)
  let rest := projectSecond Clock (prodBitEncoding N_fieldedDegreeTwoForwardedHost Hosts)
  let step := (projectFirst Step N_fieldedDegreeTwoForwardedHost).comp input
  let count := (projectSecond Step N_fieldedDegreeTwoForwardedHost).comp input
  let stamp (read : Program FieldedCheckerboardStep ℕ Step N_fieldedDegreeTwoForwardedHost) :=
    (sumInl Socket N_fieldedDegreeTwoForwardedHost).comp (checkerboardBlackSocketPairProgram.comp (count.fanout (read.comp step)))
  let incoming := stamp degreeTwoStepAnchorProgram
  let following := stamp degreeTwoStepFollowingHostProgram
  let ref := (projectFirst N_fieldedDegreeTwoForwardedHost Hosts).comp rest
  let hosts := (projectSecond N_fieldedDegreeTwoForwardedHost Hosts).comp rest
  exact (retainedWordRow spliceHostRow).comp ((incoming.fanout (following.fanout ref)).fanout hosts)

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

/-- The input of the measured host replay. -/
abbrev DegreeTwoMeasuredHostReplayInput (Name : Type) :=
  ((FieldedCheckerboardStep × ℕ) × List (List DegreeTwoHostSlot)) × MeasuredHostIntervalInput Name

/-- The bit encoding of `DegreeTwoMeasuredHostReplayInput Name`. -/
abbrev degreeTwoMeasuredHostReplayInputBits : BitEncoding (DegreeTwoMeasuredHostReplayInput Name) :=
  prodBitEncoding (prodBitEncoding Clock Hosts) (measuredHostIntervalBits encoding)

/-- Compute the forwarded word address by the two measured cuts.
The host splice reads the middle address of that same output table. -/
def degreeTwoStepMeasuredHostReplayProgram :
    Program (DegreeTwoMeasuredHostReplayInput Name) (AddressedWord × (ℕ × List (List DegreeTwoHostSlot)))
      (degreeTwoMeasuredHostReplayInputBits encoding) (prodBitEncoding addressedWordBits (prodBitEncoding N_fieldedDegreeTwoForwardedHost Hosts)) := by
  let side := prodBitEncoding Clock Hosts
  let input := measuredHostIntervalBits encoding
  let state := projectFirst side input
  let measured := (measuredHostIntervalProgram encoding).comp (projectSecond side input)
  let table := (projectFirst addressedWordBits (prodBitEncoding N_fieldedDegreeTwoForwardedHost (prodBitEncoding N_fieldedDegreeTwoForwardedHost N_fieldedDegreeTwoForwardedHost))).comp measured
  let cuts := (projectSecond addressedWordBits (prodBitEncoding N_fieldedDegreeTwoForwardedHost (prodBitEncoding N_fieldedDegreeTwoForwardedHost N_fieldedDegreeTwoForwardedHost))).comp measured
  let middle := ((projectFirst N_fieldedDegreeTwoForwardedHost N_fieldedDegreeTwoForwardedHost).comp (projectSecond N_fieldedDegreeTwoForwardedHost (prodBitEncoding N_fieldedDegreeTwoForwardedHost N_fieldedDegreeTwoForwardedHost))).comp cuts
  let old := (projectFirst Clock Hosts).comp state
  let hosts := (projectSecond Clock Hosts).comp state
  let replacement := degreeTwoStepHostRosterProgram.comp (old.fanout (middle.fanout hosts))
  exact table.fanout (middle.fanout replacement)

end SymPlGH.Record
