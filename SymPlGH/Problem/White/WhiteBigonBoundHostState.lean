module

public import SymPlGH.Problem.White.WhiteBigonArchivedLayers
public import SymPlGH.Problem.ArchivedHostSlotOwnership
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# Install white-bigon layers in the shared live host state

Each new archive row has a distinct passage occurrence. The
outer row keeps the retained corner and the last saved product.
At an empty layer list the original central product stays live.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- The first pair names the archive length and original control
flags. The second pair gives the two selected live row positions. -/
abbrev WhiteBigonBoundHostInput (Strip : Type) :=
  ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × BoundHostState)) × WhiteBigonHostRecipe BoundHostSlot Strip

abbrev N_whiteBigonBoundHostState := natBitEncoding
abbrev Pair_whiteBigonBoundHostState := prodBitEncoding N_whiteBigonBoundHostState N_whiteBigonBoundHostState
private abbrev Alloc := prodBitEncoding Pair_whiteBigonBoundHostState Pair_whiteBigonBoundHostState
abbrev WhiteBigonBoundHostState.Meta := prodBitEncoding N_whiteBigonBoundHostState Pair_whiteBigonBoundHostState
open WhiteBigonBoundHostState
abbrev WhiteBigonBoundHostState.Slot := boundHostSlotBits
abbrev Row_whiteBigonBoundHostState := boundHostWordBits
abbrev WhiteBigonBoundHostState.Hosts := boundHostRosterBits
abbrev State_whiteBigonBoundHostState := boundHostStateBits
abbrev WhiteBigonBoundHostState.Store := hostOccurrenceStorageBits
abbrev WhiteBigonBoundHostState.Binds := listBitEncoding hostPassageBindingBits
abbrev IndexState := prodBitEncoding Pair_whiteBigonBoundHostState State_whiteBigonBoundHostState
abbrev WhiteBigonBoundHostState.Side := prodBitEncoding Meta IndexState
abbrev WhiteBigonBoundHostState.Sides := prodBitEncoding Row_whiteBigonBoundHostState Row_whiteBigonBoundHostState
abbrev WhiteBigonBoundHostState.Ends := prodBitEncoding Slot Slot

variable {Strip : Type} (stripBits : BitEncoding Strip)
  (word : Program Strip ℕ stripBits N_whiteBigonBoundHostState)

local notation "RawLayer" => prodBitEncoding Sides stripBits
local notation "Layer" => whiteBigonArchivedLayerBits stripBits
local notation "Layers" => listBitEncoding Layer
local notation "Recipe" => whiteBigonHostRecipeBits Slot stripBits
local notation "Input" => prodBitEncoding Side Recipe

/-- Replace precisely the two selected live rows, extend the
shared binding directory, and return the archived unary rows. -/
def whiteBigonBoundHostStateProgram :
    Program (WhiteBigonBoundHostInput Strip) (List (WhiteBigonArchivedLayer Strip) × BoundHostState)
      Input (prodBitEncoding Layers State_whiteBigonBoundHostState) := by
  let input := projectFirst Side Recipe
  let data := (projectFirst Meta IndexState).comp input
  let details := (projectSecond Meta IndexState).comp input
  let indices := (projectFirst Pair_whiteBigonBoundHostState State_whiteBigonBoundHostState).comp details
  let state := (projectSecond Pair_whiteBigonBoundHostState State_whiteBigonBoundHostState).comp details
  let storage := (projectFirst Store Hosts).comp state
  let hosts := (projectSecond Store Hosts).comp state
  let oldBindings := (projectSecond rootFringeDirectoryBits Binds).comp storage
  let passageBase := (lengthFramedList hostPassageBindingBits).comp oldBindings
  let ownerBase := (projectFirst N_whiteBigonBoundHostState Pair_whiteBigonBoundHostState).comp data
  let flags := (projectSecond N_whiteBigonBoundHostState Pair_whiteBigonBoundHostState).comp data
  let allocation := (ownerBase.fanout passageBase).fanout flags
  let recipe := projectSecond Side Recipe
  let saved := (whiteBigonArchivedLayersProgram stripBits word).comp (allocation.fanout recipe)
  let bindings := (mapFramedList (projectFirst hostPassageBindingBits
      (prodBitEncoding Sides (prodBitEncoding Row_whiteBigonBoundHostState stripBits)))).comp saved
  let entries := (appendFramedList hostPassageBindingBits).comp (oldBindings.fanout bindings)
  let nextStorage := ((projectFirst rootFringeDirectoryBits Binds).comp storage).fanout entries
  let ends := (projectFirst Ends (prodBitEncoding Sides (listBitEncoding RawLayer))).comp recipe
  let p := (projectFirst Slot Slot).comp ends
  let q := (projectSecond Slot Slot).comp ends
  let payload := (projectSecond Ends (prodBitEncoding Sides (listBitEncoding RawLayer))).comp recipe
  let base := (projectFirst Sides (listBitEncoding RawLayer)).comp payload
  let before := (projectFirst Row_whiteBigonBoundHostState Row_whiteBigonBoundHostState).comp base
  let after := (projectSecond Row_whiteBigonBoundHostState Row_whiteBigonBoundHostState).comp base
  let centre := (appendFramedList Slot).comp (((singletonFramedList Slot).comp p).fanout after)
  let initial := (appendFramedList Slot).comp (before.fanout centre)
  let length := (lengthFramedList Layer).comp saved
  let last := add.comp (passageBase.fanout (subtract.comp (length.fanout (constant Input N_whiteBigonBoundHostState 1))))
  let reference := (sumInr checkerboardSocketPairBits (sumBitEncoding N_whiteBigonBoundHostState N_whiteBigonBoundHostState)).comp ((sumInr N_whiteBigonBoundHostState N_whiteBigonBoundHostState).comp last)
  let noLayers := equal.comp (length.fanout (constant Input N_whiteBigonBoundHostState 0))
  let body := (selectByBool Row_whiteBigonBoundHostState).comp (noLayers.fanout (initial.fanout ((singletonFramedList Slot).comp reference)))
  let merged := (appendFramedList Slot).comp (((singletonFramedList Slot).comp q).fanout body)
  let retained := (eraseTwoFramedList Row_whiteBigonBoundHostState).comp (indices.fanout hosts)
  let nextHosts := (appendFramedList Row_whiteBigonBoundHostState).comp (retained.fanout ((singletonFramedList Row_whiteBigonBoundHostState).comp merged))
  exact saved.fanout (nextStorage.fanout nextHosts)

attribute [local irreducible] whiteBigonArchivedLayersProgram

end SymPlGH.Record
