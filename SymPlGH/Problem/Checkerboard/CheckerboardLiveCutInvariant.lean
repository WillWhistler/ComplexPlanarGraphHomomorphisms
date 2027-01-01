module

public import SymPlGH.Problem.Live.LiveHostLayoutOwnerRead
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoTypedCoreClock
public import SymPlGH.Problem.Checkerboard.CheckerboardBlackBigonEnteredClock
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoFringeControls
public import SymPlGH.Problem.Live.LiveRootBank
public import SymPlGH.Problem.RegionalRecipeArchive
public import SymPlGH.Core.Native.NativeWordAddressedExtension

public import SymPlGH.Problem.CompiledWordOwnerDecoderSeats
public import SymPlGH.Problem.DecoderOccurrenceAddresses
public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientRecord

/-!
# The live geometry and word tape of a paid checkerboard state
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Strip" => addressedWordStripRosterProgram kindBits originalDecoderOccurrencesBits kinds ports
  (originalDecoderOwnerLetterProgram kindBits kinds stencil) (originalDecoderRouteProgram route)

/-- A single interpretation of the printed state at its selected
core. The live hosts, previously archived owners and root bank
all read the same original occurrence names. -/
structure CheckerboardLiveCutRead (old : State)
    {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (cut : FieldedCheckerboardCutRead source well step) where
  size : ℕ
  words : WordDag ℕ size
  empty : Fin size
  births : ℕ
  splits : ℕ
  wordRead : old.1.words.1 = words.addressedWord
  emptyRead : old.1.emptyHandle = empty.val
  emptyNode : words.node empty = .empty
  edits : WordDag.EditTrace ℕ words births splits
  retiredSlots : List BoundHostSlot
  rawTrees : ℕ → SavedHostTree
  archive : ℕ → ProjectedHostTree
  live : ℕ → ProjectedHostTree
  base : Fin old.1.liveProjected.length → Fin cut.current.dartCount
  census : BoundHostArchiveCensus old.1.rawArchive old.1.boundHosts retiredSlots
  archivedTrees : ArchivedHostPhysicalRead old.1.rawArchive rawTrees
  archivedReferences : old.1.projectedArchive.map AddressedPostorder.rowReferences =
    old.1.rawArchive.map archivedHostRowReferences
  liveReferences : old.1.liveProjected.map AddressedPostorder.rowReferences =
    old.1.boundHosts.2.map (List.filterMap (savedHostOwnerNumber old.1.boundHosts.1))
  archiveRead : ProjectedHostArchiveRead old.1.projectedArchive archive
  liveRead : ProjectedLiveRowsRead old.1.liveProjected archive live
  faces : ProjectedLiveFaceRoster cut old.1.liveProjected.length live base
  rootBank : LiveRootBankRead cut old.1.roots old.1.boundHosts.1.1
  rootDecoders : RootRosterHasDecoder old.1.roots
  layouts : old.1.layouts.Fits old.1.boundHosts.1
  layoutOwners : old.1.layouts.ReadsOwnerNumbers old.1.boundHosts.1
  rootWords : ∀ h ∈ old.1.boundHosts.1.1.1, h < size
  registryWords : ∀ h ∈ old.1.registry, h < size
  liveFringes : ∀ i : Fin old.1.liveProjected.length, ∀ f ∈ (live i.val).originalFringes,
    old.1.boundHosts.1.1.read f.1 = some f.2
  liveStrips : ∀ i : Fin old.1.liveProjected.length, (live i.val).StripsBelow old.1.registry.length
  innerPaths : old.1.paths.1.StripsBelow old.1.registry.length
  outerPaths : old.1.outer.StripsBelow old.1.registry.length
  innerAligned : old.1.paths.1.1.length = old.1.paths.1.2.length
  outerAligned : old.1.outer.1.length = old.1.outer.2.length
  cornerDirectory : old.1.corners.length = source.dartCount
  cornerWords : ∀ h ∈ old.1.corners, h < size
  cornerCensus : ∀ flag ∈ step.1.2.map Prod.fst, flag < old.1.corners.length
  wordOwners : old.2.2.2.Reads ((Strip).run (old.2.2.1,old.1.words.1,(0,column))).1
  earlierOwners : RawOwnerTapeEarlier old.2.2.2.2
  regionalRecipes : old.2.1.1.1.1.UsesRegionalRecipes

/-- A numbered live cut retains the decoder addresses, room for a
fresh seat, and the aligned source and coefficient archive. -/
def CheckerboardLiveReplayRead {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) (kindBits : BitEncoding Kind) (kinds : StripColumnKinds Kind cols)
    (ports : Fin 2 ↪ Fin w) (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
    (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)
    (x : FieldedNonzeroConnectedInput D.residuePalette) (clock : ℕ) (old : State) : Prop :=
  let trace := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
  let source := publicBlockFaceMap x.val.val.val.val.graph
  (∃ (active : clock < trace.length)
    (cut : FieldedCheckerboardCutRead source x.val.property.1.1 (trace.get ⟨clock,active⟩)),
    Nonempty (CheckerboardLiveCutRead kindBits kinds ports stencil route column old cut)) ∧
  old.2.2.2.UsesDecoderSeats old.2.2.1 ∧
  DecoderOccurrenceAddresses old.2.2.1 ∧ old.2.2.1.length ≤ old.1.words.1.length ∧
  old.2.1.1.1.2.length = old.2.1.1.2.1.length ∧
  old.2.1.1.1.1.HasEarlierReferences ∧
  ∃ recipes, (terminalFoldedCoefficientRecordProgram kindBits column).run
    (old.2.1,old.1.words.1.length,old.2.2.2) = some recipes

set_option maxRecDepth 2900 in
/-- The black-bigon runner reads the shared host and root archive. -/
def CheckerboardLiveCutRead.blackBigon
    (old : State) {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (cut : FieldedCheckerboardCutRead source well step)
    (entered : CheckerboardLiveCutRead kindBits kinds ports stencil route column old cut) :
    CheckerboardBlackBigonEntryRead old.1 cut entered.size where
  used := entered.retiredSlots
  archive := entered.archive
  live := entered.live
  base := entered.base
  census := entered.census
  savedRefs := entered.archivedReferences
  liveRefs := entered.liveReferences
  savedRead := entered.archiveRead
  liveRead := entered.liveRead
  faces := entered.faces
  layouts := entered.layouts
  rootHandles := entered.rootWords
  decoderAligned := entered.innerAligned
  outerAligned := entered.outerAligned
  decoderPaths := entered.innerPaths
  outerPaths := entered.outerPaths
  cornerWords := entered.cornerWords
  cornerCensus := entered.cornerCensus
  liveStrips := entered.liveStrips
  fringe_names i f used := (List.getElem?_eq_some_iff.mp
    (RootFringeDirectory.word_at_binding (entered.liveFringes i f used))).1


variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_checkerboardLiveCutInvariant := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardLiveCutInvariant.trace (x : Input_checkerboardLiveCutInvariant D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open CheckerboardLiveCutInvariant
abbrev CheckerboardLiveCutInvariant.source (x : Input_checkerboardLiveCutInvariant D) := publicBlockFaceMap x.val.val.val.val.graph

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram degreeTwoStepRootCutsProgram
  checkerboardBlackSocketPair rootWordContainingPortProgram

set_option maxRecDepth 3100 in
/-- At any reached degree-two cut the selected COPY decoder is
read from the common original-coordinate root bank. -/
def CheckerboardLiveCutRead.degreeTwo
    (x : Input_checkerboardLiveCutInvariant D) (clock : ℕ) (active : clock < (trace D x).length)
    (cut : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (tag : cut.physicalTag = 0) (old : State)
    (entered : CheckerboardLiveCutRead kindBits kinds ports stencil route column old cut) :
    CheckerboardDegreeTwoEntryRead old.1 cut entered.size where
  used := entered.retiredSlots
  rawTrees := entered.rawTrees
  archive := entered.archive
  live := entered.live
  base := entered.base
  census := entered.census
  physical := entered.archivedTrees
  savedRefs := entered.archivedReferences
  liveRefs := entered.liveReferences
  savedRead := entered.archiveRead
  liveRead := entered.liveRead
  faces := entered.faces
  roots := entered.rootBank.contours
  rootLinear := entered.rootBank.distinct
  layouts := entered.layouts
  fringeWords _ value present :=
    entered.rootWords value.2 (List.mem_of_getElem? (RootFringeDirectory.word_at_binding present))
  decoderAligned := entered.innerAligned
  outerAligned := entered.outerAligned
  decoderPaths := entered.innerPaths
  outerPaths := entered.outerPaths
  cornerWords := entered.cornerWords
  cornerCensus := entered.cornerCensus
  liveStrips := entered.liveStrips
  liveFringes i f used := entered.rootWords f.2.2
    (List.mem_of_getElem? (RootFringeDirectory.word_at_binding (entered.liveFringes i f used)))
  centrePaid := by
    let z := if cut.colour.faceColour cut.dart then cut.dart else cut.current.rotation cut.dart
    let site := checkerboardBlackSocketPair old.1.negativeOffset
      (degreeTwoStepRootCutsProgram.run ((trace D x).get ⟨clock,active⟩)).1
    have flags := (fieldedEvenCheckerboardTraceProgram_degreeTwoFringeControls D.residuePalette
      x.val.val x.val.property.1 clock active cut tag cut.colour cut.faceRead).2.2
    have onSite : site.1 = (cut.origin z).val := by
      unfold site checkerboardBlackSocketPair
      exact congrArg Prod.fst flags
    have paid := entered.rootBank.copyWord z site onSite
    have shore : openedLeafShore site.1 =
        openedLeafShore (degreeTwoStepRootCutsProgram.run ((trace D x).get ⟨clock,active⟩)).1 := by
      unfold site checkerboardBlackSocketPair
      rfl
    simpa only [shore] using paid

end SymPlGH.Record

namespace SymPlGH.NativeOwner.WordDag

end SymPlGH.NativeOwner.WordDag
