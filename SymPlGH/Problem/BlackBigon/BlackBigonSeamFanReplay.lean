module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamReplayRead
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCornerReplay
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripDecoderReplay
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Replay both kinds of fan arm from the emitted black seam

The seam decoder uses the original flag, registry and source
address. The corner and decoder writes read the same anchored
physical fan before the root roster changes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackBigonSeamFanReplay := natBitEncoding
abbrev B_blackBigonSeamFanReplay := boolBitEncoding
abbrev BlackBigonSeamFanReplay.Names := listBitEncoding N_blackBigonSeamFanReplay
open BlackBigonSeamFanReplay
abbrev BlackBigonSeamFanReplay.Orders := listBitEncoding B_blackBigonSeamFanReplay
abbrev BlackBigonSeamFanReplay.Step := fieldedCheckerboardStepBits
abbrev BlackBigonSeamFanReplay.Clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N_blackBigonSeamFanReplay)
abbrev BlackBigonSeamFanReplay.WordState := prodBitEncoding addressedWordBits Names
abbrev Decoder := prodBitEncoding decoderStripPathsBits Orders
abbrev BlackBigonSeamFanReplay.Receipt := blackBigonStripReceiptBits
abbrev BlackBigonSeamFanReplay.Carry := prodBitEncoding WordState Decoder
abbrev Input_blackBigonSeamFanReplay := prodBitEncoding Clock (prodBitEncoding Receipt Carry)
abbrev BlackBigonSeamFanReplay.PathState := prodBitEncoding decoderStripPathsBits Names
abbrev BlackBigonSeamFanReplay.Positions := listBitEncoding (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
abbrev FanCarry := prodBitEncoding PathState Positions

/-- The input of the seam fan replay. -/
abbrev BlackBigonSeamFanReplayInput :=
  (FieldedCheckerboardStep × (RootRoster × ℕ)) ×
    (BlackBigonStripReceipt × ((AddressedWord × List ℕ) × (DecoderStripPaths × List Bool)))

/-- The output of the seam fan replay. -/
abbrev BlackBigonSeamFanReplayOutput :=
  (AddressedWord × List ℕ) × ((DecoderStripPaths × List ℕ) × List (ℕ × ℕ))

/-- The bit encoding of `BlackBigonSeamFanReplayOutput`, as pairs of `WordState` and `FanCarry`. -/
abbrev blackBigonSeamFanReplayOutputBits : BitEncoding BlackBigonSeamFanReplayOutput :=
  prodBitEncoding WordState FanCarry

def mateRegistryEntryProgram : Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ)
    (prodBitEncoding N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)) (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay) := by
  let base := projectFirst N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
  let entry := projectSecond N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
  let position := (projectFirst N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay).comp entry
  let flag := (projectSecond N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay).comp entry
  exact flag.fanout (add.comp (base.fanout position))

private theorem mateRegistryEntryProgram_run (base position flag : ℕ) :
    mateRegistryEntryProgram.run (base,position,flag) = (flag,base+position) := rfl

/-- Write one numbered registry row per live visit. The rows
refer to the one paid handle; their consecutive addresses retain
the names of the selected corner flags. -/
def registerCopyFanStripsProgram : Program ((ℕ × List ℕ) × (DecoderStripPaths × List ℕ))
    ((DecoderStripPaths × List ℕ) × List (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding N_blackBigonSeamFanReplay Names) PathState) FanCarry := by
  let extra := projectFirst (prodBitEncoding N_blackBigonSeamFanReplay Names) PathState
  let mate := (projectFirst N_blackBigonSeamFanReplay Names).comp extra
  let fan := (projectSecond N_blackBigonSeamFanReplay Names).comp extra
  let initial := projectSecond (prodBitEncoding N_blackBigonSeamFanReplay Names) PathState
  let registry := (projectSecond decoderStripPathsBits Names).comp initial
  let paths := (projectFirst decoderStripPathsBits Names).comp initial
  let indices := (enumerateFramedList N_blackBigonSeamFanReplay).comp fan
  let base := (lengthFramedList N_blackBigonSeamFanReplay).comp registry
  let positions := (retainedWordRow mateRegistryEntryProgram).comp (base.fanout indices)
  let newHandles := (retainedWordRow (projectFirst N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)).comp (mate.fanout fan)
  let extended := (appendFramedList N_blackBigonSeamFanReplay).comp (registry.fanout newHandles)
  exact (paths.fanout extended).fanout positions

/-- The registration program appends one copy of `handle` per fan flag to the decoder list and
    numbers the flags consecutively after the existing decoder entries. -/
theorem registerCopyFanStripsProgram_run (handle : ℕ) (fan : List ℕ) (decoder : DecoderStripPaths × List ℕ) :
    registerCopyFanStripsProgram.run ((handle,fan),decoder) =
      ((decoder.1,decoder.2 ++ fan.map (fun _ => handle)),
        fan.mapIdx (fun j flag => (flag,decoder.2.length+j))) := by
  simp only [registerCopyFanStripsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lengthFramedList_run,enumerateFramedList_run,retainedWordRow_run,appendFramedList_run]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,List.length_mapIdx]
  · intro j _ _
    simp only [List.getElem_map,List.getElem_mapIdx]
    exact mateRegistryEntryProgram_run _ _ _

abbrev BlackBigonSeamFanReplay.Fan := listBitEncoding physicalRootPortBits
abbrev BlackBigonSeamFanReplay.FanInput := prodBitEncoding (prodBitEncoding Fan Receipt) Carry

/-- The input of the physical copy fan replay. -/
abbrev PhysicalCopyFanReplayInput := (List DecoratedRootSlot × BlackBigonStripReceipt) ×
  ((AddressedWord × List ℕ) × (DecoderStripPaths × List Bool))

def signedMateAddressProgram : Program ℕ AddressedWordRow N_blackBigonSeamFanReplay addressedWordRowBits :=
  (constant N_blackBigonSeamFanReplay (optionBitEncoding (prodBitEncoding N_blackBigonSeamFanReplay B_blackBigonSeamFanReplay)) none).fanout
    ((constant N_blackBigonSeamFanReplay B_blackBigonSeamFanReplay true).fanout ((constant N_blackBigonSeamFanReplay B_blackBigonSeamFanReplay true).fanout ((Program.identity N_blackBigonSeamFanReplay).fanout (constant N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay 0))))

private theorem signedMateAddressProgram_run (old : ℕ) :
    signedMateAddressProgram.run old = (WordNode.dual old : WordNode ℕ ℕ).addressedRow := rfl

def copyFanNamesProgram (decoder : Bool) : Program (List DecoratedRootSlot) (List ℕ) Fan Names :=
  let keep := (ofFiniteDomain B_blackBigonSeamFanReplay B_blackBigonSeamFanReplay (fun flag => flag == decoder)).comp (projectFirst B_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
  (mapFramedList (projectSecond B_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)).comp (filterFramedList keep)

private theorem copyFanNamesProgram_run (decoder : Bool) (fan : List DecoratedRootSlot) :
    (copyFanNamesProgram decoder).run fan = (fan.filter (fun port => port.1 == decoder)).map Prod.snd := by
  first | rw [copyFanNamesProgram,Program.comp_run,mapFramedList_run,filterFramedList_run] | (rw [copyFanNamesProgram]; dsimp only; rw [Program.comp_run, mapFramedList_run, filterFramedList_run])
  rfl

set_option maxRecDepth 2200 in
/-- Append the reverse decoder and live-mate paths on one measured
COPY fan. A single original handle pays both kinds of arm. -/
def physicalCopyFanReplayProgram : Program PhysicalCopyFanReplayInput (Option BlackBigonSeamFanReplayOutput)
    FanInput (optionBitEncoding blackBigonSeamFanReplayOutputBits) := by
  let source := projectFirst (prodBitEncoding Fan Receipt) Carry
  let fan := (projectFirst Fan Receipt).comp source
  let receipt := (projectSecond Fan Receipt).comp source
  let position := prodBitEncoding N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
  let ledger := prodBitEncoding Names position
  let seam := (projectSecond liveHostProjectorMarkBits ledger).comp receipt
  let registry := (projectFirst Names position).comp seam
  let address := (projectFirst N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)).comp ((projectSecond Names position).comp seam)
  let holder := (selectOptionalFramedList N_blackBigonSeamFanReplay).comp (address.fanout registry)
  let original := (optionGetD N_blackBigonSeamFanReplay 0).comp holder
  let data := projectSecond (prodBitEncoding Fan Receipt) Carry
  let wordState := (projectFirst WordState Decoder).comp data
  let paths := (projectSecond WordState Decoder).comp data
  let words := (projectFirst addressedWordBits Names).comp wordState
  let old := (projectSecond addressedWordBits Names).comp wordState
  let oldPaths := (projectFirst decoderStripPathsBits Orders).comp paths
  let order := (projectSecond decoderStripPathsBits Orders).comp paths
  let mate := (lengthFramedList addressedWordRowBits).comp words
  let mateRow := (singletonFramedList addressedWordRowBits).comp (signedMateAddressProgram.comp original)
  let extended := (appendFramedList addressedWordRowBits).comp (words.fanout mateRow)
  let corners := (copyFanNamesProgram false).comp fan
  let decoders := (copyFanNamesProgram true).comp fan
  let placed := cornerFanStripReplayProgram.comp ((extended.fanout old).fanout (corners.fanout (mate.fanout order)))
  let bent := decoderFanStripReplayProgram.comp (decoders.fanout (oldPaths.fanout (registry.fanout original)))
  let finish := registerCopyFanStripsProgram.comp ((mate.fanout corners).fanout bent)
  let output := (optionSome blackBigonSeamFanReplayOutputBits).comp (placed.fanout finish)
  let bits := optionBitEncoding blackBigonSeamFanReplayOutputBits
  exact (selectByBool bits).comp (((optionIsSome N_blackBigonSeamFanReplay).comp holder).fanout (output.fanout (constant FanInput bits none)))

attribute [local irreducible] cornerFanStripReplayProgram decoderFanStripReplayProgram registerCopyFanStripsProgram

set_option maxRecDepth 2350 in
/-- The fan replay program replays the fan arms from the emitted receipt. -/
theorem physicalCopyFanReplayProgram_run (fan : List DecoratedRootSlot) (receipt : BlackBigonStripReceipt)
    (words : AddressedWord) (old : List ℕ) (paths : DecoderStripPaths) (oldFirst : List Bool) :
    let registry := receipt.2.1
    let decoders := (fan.filter Prod.fst).map Prod.snd
    let live := (fan.filter (fun p => !p.1)).map Prod.snd
    physicalCopyFanReplayProgram.run ((fan,receipt),(words,old),paths,oldFirst) =
      (registry[receipt.2.2.1]?).map (fun handle =>
        let bends := decoderFanStripReplayProgram.run (decoders,paths,registry,handle)
        (cornerFanStripReplayProgram.run ((words ++ [(WordNode.dual handle : WordNode ℕ ℕ).addressedRow],old),
          live,words.length,oldFirst),
        (bends.1,bends.2 ++ live.map (fun _ => words.length)),
        live.mapIdx (fun j flag => (flag,bends.2.length+j)))) := by
  intro registry decoders live
  simp only [physicalCopyFanReplayProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    selectOptionalFramedList_run,optionGetD_run,optionIsSome_run,optionSome_run,selectByBool_run,constant_run,
    copyFanNamesProgram_run,beq_false,beq_true,lengthFramedList_run,appendFramedList_run,singletonFramedList_run,
    signedMateAddressProgram_run,registerCopyFanStripsProgram_run]
  change _ = (registry[receipt.2.2.1]?).map _
  cases registry[receipt.2.2.1]? <;> rfl

/-- Select the black-bigon fan before the root roster changes and
replay its two kinds of arm at the original strip address. -/
def blackBigonSeamFanReplayProgram : Program BlackBigonSeamFanReplayInput
    (Option BlackBigonSeamFanReplayOutput) Input_blackBigonSeamFanReplay (optionBitEncoding blackBigonSeamFanReplayOutputBits) := by
  let clock := projectFirst Clock (prodBitEncoding Receipt Carry)
  let step := (projectFirst Step (prodBitEncoding rootRosterBits N_blackBigonSeamFanReplay)).comp clock
  let roots := (projectSecond Step (prodBitEncoding rootRosterBits N_blackBigonSeamFanReplay)).comp clock
  let rest := projectSecond Clock (prodBitEncoding Receipt Carry)
  let receipt := (projectFirst Receipt Carry).comp rest
  let carry := (projectSecond Receipt Carry).comp rest
  let position := prodBitEncoding N_blackBigonSeamFanReplay (prodBitEncoding N_blackBigonSeamFanReplay N_blackBigonSeamFanReplay)
  let ledger := prodBitEncoding Names position
  let mark := (projectFirst liveHostProjectorMarkBits ledger).comp receipt
  let fan := blackBigonOneStripFanProgram.comp ((mark.fanout ((projectFirst rootRosterBits N_blackBigonSeamFanReplay).comp roots)).fanout
    (step.fanout ((projectSecond rootRosterBits N_blackBigonSeamFanReplay).comp roots)))
  exact physicalCopyFanReplayProgram.comp ((fan.fanout receipt).fanout carry)

attribute [local irreducible] physicalCopyFanReplayProgram blackBigonOneStripCornerReplayProgram
  blackBigonOneStripDecoderReplayProgram blackBigonOneStripCornerFanProgram

attribute [local irreducible] blackBigonSeamFanReplayProgram

end SymPlGH.Record
