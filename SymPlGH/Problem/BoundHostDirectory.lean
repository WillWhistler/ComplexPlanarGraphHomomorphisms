module

public import SymPlGH.Problem.BoundHostSlots
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Read root fringes and whole host passages by their own names

The pure directory is the existing paired list of word handles and
shore labels. A whole passage records its owner recipe, ordered word,
and the opening and closing flags of its originating edit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A directory of root fringes: handles and side bits. -/
abbrev RootFringeDirectory := List ℕ × List Bool

/-- The bit encoding of `RootFringeDirectory`. -/
abbrev rootFringeDirectoryBits : BitEncoding RootFringeDirectory :=
  prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding boolBitEncoding)

/-- The payload is (owner recipe, input word) followed by the
folded-petal bit and the two original host flags. -/
abbrev HostPassageBinding := (ℕ × ℕ) × (Bool × (ℕ × ℕ))

/-- The bit encoding of `HostPassageBinding`. -/
abbrev hostPassageBindingBits : BitEncoding HostPassageBinding :=
  let pair := prodBitEncoding natBitEncoding natBitEncoding
  prodBitEncoding pair (prodBitEncoding boolBitEncoding pair)

/-- The storage of host occurrences: the fringe directory and the passage bindings. -/
abbrev HostOccurrenceStorage := RootFringeDirectory × List HostPassageBinding

/-- The bit encoding of `HostOccurrenceStorage`. -/
abbrev hostOccurrenceStorageBits : BitEncoding HostOccurrenceStorage :=
  prodBitEncoding rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)

/-- A bound host occurrence: a fringe or a passage. -/
abbrev BoundHostOccurrence := (Bool × ℕ) ⊕ HostPassageBinding

/-- The bit encoding of `BoundHostOccurrence`. -/
abbrev boundHostOccurrenceBits : BitEncoding BoundHostOccurrence :=
  sumBitEncoding (prodBitEncoding boolBitEncoding natBitEncoding) hostPassageBindingBits

namespace RootFringeDirectory

/-- Read the shore and the saved input word at their common index. -/
def read (directory : RootFringeDirectory) (index : ℕ) : Option (Bool × ℕ) :=
  directory.2[index]?.bind fun side => directory.1[index]?.map (side, ·)

/-- Append a fringe to the directory. -/
def append (directory : RootFringeDirectory) (side : Bool) (handle : ℕ) : RootFringeDirectory :=
  (directory.1 ++ [handle], directory.2 ++ [side])

end RootFringeDirectory

namespace HostOccurrenceStorage

/-- A corner has no saved binding. Both non-corner kinds retain
their own branch even after their payloads are read. -/
def read (storage : HostOccurrenceStorage) : BoundHostSlot → Option BoundHostOccurrence
  | .inl _ => none
  | .inr (.inl index) => (RootFringeDirectory.read storage.1 index).map Sum.inl
  | .inr (.inr index) => storage.2[index]?.map Sum.inr

/-- Append a passage binding to the storage. -/
def appendPassage (storage : HostOccurrenceStorage) (passage : HostPassageBinding) : HostOccurrenceStorage :=
  (storage.1,storage.2 ++ [passage])

/-- After appending a passage, the next passage slot reads that passage. -/
@[simp] theorem read_appendPassage_atNext (storage : HostOccurrenceStorage) (passage : HostPassageBinding) :
    (storage.appendPassage passage).read (BoundHostSlot.passage storage.2.length) = some (.inr passage) := by
  simp [read,appendPassage]

end HostOccurrenceStorage

abbrev N_boundHostDirectory := natBitEncoding
abbrev B_boundHostDirectory := boolBitEncoding
abbrev BoundHostDirectory.Names := listBitEncoding N_boundHostDirectory
open BoundHostDirectory
abbrev BoundHostDirectory.Tags := listBitEncoding B_boundHostDirectory
abbrev BoundHostDirectory.Fringe := prodBitEncoding B_boundHostDirectory N_boundHostDirectory
abbrev BoundHostDirectory.Root := rootFringeDirectoryBits
abbrev BoundHostDirectory.Owner := hostPassageBindingBits
abbrev BoundHostDirectory.Owners := listBitEncoding Owner
abbrev BoundHostDirectory.Storage := hostOccurrenceStorageBits

/-- Store a paid host passage at the end of its own directory. -/
def appendHostPassageBindingProgram : Program (HostOccurrenceStorage × HostPassageBinding)
    HostOccurrenceStorage (prodBitEncoding Storage Owner) Storage := by
  let storage := projectFirst Storage Owner
  let root := (projectFirst Root Owners).comp storage
  let host := (projectSecond Root Owners).comp storage
  let passage := (singletonFramedList Owner).comp (projectSecond Storage Owner)
  exact root.fanout ((appendFramedList Owner).comp (host.fanout passage))

/-- A newly paid decoder extends both of its parallel root tables. -/
def appendRootFringeBindingProgram : Program (RootFringeDirectory × (Bool×ℕ))
    RootFringeDirectory (prodBitEncoding Root Fringe) Root := by
  let storage := projectFirst Root Fringe
  let labels := projectSecond Root Fringe
  let words := (projectFirst Names Tags).comp storage
  let tags := (projectSecond Names Tags).comp storage
  let newWord := (singletonFramedList N_boundHostDirectory).comp ((projectSecond B_boundHostDirectory N_boundHostDirectory).comp labels)
  let newTag := (singletonFramedList B_boundHostDirectory).comp ((projectFirst B_boundHostDirectory N_boundHostDirectory).comp labels)
  exact ((appendFramedList N_boundHostDirectory).comp (words.fanout newWord)).fanout
    ((appendFramedList B_boundHostDirectory).comp (tags.fanout newTag))

/-- Replay one lookup in the actual two root-fringe tables. -/
def rootFringeOccurrenceProgram : Program (ℕ × RootFringeDirectory) (Option (Bool×ℕ))
    (prodBitEncoding N_boundHostDirectory Root) (optionBitEncoding Fringe) := by
  let input := prodBitEncoding N_boundHostDirectory Root
  let index := projectFirst N_boundHostDirectory Root
  let stored := projectSecond N_boundHostDirectory Root
  let shore := (selectOptionalFramedList B_boundHostDirectory).comp (index.fanout ((projectSecond Names Tags).comp stored))
  let word := (selectOptionalFramedList N_boundHostDirectory).comp (index.fanout ((projectFirst Names Tags).comp stored))
  let both := ofFiniteDomain (prodBitEncoding B_boundHostDirectory B_boundHostDirectory) B_boundHostDirectory (fun pair => pair.1 && pair.2)
  let present := both.comp (((optionIsSome B_boundHostDirectory).comp shore).fanout ((optionIsSome N_boundHostDirectory).comp word))
  let values := ((optionGetD B_boundHostDirectory false).comp shore).fanout ((optionGetD N_boundHostDirectory 0).comp word)
  let result := optionBitEncoding Fringe
  exact (selectByBool result).comp
    (present.fanout (((optionSome Fringe).comp values).fanout (constant input result none)))

/-- The root fringe occurrence program returns `directory.read index`. -/
theorem rootFringeOccurrenceProgram_run (directory : RootFringeDirectory) (index : ℕ) :
    rootFringeOccurrenceProgram.run (index,directory) = directory.read index := by
  cases side : directory.2[index]? <;> cases word : directory.1[index]? <;>
    simp [rootFringeOccurrenceProgram,RootFringeDirectory.read,Program.comp_run,Program.fanout_run,
      selectOptionalFramedList_run,side,word]

abbrev BoundHostDirectory.Target := optionBitEncoding boundHostOccurrenceBits
abbrev Key_boundHostDirectory := prodBitEncoding B_boundHostDirectory N_boundHostDirectory
abbrev BoundHostDirectory.Word := boundHostSlotBits

def BoundHostDirectory.slotKey : Program BoundHostSlot (Option (Bool×ℕ)) Word (optionBitEncoding Key_boundHostDirectory) :=
  let key (side : Bool) := (optionSome Key_boundHostDirectory).comp ((constant N_boundHostDirectory B_boundHostDirectory side).fanout (Program.identity N_boundHostDirectory))
  twoWaySumProgram (constant checkerboardSocketPairBits (optionBitEncoding Key_boundHostDirectory) none) (twoWaySumProgram (key false) (key true))

/-- Resolve a printed host slot through its own occurrence
directory, retaining the kind of input and every saved owner field. -/
def boundHostOccurrenceProgram : Program (HostOccurrenceStorage × BoundHostSlot) (Option BoundHostOccurrence)
    (prodBitEncoding Storage Word) Target := by
  let input := prodBitEncoding Storage Word
  let directory := projectFirst Storage Word
  let key := slotKey.comp (projectSecond Storage Word)
  let decoded := (optionGetD Key_boundHostDirectory (false,0)).comp key
  let passage := (projectFirst B_boundHostDirectory N_boundHostDirectory).comp decoded
  let index := (projectSecond B_boundHostDirectory N_boundHostDirectory).comp decoded
  let root := (projectFirst Root Owners).comp directory
  let host := (projectSecond Root Owners).comp directory
  let fringeRead := (mapOptionProgram (sumInl Fringe Owner) (false,0)).comp
    (rootFringeOccurrenceProgram.comp (index.fanout root))
  let hostRead := (mapOptionProgram (sumInr Fringe Owner) ((0,0),false,0,0)).comp
    ((selectOptionalFramedList Owner).comp (index.fanout host))
  let found := (selectByBool Target).comp (passage.fanout (hostRead.fanout fringeRead))
  exact (selectByBool Target).comp
    (((optionIsSome Key_boundHostDirectory).comp key).fanout (found.fanout (constant input Target none)))

end SymPlGH.Record
