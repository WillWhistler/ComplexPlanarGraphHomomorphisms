module

public import SymPlGH.Problem.White.WhiteBigonHostRecipe
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Register the compact paid strips of a white bigon

The actual recipe assigns one fresh registry row to each layer
in the order of the paid contacts. The retained compact receipt
and both source coordinates occupy the row used by its unary
instruction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A paid strip and, when present, the source and target of
that exact contact in the measured coordinate order. -/
abbrev WhiteBigonStripRegistryRow (Strip Coordinate : Type) :=
  Strip × Option (Coordinate × Coordinate)

/-- A registered strip: its handle and its registry row. -/
abbrev RegisteredWhiteBigonStrip (Strip Coordinate : Type) := ℕ × WhiteBigonStripRegistryRow Strip Coordinate

abbrev N_whiteBigonStripRegistry := natBitEncoding

variable {Slot Strip Coordinate : Type} (slotBits : BitEncoding Slot) (stripBits : BitEncoding Strip)
  (coordinateBits : BitEncoding Coordinate)

/-- The bit encoding of `WhiteBigonStripRegistryRow Strip Coordinate`. -/
abbrev whiteBigonStripRegistryRowBits : BitEncoding (WhiteBigonStripRegistryRow Strip Coordinate) :=
  prodBitEncoding stripBits (optionBitEncoding (prodBitEncoding coordinateBits coordinateBits))

/-- The bit encoding of `RegisteredWhiteBigonStrip Strip Coordinate`. -/
abbrev registeredWhiteBigonStripBits : BitEncoding (RegisteredWhiteBigonStrip Strip Coordinate) :=
  prodBitEncoding N_whiteBigonStripRegistry (whiteBigonStripRegistryRowBits stripBits coordinateBits)

local notation "RegistryRow" => whiteBigonStripRegistryRowBits stripBits coordinateBits
local notation "Registered" => registeredWhiteBigonStripBits stripBits coordinateBits
local notation "Coordinates" => listBitEncoding (prodBitEncoding coordinateBits coordinateBits)
local notation "Setup" => prodBitEncoding N_whiteBigonStripRegistry Coordinates
local notation "Word" => listBitEncoding slotBits
local notation "Intervals" => prodBitEncoding Word Word
local notation "Ends" => prodBitEncoding slotBits slotBits
local notation "Layer" => prodBitEncoding Intervals stripBits
local notation "NewLayer" => prodBitEncoding Intervals Registered
local notation "Recipe" => whiteBigonHostRecipeBits slotBits stripBits
local notation "NewRecipe" => whiteBigonHostRecipeBits slotBits Registered

/-- This projection is the address written into the new unary
instruction. It reads the allocation recorded by the registry. -/
def registeredWhiteBigonStripAddressProgram :
    Program (RegisteredWhiteBigonStrip Strip Coordinate) ℕ Registered N_whiteBigonStripRegistry :=
  projectFirst N_whiteBigonStripRegistry RegistryRow

/-- Preserve the original strip when reading its old word. -/
def registeredWhiteBigonStripReceiptProgram :
    Program (RegisteredWhiteBigonStrip Strip Coordinate) Strip Registered stripBits :=
  (projectFirst stripBits (optionBitEncoding (prodBitEncoding coordinateBits coordinateBits))).comp
    (projectSecond N_whiteBigonStripRegistry RegistryRow)

def registerWhiteBigonLayerProgram :
    Program ((ℕ × List (Coordinate × Coordinate)) × (ℕ × ((List Slot × List Slot) × Strip)))
      ((List Slot × List Slot) × RegisteredWhiteBigonStrip Strip Coordinate)
      (prodBitEncoding Setup (prodBitEncoding N_whiteBigonStripRegistry Layer)) NewLayer := by
  let setup := projectFirst Setup (prodBitEncoding N_whiteBigonStripRegistry Layer)
  let layer := projectSecond Setup (prodBitEncoding N_whiteBigonStripRegistry Layer)
  let base := (projectFirst N_whiteBigonStripRegistry Coordinates).comp setup
  let coordinates := (projectSecond N_whiteBigonStripRegistry Coordinates).comp setup
  let step := (projectFirst N_whiteBigonStripRegistry Layer).comp layer
  let input := (projectSecond N_whiteBigonStripRegistry Layer).comp layer
  let intervals := (projectFirst Intervals stripBits).comp input
  let strip := (projectSecond Intervals stripBits).comp input
  let address := add.comp (base.fanout step)
  let ends := (selectOptionalFramedList (prodBitEncoding coordinateBits coordinateBits)).comp (step.fanout coordinates)
  exact intervals.fanout (address.fanout (strip.fanout ends))

variable {Entry : Type} (entryBits : BitEncoding Entry)

local notation "Registry" => listBitEncoding entryBits
local notation "Rows" => prodBitEncoding Registry Coordinates

/-- Append the exact original receipt and its source coordinates
to the paid strip registry, carrying the new row number in the
same recipe given to the archive syntax compiler. -/
def whiteBigonRegisterStripsProgram
    (store : Program (WhiteBigonStripRegistryRow Strip Coordinate) Entry
      (whiteBigonStripRegistryRowBits stripBits coordinateBits) entryBits) :
    Program ((List Entry × List (Coordinate × Coordinate)) ×
      WhiteBigonHostRecipe Slot Strip)
      (List Entry × WhiteBigonHostRecipe Slot (RegisteredWhiteBigonStrip Strip Coordinate))
      (prodBitEncoding Rows Recipe) (prodBitEncoding Registry NewRecipe) := by
  let data := projectFirst Rows Recipe
  let prior := (projectFirst Registry Coordinates).comp data
  let coordinates := (projectSecond Registry Coordinates).comp data
  let base := (lengthFramedList entryBits).comp prior
  let recipe := projectSecond Rows Recipe
  let ends := (projectFirst Ends (prodBitEncoding Intervals (listBitEncoding Layer))).comp recipe
  let body := (projectSecond Ends (prodBitEncoding Intervals (listBitEncoding Layer))).comp recipe
  let inner := (projectFirst Intervals (listBitEncoding Layer)).comp body
  let layers := (projectSecond Intervals (listBitEncoding Layer)).comp body
  let named := (indexedRetainedWordRow (registerWhiteBigonLayerProgram slotBits stripBits coordinateBits)).comp
    ((base.fanout coordinates).fanout layers)
  let row := store.comp ((projectSecond N_whiteBigonStripRegistry RegistryRow).comp (projectSecond Intervals Registered))
  let next := (appendFramedList entryBits).comp (prior.fanout ((mapFramedList row).comp named))
  exact next.fanout (ends.fanout (inner.fanout named))

end SymPlGH.Record
