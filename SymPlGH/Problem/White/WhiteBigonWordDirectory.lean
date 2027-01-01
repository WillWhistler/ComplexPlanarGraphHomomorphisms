module

public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
public import SymPlGH.Problem.White.WhiteBigonNativeReplay

/-!
# Pay for the selected signed words directly from the live directory

Each directed occurrence retains its original word address. Its
reverse shore payments come from the original two forward receipts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "F" => NativePassageFactors E
abbrev N_whiteBigonWordDirectory := natBitEncoding
abbrev WhiteBigonWordDirectory.Addresses := listBitEncoding N_whiteBigonWordDirectory
open WhiteBigonWordDirectory
abbrev Map_whiteBigonWordDirectory := numericCheckerboardMapBits
abbrev WhiteBigonWordDirectory.Contacts := listBitEncoding numericSweptContactBits

local notation "L" => scalarLedgerBits G k
local notation "T" => nativePassageFactorsBits G k
local notation "Rows" => listBitEncoding T
local notation "Bindings" => listBitEncoding (whiteBigonWordBindingBits G k)

/-- The bit encoding of `AddressedWord × List ℕ`, as pairs of `addressedWordBits` and `Addresses`. -/
abbrev whiteBigonWordDirectoryBits : BitEncoding (AddressedWord × List ℕ) :=
  prodBitEncoding addressedWordBits Addresses

/-- Read the projector and the two conjugate shore payments from one native word row. -/
def whiteBigonReverseWordFactorsProgram (left_mirror right_mirror : E →* E) :
    Program F (WhiteBigonWordFactors G k) T (whiteBigonWordFactorsBits G k) := by
  let packet := projectFirst L (prodBitEncoding L L)
  let passages := projectSecond L (prodBitEncoding L L)
  let left := (ledgerHomProgram left_mirror).comp (projectFirst L L)
  let right := (ledgerHomProgram right_mirror).comp (projectSecond L L)
  exact packet.fanout ((left.fanout right).comp passages)

def passageBindingProgram (left_mirror right_mirror : E →* E) (left right : E) :
    Program (List F × ℕ) (WhiteBigonWordBinding G k) (prodBitEncoding Rows N_whiteBigonWordDirectory) (whiteBigonWordBindingBits G k) :=
  let address := projectSecond Rows N_whiteBigonWordDirectory
  let tape := projectFirst Rows N_whiteBigonWordDirectory
  let read := (selectFramedListGetD T (1,(left,right))).comp (address.fanout tape)
  address.fanout ((whiteBigonReverseWordFactorsProgram left_mirror right_mirror).comp read)

/-- Make the complete directed binding row from the original
word table and the current occurrence directory. -/
def whiteBigonWordBindingsProgram (left_mirror right_mirror : E →* E) (left right : E) (menu : List F) :
    Program (AddressedWord × List ℕ) (List (WhiteBigonWordBinding G k))
      whiteBigonWordDirectoryBits Bindings :=
  let wordTable := projectFirst addressedWordBits Addresses
  let directory := projectSecond addressedWordBits Addresses
  let receipts := (nativePassageLedgerProgram left right menu).comp wordTable
  (retainedWordRow (passageBindingProgram left_mirror right_mirror left right)).comp (receipts.fanout directory)

/-- The bit encoding of `NumericCheckerboardMap × (List NumericSweptContact × (AddressedWord × List
    ℕ))`. -/
abbrev whiteBigonNativeWordReplayBits :
    BitEncoding (NumericCheckerboardMap × (List NumericSweptContact × (AddressedWord × List ℕ))) :=
  prodBitEncoding Map_whiteBigonWordDirectory (prodBitEncoding Contacts whiteBigonWordDirectoryBits)

/-- Produce the exact contact replay with the live word table, the
old occurrence directory and the original gate addresses as input. -/
def whiteBigonNativeReplayFromWordsProgram (left_mirror right_mirror : E →* E) (left right : E) (menu : List F) :
    Program (NumericCheckerboardMap × (List NumericSweptContact × (AddressedWord × List ℕ)))
      (List (WhiteBigonNativeReplayRow G k) × NumericCheckerboardMap) whiteBigonNativeWordReplayBits
      (prodBitEncoding (listBitEncoding (whiteBigonNativeReplayRowBits G k)) Map_whiteBigonWordDirectory) := by
  let before := projectFirst Map_whiteBigonWordDirectory (prodBitEncoding Contacts whiteBigonWordDirectoryBits)
  let payload := projectSecond Map_whiteBigonWordDirectory (prodBitEncoding Contacts whiteBigonWordDirectoryBits)
  let contacts := (projectFirst Contacts whiteBigonWordDirectoryBits).comp payload
  let words := (projectSecond Contacts whiteBigonWordDirectoryBits).comp payload
  let pay := (whiteBigonWordBindingsProgram left_mirror right_mirror left right menu).comp words
  exact (whiteBigonNativeReplayProgram left_mirror left right).comp (before.fanout (contacts.fanout pay))

end SymPlGH.Record
