module

public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageLedger
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Statement.ScalarLedgerBitBounds
public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Evaluate the three passage receipts at each original word address

Each printed word consumes at most two earlier receipt rows. The
length of a receipt is bounded in the depth of the table, even if
the referent's expanded signed word is much larger.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open scoped BigOperators Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Σw" => NativePassageFactors E
abbrev N_nativePassageLedgerProgram := natBitEncoding
abbrev B_nativePassageLedgerProgram := boolBitEncoding
abbrev NativePassageLedgerProgram.Letter := prodBitEncoding N_nativePassageLedgerProgram B_nativePassageLedgerProgram
open NativePassageLedgerProgram

/-- The bit encoding of `NativePassageFactors (ScalarLedger G k)`. -/
abbrev nativePassageFactorsBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (NativePassageFactors (ScalarLedger G k)) :=
  prodBitEncoding (scalarLedgerBits G k) (prodBitEncoding (scalarLedgerBits G k) (scalarLedgerBits G k))

local notation "L" => scalarLedgerBits G k
local notation "T" => nativePassageFactorsBits G k
local notation "Rows" => listBitEncoding T
local notation "Read" => prodBitEncoding Rows addressedWordRowBits

def passageLedgerCatProgram (left right : E) : Program (Σw × Σw) Σw (prodBitEncoding T T) T := by
  let input := prodBitEncoding T T
  let a := projectFirst T T
  let b := projectSecond T T
  let project := projectFirst L (prodBitEncoding L L)
  let x := project.comp a
  let y := project.comp b
  let shores := projectSecond L (prodBitEncoding L L)
  let leftA := (projectFirst L L).comp (shores.comp a)
  let leftB := (projectFirst L L).comp (shores.comp b)
  let rightA := (projectSecond L L).comp (shores.comp a)
  let rightB := (projectSecond L L).comp (shores.comp b)
  let shore (w : E) (first second : Program (Σw × Σw) E input L) :=
    fixedLedgerProduct input [constant input L w,x,y,x,second,first,y]
  exact (multiplyLedgerProgram.comp (x.fanout y)).fanout
    ((shore left leftA leftB).fanout (shore right rightA rightB))

/-- Append exactly one receipt row at the next printed address. -/
def nativePassageLedgerStep (left right : E) (menu : List Σw) :
    Program (List Σw × AddressedWordRow) (List Σw) Read Rows := by
  let old := projectFirst Rows addressedWordRowBits
  let item := projectSecond Rows addressedWordRowBits
  let names := optionBitEncoding Letter
  let leaf := (projectFirst names WordCursor.cursorRowBits).comp item
  let label := (projectFirst N_nativePassageLedgerProgram B_nativePassageLedgerProgram).comp ((optionGetD Letter (0,false)).comp leaf)
  let blank : Σw := (1,(left,right))
  let menuRead := (selectFramedListGetD T blank).comp (label.fanout (constant Read Rows menu))
  let leafRead := (selectByBool T).comp (((optionIsSome Letter).comp leaf).fanout
    (menuRead.fanout (constant Read T blank)))
  let cursor := (projectSecond names WordCursor.cursorRowBits).comp item
  let body := (projectSecond B_nativePassageLedgerProgram (prodBitEncoding B_nativePassageLedgerProgram (prodBitEncoding N_nativePassageLedgerProgram N_nativePassageLedgerProgram))).comp cursor
  let operands := (projectSecond B_nativePassageLedgerProgram (prodBitEncoding N_nativePassageLedgerProgram N_nativePassageLedgerProgram)).comp body
  let childA := (selectFramedListGetD T blank).comp (((projectFirst N_nativePassageLedgerProgram N_nativePassageLedgerProgram).comp operands).fanout old)
  let childB := (selectFramedListGetD T blank).comp (((projectSecond N_nativePassageLedgerProgram N_nativePassageLedgerProgram).comp operands).fanout old)
  let concat := (passageLedgerCatProgram left right).comp (childA.fanout childB)
  let compound := (selectByBool T).comp (((projectFirst B_nativePassageLedgerProgram (prodBitEncoding N_nativePassageLedgerProgram N_nativePassageLedgerProgram)).comp body).fanout
    (childA.fanout concat))
  let fresh := (selectByBool T).comp (((projectFirst B_nativePassageLedgerProgram (prodBitEncoding B_nativePassageLedgerProgram (prodBitEncoding N_nativePassageLedgerProgram N_nativePassageLedgerProgram))).comp cursor).fanout
    (compound.fanout leafRead))
  exact (appendFramedList T).comp (old.fanout ((singletonFramedList T).comp fresh))

def passageMagnitude (x : Σw) : ℕ :=
  max (ledgerMagnitude x.1) (max (ledgerMagnitude x.2.1) (ledgerMagnitude x.2.2))

def passageConstant (left right : E) (menu : List Σw) : ℕ :=
  passageMagnitude (1,(left,right)) + (menu.map passageMagnitude).sum

def passageScalarBitConstant (base : ℕ) : ℕ :=
  2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding _).size t) + 1 +
    2 * (k * (Nat.size base + 2) + 1)

def passageRowBitConstant (base : ℕ) : ℕ :=
  8 * passageScalarBitConstant (G := G) (k := k) (base+1)+3

/-- Compute the exact finite receipt table with a quadratic bit cap
paid by the printed instructions. -/
def nativePassageLedgerProgram (left right : E) (menu : List Σw) :
    Program AddressedWord (List Σw) addressedWordBits Rows :=
  cappedRecordStackProgram addressedWordRowBits T (nativePassageLedgerStep left right menu)
    (2*(passageRowBitConstant (G := G) (k := k) (passageConstant left right menu+7)+2)) 2

end SymPlGH.Record
