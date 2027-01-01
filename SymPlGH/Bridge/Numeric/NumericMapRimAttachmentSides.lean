module

public import SymPlGH.Source.Map.MapRimSide
public import SymPlGH.Bridge.Numeric.NumericUndirectedReachabilityCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Read rim sides across the measured attachments of detached components

A face turn and a non-rim edge preserve the side. An attachment joins
the exterior of a detached old component to its containing face.
All three steps use the same undirected reachability program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Bridge

open SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapRimAttachmentSides := natBitEncoding
abbrev NumericMapRimAttachmentSides.B := boolBitEncoding
open NumericMapRimAttachmentSides
abbrev NumericMapRimAttachmentSides.Darts := listBitEncoding N_numericMapRimAttachmentSides
abbrev NumericMapRimAttachmentSides.Tables := prodBitEncoding Darts Darts
abbrev NumericMapRimAttachmentSides.Marks := listBitEncoding B
abbrev NumericMapRimAttachmentSides.Edge := prodBitEncoding N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides
abbrev NumericMapRimAttachmentSides.Edges := listBitEncoding Edge
abbrev NumericMapRimAttachmentSides.Rim := prodBitEncoding Tables Marks

/-- The input of the rim reader: the map tables, the rim flags and the attachments. -/
abbrev NumericRimAttachmentInput := ((List ℕ × List ℕ) × List Bool) × (List (ℕ × ℕ) × List ℕ)
/-- The bit encoding of `NumericRimAttachmentInput`. -/
abbrev numericRimAttachmentInputBits : BitEncoding NumericRimAttachmentInput :=
  prodBitEncoding Rim (prodBitEncoding Edges Darts)

abbrev NumericMapRimAttachmentSides.Input := numericRimAttachmentInputBits

def pairAwayFromRimProgram :
    Program (List Bool × (ℕ × ℕ)) (ℕ × ℕ) (prodBitEncoding Marks Edge) Edge := by
  let row := projectSecond Marks Edge
  let source := (projectFirst N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides).comp row
  let target := (projectSecond N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides).comp row
  let block := (selectFramedListGetD B false).comp (source.fanout (projectFirst Marks Edge))
  exact source.fanout ((selectByBool N_numericMapRimAttachmentSides).comp (block.fanout (source.fanout target)))

def NumericMapRimAttachmentSides.rotationRows : Program NumericRimAttachmentInput (List ℕ) Input Darts :=
  (projectFirst Darts Darts).comp ((projectFirst Tables Marks).comp (projectFirst Rim (prodBitEncoding Edges Darts)))

def attachedRimEdgesProgram : Program NumericRimAttachmentInput (List (ℕ × ℕ)) Input Edges := by
  let rim := projectFirst Rim (prodBitEncoding Edges Darts)
  let others := projectSecond Rim (prodBitEncoding Edges Darts)
  let tables := (projectFirst Tables Marks).comp rim
  let mask := (projectSecond Tables Marks).comp rim
  let face := (enumerateFramedList N_numericMapRimAttachmentSides).comp (numericMapFaceTableProgram.comp tables)
  let mates := (enumerateFramedList N_numericMapRimAttachmentSides).comp ((projectSecond Darts Darts).comp tables)
  let crossing := (retainedWordRow pairAwayFromRimProgram).comp (mask.fanout mates)
  let attach := (projectFirst Edges Darts).comp others
  let root := (lengthFramedList N_numericMapRimAttachmentSides).comp rotationRows
  let starts := (projectSecond Edges Darts).comp others
  let rootEdge := (projectFirst N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides).fanout (projectSecond N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides)
  let seeded := (retainedWordRow rootEdge).comp (root.fanout starts)
  let append := appendFramedList Edge
  exact append.comp (((append.comp ((append.comp (face.fanout crossing)).fanout attach))).fanout seeded)

def memberAfterCutProgram : Program (List ℕ × (ℕ × ℕ)) Bool (prodBitEncoding Darts Edge) B := by
  let reached := projectFirst Darts Edge
  let dart := (projectFirst N_numericMapRimAttachmentSides N_numericMapRimAttachmentSides).comp (projectSecond Darts Edge)
  let rank := (firstIndexFramedList N_numericMapRimAttachmentSides).comp (dart.fanout reached)
  exact lessThan.comp (rank.fanout ((lengthFramedList N_numericMapRimAttachmentSides).comp reached))

/-- Flood from the known interior flags. The artificial root uses one
extra frame and connects only to those flags. The original rotation
row supplies all remaining iteration markers. -/
def numericRimAttachmentSidesProgram : Program NumericRimAttachmentInput (List Bool) Input Marks := by
  let edges := attachedRimEdgesProgram
  let vertices := (consFramedList N_numericMapRimAttachmentSides).comp ((constant Input N_numericMapRimAttachmentSides 0).fanout rotationRows)
  let root := (lengthFramedList N_numericMapRimAttachmentSides).comp rotationRows
  let reached := numericUndirectedReachabilityProgram.comp ((edges.fanout vertices).fanout root)
  exact (retainedWordRow memberAfterCutProgram).comp (reached.fanout ((enumerateFramedList N_numericMapRimAttachmentSides).comp rotationRows))

abbrev ForwardFlag := prodBitEncoding N_numericMapRimAttachmentSides B
abbrev ForwardFlags := listBitEncoding ForwardFlag
abbrev SeededRim := prodBitEncoding Rim ForwardFlags

/-- The rim input with seeded attachments. -/
abbrev NumericSeededRimAttachmentInput := (((List ℕ × List ℕ) × List Bool) × List (ℕ × Bool)) ×
  List (ℕ × ℕ)
/-- The bit encoding of `NumericSeededRimAttachmentInput`, as pairs of `SeededRim` and `Edges`. -/
abbrev numericSeededRimAttachmentInputBits : BitEncoding NumericSeededRimAttachmentInput :=
  prodBitEncoding SeededRim Edges

def interiorFlagProgram : Program (List ℕ × (ℕ × Bool)) ℕ
    (prodBitEncoding Darts ForwardFlag) N_numericMapRimAttachmentSides := by
  let row := projectSecond Darts ForwardFlag
  let forward := (projectFirst N_numericMapRimAttachmentSides B).comp row
  let mate := (selectFramedListGetD N_numericMapRimAttachmentSides 0).comp (forward.fanout (projectFirst Darts ForwardFlag))
  exact (selectByBool N_numericMapRimAttachmentSides).comp (((projectSecond N_numericMapRimAttachmentSides B).comp row).fanout (forward.fanout mate))

/-- A forward flag on the rim specifies the interior dart at that
edge. Follow its mate when the forward dart reads the exterior. -/
def numericRimSidesWithAttachmentsProgram :
    Program NumericSeededRimAttachmentInput (List Bool) numericSeededRimAttachmentInputBits Marks := by
  let rim := projectFirst SeededRim Edges
  let map := (projectFirst Rim ForwardFlags).comp rim
  let pairs := (projectSecond Darts Darts).comp ((projectFirst Tables Marks).comp map)
  let starts := (retainedWordRow interiorFlagProgram).comp
    (pairs.fanout ((projectSecond Rim ForwardFlags).comp rim))
  exact numericRimAttachmentSidesProgram.comp (map.fanout ((projectSecond SeededRim Edges).fanout starts))

end SymPlGH.Bridge
