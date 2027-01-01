module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTables
public import SymPlGH.Complexity.Structured.Finite

/-!
# The three local checks on the literal checkerboard rows

The tags 0, 1, and 2 stand for degree-two suppression, facial
bigon deletion, and leaf removal. Comparing orbit identifiers
protects the specified root vertex and outside face.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericCheckerboardMoveCheck.N := natBitEncoding
open NumericCheckerboardMoveCheck
abbrev NumericCheckerboardMoveCheck.B := boolBitEncoding
abbrev NumericCheckerboardMoveCheck.Row := listBitEncoding N
abbrev NumericCheckerboardMoveCheck.NN := prodBitEncoding N N
abbrev NumericCheckerboardMoveCheck.Tables := numericCheckerboardMoveTablesBits
abbrev NumericCheckerboardMoveCheck.Bits := prodBitEncoding Tables NN
abbrev ChecksBits := prodBitEncoding B (prodBitEncoding B B)

/-- A move address: one of the three move kinds and a dart. -/
abbrev NumericCheckerboardMoveAddress := Fin 3 × ℕ

/-- The bit encoding of move addresses. -/
abbrev numericCheckerboardMoveAddressBits : BitEncoding NumericCheckerboardMoveAddress :=
  prodBitEncoding (finBitEncoding 3) N

abbrev NumericCheckerboardMoveCheck.lookup (row : List ℕ) (dart : ℕ) :=
  row[dart]?.getD 0

/-- The dart is not fixed by the row and is fixed by its square. -/
def numericCheckerboardTwoDartCheck (row : List ℕ) (dart : ℕ) : Bool :=
  !decide (lookup row dart = dart) && decide (lookup row (lookup row dart) = dart)

/-- The two darts at the vertex go to different other vertices. -/
def numericCheckerboardDegreeTwoCheck (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) : Bool :=
  numericCheckerboardTwoDartCheck tables.rotation dart &&
    !decide (lookup tables.vertexId dart = lookup tables.vertexId root) &&
    !decide (lookup tables.vertexId (lookup tables.pairing dart) =
      lookup tables.vertexId (lookup tables.pairing (lookup tables.rotation dart)))

/-- The bounded face has two darts, with distinct opposite faces. -/
def numericCheckerboardBigonCheck (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) : Bool :=
  numericCheckerboardTwoDartCheck tables.face dart &&
    !decide (lookup tables.faceId dart = lookup tables.faceId root) &&
    !decide (lookup tables.faceId (lookup tables.pairing dart) =
      lookup tables.faceId (lookup tables.pairing (lookup tables.face dart)))

/-- The other end's displayed corner is the interior petal corner. -/
def numericCheckerboardLeafCheck (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) : Bool :=
  numericCheckerboardTwoDartCheck tables.rotation dart &&
    !decide (lookup tables.vertexId dart = lookup tables.vertexId root) &&
    decide (lookup tables.rotation (lookup tables.pairing dart) =
      lookup tables.pairing (lookup tables.rotation dart)) &&
    !decide (lookup tables.faceId dart = lookup tables.faceId root)

def pickMoveCheck (kind : Fin 3) (checks : Bool × (Bool × Bool)) : Bool :=
  if kind = 0 then checks.1 else if kind = 1 then checks.2.1 else checks.2.2

/-- Check the specified move at its original numbered dart. -/
def numericCheckerboardMoveCheck (tables : NumericCheckerboardMoveTables)
    (root : ℕ) (address : NumericCheckerboardMoveAddress) : Bool :=
  pickMoveCheck address.1
    (numericCheckerboardDegreeTwoCheck tables root address.2,
      (numericCheckerboardBigonCheck tables root address.2,
        numericCheckerboardLeafCheck tables root address.2))

/-- Tag zero runs the degree-two check. -/
@[simp] theorem numericCheckerboardMoveCheck_degreeTwo (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) :
    numericCheckerboardMoveCheck tables root (0,dart) = numericCheckerboardDegreeTwoCheck tables root dart :=
  rfl

/-- Tag one runs the bigon check. -/
@[simp] theorem numericCheckerboardMoveCheck_bigon (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) :
    numericCheckerboardMoveCheck tables root (1,dart) = numericCheckerboardBigonCheck tables root dart :=
  rfl

/-- Tag two runs the leaf check. -/
@[simp] theorem numericCheckerboardMoveCheck_leaf (tables : NumericCheckerboardMoveTables)
    (root dart : ℕ) :
    numericCheckerboardMoveCheck tables root (2,dart) = numericCheckerboardLeafCheck tables root dart :=
  rfl

abbrev CheckInput := NumericCheckerboardMoveTables × (ℕ × ℕ)

noncomputable def NumericCheckerboardMoveCheck.readAt (row : Program CheckInput (List ℕ) Bits Row)
    (index : Program CheckInput ℕ Bits N) : Program CheckInput ℕ Bits N :=
  (selectFramedListGetD N 0).comp (index.fanout row)

noncomputable def eqRead (x y : Program CheckInput ℕ Bits N) :
    Program CheckInput Bool Bits B :=
  equal.comp (x.fanout y)

noncomputable def notRead (f : Program CheckInput Bool Bits B) :
    Program CheckInput Bool Bits B :=
  (ofFiniteDomain B B Bool.not).comp f

noncomputable def andRead (x y : Program CheckInput Bool Bits B) :
    Program CheckInput Bool Bits B :=
  (ofFiniteDomain (prodBitEncoding B B) B (fun p => p.1 && p.2)).comp (x.fanout y)

noncomputable def twoDartProgram (row : Program CheckInput (List ℕ) Bits Row)
    (dart : Program CheckInput ℕ Bits N) : Program CheckInput Bool Bits B :=
  let next := readAt row dart
  andRead (notRead (eqRead next dart)) (eqRead (readAt row next) dart)

noncomputable def moveChecksProgram :
    Program CheckInput (Bool × (Bool × Bool)) Bits ChecksBits := by
  let tables := projectFirst Tables NN
  let request := projectSecond Tables NN
  let original := (projectFirst numericCheckerboardMapBits (prodBitEncoding Row (prodBitEncoding Row Row))).comp tables
  let generated := (projectSecond numericCheckerboardMapBits (prodBitEncoding Row (prodBitEncoding Row Row))).comp tables
  let rotation := (projectFirst Row Row).comp original
  let pairing := (projectSecond Row Row).comp original
  let face := (projectFirst Row (prodBitEncoding Row Row)).comp generated
  let identifiers := (projectSecond Row (prodBitEncoding Row Row)).comp generated
  let vertexId := (projectFirst Row Row).comp identifiers
  let faceId := (projectSecond Row Row).comp identifiers
  let root := (projectFirst N N).comp request
  let dart := (projectSecond N N).comp request
  let mate := readAt pairing dart
  let toVertex := readAt pairing (readAt rotation dart)
  let toFace := readAt pairing (readAt face dart)
  let awayVertex := notRead (eqRead (readAt vertexId dart) (readAt vertexId root))
  let awayFace := notRead (eqRead (readAt faceId dart) (readAt faceId root))
  let degreeTwo := andRead (andRead (twoDartProgram rotation dart) awayVertex)
    (notRead (eqRead (readAt vertexId mate) (readAt vertexId toVertex)))
  let bigon := andRead (andRead (twoDartProgram face dart) awayFace)
    (notRead (eqRead (readAt faceId mate) (readAt faceId toFace)))
  let leaf := andRead (andRead (andRead (twoDartProgram rotation dart) awayVertex)
    (eqRead (readAt rotation mate) toVertex)) awayFace
  exact degreeTwo.fanout (bigon.fanout leaf)

private theorem moveChecksProgram_run (tables : NumericCheckerboardMoveTables) (root dart : ℕ) :
    moveChecksProgram.run (tables,(root,dart)) =
      (numericCheckerboardDegreeTwoCheck tables root dart,
        (numericCheckerboardBigonCheck tables root dart,numericCheckerboardLeafCheck tables root dart)) := by
  simp only [moveChecksProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    eqRead,notRead,andRead,twoDartProgram,readAt,equal_run,selectFramedListGetD_run]
  rfl

/-- The bit encoding of move-check inputs: tables, a count and a move address. -/
abbrev numericCheckerboardMoveCheckBits :=
  prodBitEncoding Tables (prodBitEncoding N numericCheckerboardMoveAddressBits)

/-- The encoded checker uses two-step table reads and exact equality
of natural indices and orbit identifiers. -/
noncomputable def numericCheckerboardMoveCheckProgram :
    Program (NumericCheckerboardMoveTables × (ℕ × NumericCheckerboardMoveAddress)) Bool
      numericCheckerboardMoveCheckBits B := by
  let requestBits := prodBitEncoding N numericCheckerboardMoveAddressBits
  let kindBits := finBitEncoding 3
  let tables := projectFirst Tables requestBits
  let request := projectSecond Tables requestBits
  let root := (projectFirst N numericCheckerboardMoveAddressBits).comp request
  let address := (projectSecond N numericCheckerboardMoveAddressBits).comp request
  let kind := (projectFirst kindBits N).comp address
  let dart := (projectSecond kindBits N).comp address
  let checks := moveChecksProgram.comp (tables.fanout (root.fanout dart))
  let pick := ofFiniteDomain (prodBitEncoding kindBits ChecksBits) B (fun p => pickMoveCheck p.1 p.2)
  exact pick.comp (kind.fanout checks)

/-- The move check program computes the move check. -/
@[simp] theorem numericCheckerboardMoveCheckProgram_run (tables : NumericCheckerboardMoveTables)
    (root : ℕ) (address : NumericCheckerboardMoveAddress) :
    numericCheckerboardMoveCheckProgram.run (tables,(root,address)) =
      numericCheckerboardMoveCheck tables root address := by
  simp only [numericCheckerboardMoveCheckProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,moveChecksProgram_run]
  rfl

end SymPlGH.Source
