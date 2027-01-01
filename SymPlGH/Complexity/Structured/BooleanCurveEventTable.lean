module

public import SymPlGH.Complexity.Structured.BooleanPhaseIndexedTable
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivot
public import SymPlGH.Complexity.Structured.BooleanFullPhaseBranchShrink
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimInvariant
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# Source-paid Gaussian tables from indexed curve events

A Boolean curve calculation can emit one framed unary phase tag per
closed curve and one framed sign event for each pairwise meeting that
survives the B1–B3 parity reduction. This module compiles that explicit
event packet into the square full-polar table used by the Gaussian
eliminator. Repeated pair events combine by XOR. Malformed indices are
handled by the total default semantics; exactness requires the source
to certify that its event packet represents its curve-colouring weight.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

/-- The input of the curve-event table: a list of phase tags and the indexed pair rows. -/
abbrev BooleanCurveEventInput :=
  List (Fin 4) × List IndexedBooleanPairRow

/-- The bit encoding of `BooleanCurveEventInput`. -/
abbrev booleanCurveEventInputEncoding :
    BitEncoding BooleanCurveEventInput :=
  prodBitEncoding (listBitEncoding phase4BitEncoding)
    (listBitEncoding indexedBooleanPairRowEncoding)

/-- One signed pair event contributes to the requested ordered pair
exactly when both encoded endpoint indices and the event bit match. -/
def booleanCurveEventHit
    (position : ℕ × ℕ)
    (event : IndexedBooleanPairRow) : Bool :=
  event.2 && decide (event.1.1 = position.1) &&
    decide (event.1.2 = position.2)

noncomputable def booleanAndProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
  ofFiniteDomain _ _ (fun input => input.1 && input.2)

/-- The polynomial-time program sending `(position, event)` to `booleanCurveEventHit position
    event`. -/
noncomputable def booleanCurveEventHitProgram :
    Program ((ℕ × ℕ) × IndexedBooleanPairRow) Bool
      (prodBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)
        indexedBooleanPairRowEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let B := boolBitEncoding
  let P := prodBitEncoding N N
  let E := indexedBooleanPairRowEncoding
  let I := prodBitEncoding P E
  let position : Program _ _ I P := projectFirst P E
  let event : Program _ _ I E := projectSecond P E
  let eventPosition : Program _ _ I P :=
    (projectFirst P B).comp event
  let eventBit : Program _ _ I B :=
    (projectSecond P B).comp event
  let first : Program _ _ I B :=
    equal.comp
      (((projectFirst N N).comp eventPosition).fanout
        ((projectFirst N N).comp position))
  let second : Program _ _ I B :=
    equal.comp
      (((projectSecond N N).comp eventPosition).fanout
        ((projectSecond N N).comp position))
  exact (booleanAndProgram.comp
    ((booleanAndProgram.comp
      (eventBit.fanout first)).fanout second)).transport
        (fun input => booleanCurveEventHit input.1 input.2)
        (by rintro ⟨⟨i, j⟩, ⟨⟨p, q⟩, bit⟩⟩;
            simp [booleanCurveEventHit,
              booleanAndProgram, first, second,
              eventBit, eventPosition, position, event])

/-- The program decides whether the event hits the position. -/
@[simp] theorem booleanCurveEventHitProgram_run
    (position : ℕ × ℕ)
    (event : IndexedBooleanPairRow) :
    booleanCurveEventHitProgram.run (position, event) =
      booleanCurveEventHit position event := rfl

/-- XOR of all physically listed pair-sign events at a fixed
ordered pair. -/
def booleanCurveEventParity
    (events : List IndexedBooleanPairRow)
    (position : ℕ × ℕ) : Bool :=
  (events.map (booleanCurveEventHit position)).foldl Bool.xor false

/-- The polynomial-time program sending `(position, events)` to `booleanCurveEventParity events
    position`. -/
noncomputable def booleanCurveEventParityProgram :
    Program ((ℕ × ℕ) × List IndexedBooleanPairRow) Bool
      (prodBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding indexedBooleanPairRowEncoding))
      boolBitEncoding :=
  xorFramedListProgram.comp
    (retainedWordRow booleanCurveEventHitProgram)

/-- The program computes the parity of the events hitting the position. -/
@[simp] theorem booleanCurveEventParityProgram_run
    (events : List IndexedBooleanPairRow)
    (position : ℕ × ℕ) :
    booleanCurveEventParityProgram.run
      (position, events) =
        booleanCurveEventParity events position := rfl

/-- Full polar cell of a physically listed Boolean curve packet.
The diagonal is forced by the parity of the unary mod-four tag;
off-diagonal entries are the XOR of pair-sign events at the unordered
pair. -/
def booleanCurvePolarCell
    (packet : BooleanCurveEventInput)
    (position : ℕ × ℕ) : Bool :=
  if position.1 = position.2 then
    oddPhaseBit (packet.1[position.1]?.getD 0)
  else
    booleanCurveEventParity packet.2
      (min position.1 position.2,
        max position.1 position.2)

/-- The source supplies the unary row and every pair event as framed
data. Each cell scans only those physically supplied records. -/
noncomputable def booleanCurvePolarCellProgram :
    Program (BooleanCurveEventInput × (ℕ × ℕ)) Bool
      (prodBitEncoding booleanCurveEventInputEncoding
        (prodBitEncoding natBitEncoding natBitEncoding))
      boolBitEncoding := by
  let N := natBitEncoding
  let B := boolBitEncoding
  let U := listBitEncoding phase4BitEncoding
  let E := listBitEncoding indexedBooleanPairRowEncoding
  let S := booleanCurveEventInputEncoding
  let P := prodBitEncoding N N
  let I := prodBitEncoding S P
  let source : Program _ _ I S := projectFirst S P
  let position : Program _ _ I P := projectSecond S P
  let unaryRow : Program _ _ I U :=
    (projectFirst U E).comp source
  let events : Program _ _ I E :=
    (projectSecond U E).comp source
  let first : Program _ _ I N :=
    (projectFirst N N).comp position
  let same : Program _ _ I B :=
    equal.comp position
  let forward : Program _ _ I B :=
    lessThan.comp position
  let ordered : Program _ _ I P :=
    (selectByBool P).comp
      (forward.fanout
        (position.fanout
          ((swapProduct N N).comp position)))
  let diagonal : Program _ _ I B :=
    oddPhaseBitProgram.comp
      ((selectFramedListGetD phase4BitEncoding 0).comp
        (first.fanout unaryRow))
  let offDiagonal : Program _ _ I B :=
    booleanCurveEventParityProgram.comp
      (ordered.fanout events)
  exact ((selectByBool B).comp
    (same.fanout (diagonal.fanout offDiagonal))).transport
      (fun input => booleanCurvePolarCell input.1 input.2)
      (by rintro ⟨⟨phaseTags, eventRows⟩, ⟨i, j⟩⟩
          by_cases hij : i = j
          · subst j
            simp [booleanCurvePolarCell, same,
              diagonal, first, position, source,
              unaryRow, oddPhaseBitProgram]
          · by_cases hlt : i < j
            · simp [booleanCurvePolarCell, hij, hlt,
                same, offDiagonal, ordered, forward,
                position, source, events,
                Nat.min_eq_left (Nat.le_of_lt hlt),
                Nat.max_eq_right (Nat.le_of_lt hlt)]
            · have hge : j ≤ i := Nat.le_of_not_gt hlt
              simp [booleanCurvePolarCell, hij, hlt,
                same, offDiagonal, ordered, forward,
                position, source, events,
                Nat.min_eq_right hge,
                Nat.max_eq_left hge])

/-- The program computes the polar cell of the curve-event packet at the position. -/
@[simp] theorem booleanCurvePolarCellProgram_run
    (packet : BooleanCurveEventInput)
    (position : ℕ × ℕ) :
    booleanCurvePolarCellProgram.run (packet, position) =
      booleanCurvePolarCell packet position := rfl

/-- The square table has one row and column for every physically
framed unary phase tag. -/
def booleanCurvePolarTable
    (packet : BooleanCurveEventInput) :
    BooleanFullPhaseBranchInput :=
  (packet.1.mapIdx fun i _ =>
      packet.1.mapIdx fun j _ =>
        booleanCurvePolarCell packet (i, j),
    packet.1)

noncomputable def booleanCurvePolarColumnClient :
    Program
      ((BooleanCurveEventInput × ℕ) ×
        (ℕ × Fin 4)) Bool
      (prodBitEncoding
        (prodBitEncoding booleanCurveEventInputEncoding
          natBitEncoding)
        (prodBitEncoding natBitEncoding phase4BitEncoding))
      boolBitEncoding := by
  let S := booleanCurveEventInputEncoding
  let N := natBitEncoding
  let F := phase4BitEncoding
  let P := prodBitEncoding N F
  let SN := prodBitEncoding S N
  let I := prodBitEncoding SN P
  let holder : Program _ _ I SN := projectFirst SN P
  let column : Program _ _ I P := projectSecond SN P
  let packet : Program _ _ I S :=
    (projectFirst S N).comp holder
  let rowIndex : Program _ _ I N :=
    (projectSecond S N).comp holder
  let columnIndex : Program _ _ I N :=
    (projectFirst N F).comp column
  exact booleanCurvePolarCellProgram.comp
    (packet.fanout (rowIndex.fanout columnIndex))

noncomputable def booleanCurvePolarRowClient :
    Program
      (BooleanCurveEventInput × (ℕ × Fin 4))
      (List Bool)
      (prodBitEncoding booleanCurveEventInputEncoding
        (prodBitEncoding natBitEncoding phase4BitEncoding))
      (listBitEncoding boolBitEncoding) := by
  let S := booleanCurveEventInputEncoding
  let N := natBitEncoding
  let F := phase4BitEncoding
  let U := listBitEncoding F
  let E := listBitEncoding indexedBooleanPairRowEncoding
  let I := prodBitEncoding S (prodBitEncoding N F)
  let packet : Program _ _ I S :=
    projectFirst S (prodBitEncoding N F)
  let rowIndex : Program _ _ I N :=
    (projectFirst N F).comp
      (projectSecond S (prodBitEncoding N F))
  let phases : Program _ _ I U :=
    (projectFirst U E).comp packet
  exact (indexedRetainedWordRow
    booleanCurvePolarColumnClient).comp
      ((packet.fanout rowIndex).fanout phases)

/-- An all-input standard TM2. Its two nested indexed-row hosts take
their dimension from actual unary frames. The innermost pair parity
scan is paid by the actual event list. -/
noncomputable def booleanCurvePolarTableProgram :
    Program BooleanCurveEventInput
      BooleanFullPhaseBranchInput
      booleanCurveEventInputEncoding
      booleanFullPhaseBranchInputEncoding := by
  let S := booleanCurveEventInputEncoding
  let U := listBitEncoding phase4BitEncoding
  let E := listBitEncoding indexedBooleanPairRowEncoding
  let M := booleanMatrixEncoding
  let phases : Program _ _ S U := projectFirst U E
  let rows : Program _ _ S M :=
    (indexedRetainedWordRow
      booleanCurvePolarRowClient).comp
        ((Program.identity S).fanout phases)
  exact (rows.fanout phases).transport
    booleanCurvePolarTable (by
      intro packet
      simp [booleanCurvePolarTable, rows,
        booleanCurvePolarRowClient,
        booleanCurvePolarColumnClient, phases])

/-- The program computes the full polar table of the curve-event packet. -/
@[simp] theorem booleanCurvePolarTableProgram_run
    (packet : BooleanCurveEventInput) :
    booleanCurvePolarTableProgram.run packet =
      booleanCurvePolarTable packet := rfl

end SymPlGH.Complexity.Structured
