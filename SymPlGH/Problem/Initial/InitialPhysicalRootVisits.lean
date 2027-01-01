module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster
public import SymPlGH.Problem.Checkerboard.CheckerboardInitialRootOrder
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Initial COPY boundary words

Every initial root has one decoder port and one physical port per
black incidence. The signed arms belong to the old part of the
network. The physical word starts at the decoder and reads a black leaf
immediately after each signed arm in the reversed socket order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Bridge

/-- The first bit selects the fringe namespace. An initial fringe
name is the number of the original site decoder. -/
abbrev PhysicalRootPort := Bool × ℕ

/-- The bit encoding of `PhysicalRootPort`, as pairs of `boolBitEncoding` and `natBitEncoding`. -/
abbrev physicalRootPortBits : BitEncoding PhysicalRootPort := prodBitEncoding boolBitEncoding natBitEncoding

abbrev Word_initialPhysicalRootVisits := listBitEncoding physicalRootPortBits
abbrev Flag_initialPhysicalRootVisits := prodBitEncoding exteriorSiteFlagBits (listBitEncoding checkerboardSocketAddressBits)
abbrev InitialPhysicalRootVisits.Flags := listBitEncoding Flag_initialPhysicalRootVisits
open InitialPhysicalRootVisits

variable {l r : ℕ} {P : Presentation l r}

abbrev InitialPhysicalRootVisits.Roots (P : Presentation l r) := listBitEncoding (checkerboardInitialRootBits P)
abbrev IndexRoot (P : Presentation l r) := prodBitEncoding natBitEncoding (checkerboardInitialRootBits P)

def visitAt : Program (ℕ × CheckerboardInitialRoot P) (List PhysicalRootPort) (IndexRoot P) Word_initialPhysicalRootVisits := by
  let id := projectFirst natBitEncoding (checkerboardInitialRootBits P)
  let root := projectSecond natBitEncoding (checkerboardInitialRootBits P)
  let control := (projectFirst checkerboardSiteSocketControlBits
    (listBitEncoding (valueBitEncoding P.field.toValueCodecPresentation))).comp root
  let flags := (projectFirst Flags (listBitEncoding natBitEncoding)).comp control
  let number := projectSecond boolBitEncoding natBitEncoding
  let event := (projectSecond natBitEncoding (prodBitEncoding boolBitEncoding natBitEncoding)).comp
    (projectFirst exteriorSiteFlagBits (listBitEncoding checkerboardSocketAddressBits))
  let keep := (projectFirst boolBitEncoding natBitEncoding).comp event
  let corner := (constant Flag_initialPhysicalRootVisits boolBitEncoding false).fanout (number.comp event)
  let reversed := (reverseFramedList Flag_initialPhysicalRootVisits).comp flags
  let first := (takeFramedList Flag_initialPhysicalRootVisits).comp ((constant (IndexRoot P) natBitEncoding 1).fanout reversed)
  let rested := (dropFirstFramedList Flag_initialPhysicalRootVisits).comp reversed
  let based := (appendFramedList Flag_initialPhysicalRootVisits).comp (rested.fanout first)
  let leaves := (mapFramedList corner).comp ((filterFramedList keep).comp based)
  let entry := (singletonFramedList physicalRootPortBits).comp ((constant (IndexRoot P) boolBitEncoding true).fanout id)
  exact (appendFramedList physicalRootPortBits).comp (entry.fanout leaves)

variable (R : ResiduePalette P)

abbrev Input_initialPhysicalRootVisits := FieldedNonzeroConnectedInput R
abbrev old_initialPhysicalRootVisits (x : Input_initialPhysicalRootVisits R) := x.val.val.val.val.graph
abbrev Site_initialPhysicalRootVisits (x : Input_initialPhysicalRootVisits R) := PublicExteriorSite (old_initialPhysicalRootVisits R x)

/-- A costed clock-zero roster in the declared left-then-right
site numbering. -/
def fieldedInitialPhysicalRootVisitsProgram :
    Program (Input_initialPhysicalRootVisits R) (List (List PhysicalRootPort)) (fieldedNonzeroConnectedInputBits R) (listBitEncoding Word_initialPhysicalRootVisits) := by
  let initial := fieldedCheckerboardInitialRosterProgram R
  let roster := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits P)).comp initial
  let rows := (projectFirst (prodBitEncoding (Roots P) (Roots P)) _).comp roster
  let joined := (appendFramedList (checkerboardInitialRootBits P)).comp rows
  exact (mapFramedList visitAt).comp ((enumerateFramedList (checkerboardInitialRootBits P)).comp joined)

/-- Place the virtual white flags in the original rotation, based at
the gap where the mounted arm order begins after the decoder. The left
row emits each original flag. The right row emits pairs at black flags. -/
def initialMountedRootDarts (x : Input_initialPhysicalRootVisits R) (v : Site_initialPhysicalRootVisits R x) : List (Fin (publicBlockFaceMap (old_initialPhysicalRootVisits R x)).dartCount) :=
  let row := (checkerboardOriginalSiteRow (old_initialPhysicalRootVisits R x) v).reverse
  let start := if shoreSide v then row.findIdx (computedCheckerboardBit (publicBlockFaceMap (old_initialPhysicalRootVisits R x))) + 1 else 1
  row.drop start ++ row.take start

end SymPlGH.Record
