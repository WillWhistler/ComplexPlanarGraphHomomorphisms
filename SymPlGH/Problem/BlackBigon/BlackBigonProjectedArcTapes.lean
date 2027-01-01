module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedFactorCut
public import SymPlGH.Problem.Projected.ProjectedHostFactorTapes
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import Mathlib.Data.List.Perm.Subperm

/-!
# Write the two complete black-bigon arc tapes

The measured split counts whole factors of the resolved host.
Both controls must be bare factors. The two resulting tapes
preserve every strip of their original factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackBigonProjectedArcTapes := natBitEncoding
abbrev B_blackBigonProjectedArcTapes := boolBitEncoding
abbrev U_blackBigonProjectedArcTapes := unitBitEncoding
abbrev BlackBigonProjectedArcTapes.Mark := liveHostProjectorMarkBits
open BlackBigonProjectedArcTapes
abbrev BlackBigonProjectedArcTapes.Marks := prodBitEncoding Mark Mark
abbrev Found := optionBitEncoding Mark
abbrev BlackBigonProjectedArcTapes.Token := projectedHostTokenBits
abbrev BlackBigonProjectedArcTapes.Tape := listBitEncoding Token
abbrev BlackBigonProjectedArcTapes.Factors := listBitEncoding Tape
abbrev BlackBigonProjectedArcTapes.Choices := listBitEncoding U_blackBigonProjectedArcTapes
abbrev BlackBigonProjectedArcTapes.Leaf := optionBitEncoding projectedHostLeafBits
abbrev FactorArcs := prodBitEncoding Factors Factors
private abbrev Cut := prodBitEncoding B_blackBigonProjectedArcTapes FactorArcs
abbrev Input_blackBigonProjectedArcTapes := prodBitEncoding Marks Factors

def literalMarkProgram : Program ProjectedHostToken (Option LiveHostProjectorMark) Token Found :=
  let read := twoWaySumProgram (constant archivedHostFringeBits Found none) (optionSome Mark)
  let leaf := read.comp ((optionGetD projectedHostLeafBits (.inl (0,false,0))).comp (projectFirst Leaf Choices))
  let operation := sumBitEncoding (prodBitEncoding N_blackBigonProjectedArcTapes Choices) (prodBitEncoding U_blackBigonProjectedArcTapes Choices)
  twoWaySumProgram leaf (constant operation Found none)

def bareFactorMarkProgram : Program (List ProjectedHostToken) (Option LiveHostProjectorMark) Tape Found :=
  let single := equal.comp ((constant Tape N_blackBigonProjectedArcTapes 1).fanout (lengthFramedList Token))
  let first := (selectFramedListGetD Token (.inl (none,[]))).comp ((constant Tape N_blackBigonProjectedArcTapes 0).fanout (Program.identity Tape))
  (selectByBool Found).comp (single.fanout ((literalMarkProgram.comp first).fanout (constant Tape Found none)))

section FactorData

variable {Factor : Type} (bits : BitEncoding Factor)
  (tape : Program Factor (List ProjectedHostToken) bits Tape)

local notation "Rows" => listBitEncoding bits
local notation "Sides" => prodBitEncoding Rows Rows
local notation "Measured" => prodBitEncoding B_blackBigonProjectedArcTapes Sides

def splitAtFactorMarkProgram :
    Program (LiveHostProjectorMark × List Factor) (Bool × (List Factor × List Factor))
      (prodBitEncoding Mark Rows) Measured := by
  let word := projectSecond Mark Rows
  let key := (optionSome Mark).comp (projectFirst Mark Rows)
  let tags := (mapFramedList (bareFactorMarkProgram.comp tape)).comp word
  let index := (firstIndexFramedList Found).comp (key.fanout tags)
  let valid := lessThan.comp (index.fanout ((lengthFramedList bits).comp word))
  let before := (takeFramedList bits).comp (index.fanout word)
  let after := (dropVariableFramedList bits).comp ((successor.comp index).fanout word)
  exact valid.fanout (before.fanout after)

/-- Split two marked cyclic arcs while carrying the original data of
each factor through the same measured positions. -/
def projectedCyclicFactorDataProgram :
    Program ((LiveHostProjectorMark × LiveHostProjectorMark) × List Factor)
      (Option (List Factor × List Factor)) (prodBitEncoding Marks Rows) (optionBitEncoding Sides) := by
  let marks := projectFirst Marks Rows
  let rows := projectSecond Marks Rows
  let split := splitAtFactorMarkProgram bits tape
  let issue := split.comp (((projectFirst Mark Mark).comp marks).fanout rows)
  let sides := (projectSecond B_blackBigonProjectedArcTapes Sides).comp issue
  let rotated := (appendFramedList bits).comp (((projectSecond Rows Rows).comp sides).fanout
    ((projectFirst Rows Rows).comp sides))
  let finish := split.comp (((projectSecond Mark Mark).comp marks).fanout rotated)
  let known := (ofFiniteDomain (prodBitEncoding B_blackBigonProjectedArcTapes B_blackBigonProjectedArcTapes) B_blackBigonProjectedArcTapes fun b => b.1 && b.2).comp
    (((projectFirst B_blackBigonProjectedArcTapes Sides).comp issue).fanout ((projectFirst B_blackBigonProjectedArcTapes Sides).comp finish))
  let opened := (optionSome Sides).comp ((projectSecond B_blackBigonProjectedArcTapes Sides).comp finish)
  exact (selectByBool (optionBitEncoding Sides)).comp
    (known.fanout (opened.fanout (constant (prodBitEncoding Marks Rows) (optionBitEncoding Sides) none)))

end FactorData

abbrev BlackBigonProjectedArcTapes.ArcRows := List (List ProjectedHostToken) × List (List ProjectedHostToken)

/-- Split the factor list at the two named bare flags in cyclic
order, omitting the two endpoint factors. -/
def projectedCyclicFactorListsProgram : Program ((LiveHostProjectorMark × LiveHostProjectorMark) ×
    List (List ProjectedHostToken)) (Option ArcRows) Input_blackBigonProjectedArcTapes (optionBitEncoding FactorArcs) :=
  projectedCyclicFactorDataProgram Tape (Program.identity Tape)

abbrev singleProduct : ProjectedHostToken := .inr (.inr ((),[]))
abbrev unitFactor : ProjectedHostToken := .inl (none,[])

/-- Write the postorder of the ordered product of the supplied
complete projected factors. -/
def projectedProductTapeProgram : Program (List (List ProjectedHostToken)) (List ProjectedHostToken) Factors Tape :=
  let operations := (appendFramedList Token).comp ((constant Factors Tape [unitFactor]).fanout
    (mapFramedList (constant Tape Token singleProduct)))
  (appendFramedList Token).comp ((flattenFramedList Token).fanout operations)

abbrev BlackBigonProjectedArcTapes.RawTape := listBitEncoding archivedHostTokenBits
abbrev BlackBigonProjectedArcTapes.Arcs := prodBitEncoding RawTape RawTape

def BlackBigonProjectedArcTapes.vacant : Program (Unit × LiveHostProjectorMark) (List ArchivedHostToken) (prodBitEncoding U_blackBigonProjectedArcTapes Mark) RawTape :=
  constant (prodBitEncoding U_blackBigonProjectedArcTapes Mark) RawTape [.inl (none,[])]

def savedArcProgram : Program (List (List ProjectedHostToken)) (List ArchivedHostToken) Factors RawTape :=
  (projectedHostSubstituteRootsProgram U_blackBigonProjectedArcTapes vacant).comp
    ((constant Factors U_blackBigonProjectedArcTapes ()).fanout projectedProductTapeProgram)

/-- Both successful arcs use the same resolved host tape.
The option records whether both original controls form bare factors. -/
def blackBigonProjectedArcsProgram : Program (FieldedCheckerboardStep × List ProjectedHostToken)
    (Option (List ArchivedHostToken × List ArchivedHostToken)) (prodBitEncoding fieldedCheckerboardStepBits Tape)
    (optionBitEncoding Arcs) := by
  let step := projectFirst fieldedCheckerboardStepBits Tape
  let factors := projectedHostFactorTapesProgram.comp (projectSecond fieldedCheckerboardStepBits Tape)
  let opened := projectedCyclicFactorListsProgram.comp ((blackBigonProjectedMarksProgram.comp step).fanout factors)
  let save := (savedArcProgram.comp (projectFirst Factors Factors)).fanout (savedArcProgram.comp
      (projectSecond Factors Factors))
  exact (mapOptionProgram save ([],[])).comp opened

end SymPlGH.Record
