module

public import SymPlGH.Problem.Projected.ProjectedHostCornerContext
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# Locate live original corners on their framed host tape

The postorder reader retains only counts, original projector
names and strip addresses. Sibling factors stay at their own
ordered windows in the input tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The bit encoding of `ProjectedHostCornerStep`. -/
abbrev projectedHostCornerStepBits : BitEncoding ProjectedHostCornerStep :=
  sumBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding natBitEncoding)

/-- The bit encoding of `ℕ × List ProjectedHostCornerStep`. -/
abbrev projectedHostCornerPathBits : BitEncoding (ℕ × List ProjectedHostCornerStep) :=
  prodBitEncoding natBitEncoding (listBitEncoding projectedHostCornerStepBits)

/-- The bit encoding of `ProjectedHostCornerOccurrence`, as pairs of `liveHostProjectorMarkBits`
    and `projectedHostCornerPathBits`. -/
abbrev projectedHostCornerOccurrenceBits : BitEncoding ProjectedHostCornerOccurrence :=
  prodBitEncoding liveHostProjectorMarkBits projectedHostCornerPathBits

abbrev N_projectedHostCornerProgram := natBitEncoding
abbrev B_projectedHostCornerProgram := boolBitEncoding
abbrev U_projectedHostCornerProgram := unitBitEncoding
abbrev ProjectedHostCornerProgram.Choices := listBitEncoding U_projectedHostCornerProgram
open ProjectedHostCornerProgram
abbrev FaceMark := liveHostProjectorMarkBits
abbrev ProjectedHostCornerProgram.Tag := optionBitEncoding projectedHostLeafBits
abbrev ProjectedHostCornerProgram.Frame := projectedHostCornerStepBits
abbrev ProjectedHostCornerProgram.Frames := listBitEncoding Frame
abbrev Path_projectedHostCornerProgram := projectedHostCornerPathBits
abbrev ProjectedHostCornerProgram.Occ := projectedHostCornerOccurrenceBits
abbrev Occs := listBitEncoding Occ
abbrev ProjectedHostCornerProgram.Cell := prodBitEncoding N_projectedHostCornerProgram Occs
abbrev ProjectedHostCornerProgram.Stack := listBitEncoding Cell
abbrev ProjectedHostCornerProgram.Header := prodBitEncoding N_projectedHostCornerProgram Frame
abbrev T_projectedHostCornerProgram := projectedHostTokenBits
abbrev ProjectedHostCornerProgram.Tape := listBitEncoding T_projectedHostCornerProgram
abbrev ProjectedHostCornerProgram.LeafPayload := prodBitEncoding Tag Choices
abbrev ProjectedHostCornerProgram.UnaryPayload := prodBitEncoding N_projectedHostCornerProgram Choices
abbrev ProjectedHostCornerProgram.BinaryPayload := prodBitEncoding U_projectedHostCornerProgram Choices
abbrev CellVal := ℕ × List ProjectedHostCornerOccurrence
abbrev ProjectedHostCornerProgram.Step := prodBitEncoding Stack T_projectedHostCornerProgram

def ProjectedHostCornerProgram.leafRows : Program (Option ProjectedHostLeaf) (List ProjectedHostCornerOccurrence) Tag Occs := by
  let named := (Program.identity FaceMark).fanout (constant FaceMark Path_projectedHostCornerProgram (0,[]))
  let fromTag := twoWaySumProgram (constant archivedHostFringeBits Occs []) ((singletonFramedList Occ).comp named)
  exact fromTag.comp (optionGetD projectedHostLeafBits (.inl (0,false,0)))

def addContextFrame : Program ((ℕ × ProjectedHostCornerStep) × ProjectedHostCornerOccurrence)
    ProjectedHostCornerOccurrence (prodBitEncoding Header Occ) Occ := by
  let data := projectFirst Header Occ
  let row := projectSecond Header Occ
  let name := (projectFirst FaceMark Path_projectedHostCornerProgram).comp row
  let old := (projectSecond FaceMark Path_projectedHostCornerProgram).comp row
  let shift := (projectFirst N_projectedHostCornerProgram Frame).comp data
  let step := (projectSecond N_projectedHostCornerProgram Frame).comp data
  let index := (projectFirst N_projectedHostCornerProgram Frames).comp old
  let tail := (projectSecond N_projectedHostCornerProgram Frames).comp old
  exact name.fanout ((add.comp (shift.fanout index)).fanout ((consFramedList Frame).comp (step.fanout tail)))

def ProjectedHostCornerProgram.readLeaf := twoWaySumProgram (projectFirst Tag Choices)
  (constant (sumBitEncoding UnaryPayload BinaryPayload) Tag none)

def ProjectedHostCornerProgram.readStrip := twoWaySumProgram (constant LeafPayload N_projectedHostCornerProgram 0)
  (twoWaySumProgram (projectFirst N_projectedHostCornerProgram Choices) (constant BinaryPayload N_projectedHostCornerProgram 0))

def ProjectedHostCornerProgram.isLeaf := twoWaySumProgram (constant LeafPayload B_projectedHostCornerProgram true)
  (constant (sumBitEncoding UnaryPayload BinaryPayload) B_projectedHostCornerProgram false)

def ProjectedHostCornerProgram.isStrip := twoWaySumProgram (constant LeafPayload B_projectedHostCornerProgram false)
  (twoWaySumProgram (constant UnaryPayload B_projectedHostCornerProgram true) (constant BinaryPayload B_projectedHostCornerProgram false))

def cornerStackStep :
    Program (List CellVal × ProjectedHostToken) (List CellVal) Step Stack := by
  let stack := projectFirst Stack T_projectedHostCornerProgram
  let token := projectSecond Stack T_projectedHostCornerProgram
  let child (i : ℕ) := (selectFramedListGetD Cell (0,[])).comp ((constant Step N_projectedHostCornerProgram i).fanout stack)
  let span (i : ℕ) := (projectFirst N_projectedHostCornerProgram Occs).comp (child i)
  let rows (i : ℕ) := (projectSecond N_projectedHostCornerProgram Occs).comp (child i)
  let stamp (i : ℕ) (offset : Program (List CellVal × ProjectedHostToken) ℕ Step N_projectedHostCornerProgram)
      (frame : Program (List CellVal × ProjectedHostToken) ProjectedHostCornerStep Step Frame) :=
    (retainedWordRow addContextFrame).comp ((offset.fanout frame).fanout (rows i))
  let zero := constant Step N_projectedHostCornerProgram 0
  let one := constant Step N_projectedHostCornerProgram 1
  let leaf := one.fanout (leafRows.comp (readLeaf.comp token))
  let unary := (add.comp ((span 0).fanout one)).fanout (stamp 0 zero ((sumInl N_projectedHostCornerProgram (prodBitEncoding B_projectedHostCornerProgram N_projectedHostCornerProgram)).comp
    (readStrip.comp token)))
  let factor (side : Bool) (other : ℕ) :=
    (sumInr N_projectedHostCornerProgram (prodBitEncoding B_projectedHostCornerProgram N_projectedHostCornerProgram)).comp ((constant Step B_projectedHostCornerProgram side).fanout (span other))
  let both := add.comp ((span 1).fanout (span 0))
  let binary := (add.comp (both.fanout one)).fanout ((appendFramedList Occ).comp
    ((stamp 1 zero (factor false 0)).fanout (stamp 0 (span 1) (factor true 1))))
  let push (row : Program (List CellVal × ProjectedHostToken) CellVal Step Cell) (drop : ℕ) :=
    (consFramedList Cell).comp (row.fanout ((dropPrefixFramedList Cell drop).comp stack))
  let length := (lengthFramedList Cell).comp stack
  let replace (row : Program (List CellVal × ProjectedHostToken) CellVal Step Cell) (i : ℕ) :=
    (selectByBool Stack).comp ((lessThan.comp ((constant Step N_projectedHostCornerProgram i).fanout length)).fanout
        ((push row (i+1)).fanout stack))
  let update := (selectByBool Stack).comp ((isStrip.comp token).fanout ((replace unary 0).fanout (replace binary 1)))
  exact (selectByBool Stack).comp ((isLeaf.comp token).fanout ((push leaf 0).fanout update))

/-- Enumerate the literal live corners and their compact paths on
a supplied placed postorder tape. -/
def projectedHostCornerOccurrencesProgram :
    Program (List ProjectedHostToken) (List ProjectedHostCornerOccurrence) Tape Occs := by
  let stack := cappedRecordStackProgram T_projectedHostCornerProgram Cell cornerStackStep (2*(72+2)) (3+1)
  let get := (selectFramedListGetD Cell (0,[])).comp ((constant Tape N_projectedHostCornerProgram 0).fanout stack)
  exact (projectSecond N_projectedHostCornerProgram Occs).comp get

/-- Return the original token position and its path when the
named corner appears in the tape. -/
def projectedHostCornerLookupProgram :
    Program (LiveHostProjectorMark × List ProjectedHostToken) (Option (ℕ × List ProjectedHostCornerStep))
      (prodBitEncoding FaceMark Tape) (optionBitEncoding Path_projectedHostCornerProgram) := by
  let source := projectSecond FaceMark Tape
  let rows := projectedHostCornerOccurrencesProgram.comp source
  let marks := (mapFramedList (projectFirst FaceMark Path_projectedHostCornerProgram)).comp rows
  let paths := (mapFramedList ((optionSome Path_projectedHostCornerProgram).comp (projectSecond FaceMark Path_projectedHostCornerProgram))).comp rows
  exact (firstValueForKey FaceMark (optionBitEncoding Path_projectedHostCornerProgram) none).comp
    ((projectFirst FaceMark Tape).fanout (marks.fanout paths))

end SymPlGH.Record
