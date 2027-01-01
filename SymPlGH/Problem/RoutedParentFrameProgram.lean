module

public import SymPlGH.Problem.RoutedStatePieceFrame
public import SymPlGH.Problem.Record.RecordUnionFrame
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# A paid frame step at a routed binary node

The right roster is already at the outside column. Each
of its states carries the predecessor to be matched against
the left roster. The local value test then selects the pieces
that contribute to the requested parent state.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A physical state row, carrying its block and witness frame. -/
abbrev ColumnStateFrameCode (d b : ℕ) (State : Type) :=
  (Fin b × State) × RecordFrameCode d

/-- The bit encoding of `ColumnStateFrameCode d b S`. -/
abbrev columnStateFrameBits (d b : ℕ) {S : Type} (bits : BitEncoding S) :
    BitEncoding (ColumnStateFrameCode d b S) :=
  prodBitEncoding (prodBitEncoding (finBitEncoding b) bits) (recordFrameCodeBits d)

abbrev StateWord (d : ℕ) := List (Fin d)
abbrev stateWordBits (d : ℕ) : BitEncoding (StateWord d) :=
  listBitEncoding (finBitEncoding d)

abbrev Ties := List (ℕ × ℕ)
abbrev tiesBits : BitEncoding Ties := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
abbrev RoutedParentFrameProgram.MarkerBits := listBitEncoding unitBitEncoding
open RoutedParentFrameProgram

abbrev RouteMenu (d b : ℕ) (L R : Type) :=
  List (StateWord d) × (List (ColumnStateFrameCode d b R) × List (ColumnStateFrameCode d b L))

/-- One original local word and its right-first pair of state rows. -/
abbrev RoutedStateCandidate (d b : ℕ) (L R : Type) :=
  StateWord d × (ColumnStateFrameCode d b R × ColumnStateFrameCode d b L)

/-- Input to one step, with a requested parent state and the
actual shared-label pairs at this node's independent occurrences. -/
abbrev RoutedParentFrameInput (d b : ℕ) (L R Parent : Type) :=
  List Unit × (Parent × (Ties × RouteMenu d b L R))

/-- The bit encoding of `RoutedStateCandidate d b L R`. -/
abbrev routedStateCandidateBits (d b : ℕ) {L R : Type} (leftBits : BitEncoding L) (rightBits : BitEncoding R) :
    BitEncoding (RoutedStateCandidate d b L R) :=
  prodBitEncoding (stateWordBits d) (prodBitEncoding (columnStateFrameBits d b rightBits)
    (columnStateFrameBits d b leftBits))

abbrev menuBits (d b : ℕ) {L R : Type} (leftBits : BitEncoding L) (rightBits : BitEncoding R) :
    BitEncoding (RouteMenu d b L R) :=
  prodBitEncoding (listBitEncoding (stateWordBits d))
    (prodBitEncoding (listBitEncoding (columnStateFrameBits d b rightBits))
      (listBitEncoding (columnStateFrameBits d b leftBits)))

/-- The bit encoding of `RoutedParentFrameInput d b L R P`. -/
abbrev routedParentFrameBits (d b : ℕ) {L R P : Type}
    (leftBits : BitEncoding L) (rightBits : BitEncoding R) (parentBits : BitEncoding P) :
    BitEncoding (RoutedParentFrameInput d b L R P) :=
  prodBitEncoding MarkerBits (prodBitEncoding parentBits (prodBitEncoding tiesBits (menuBits d b leftBits rightBits)))

/-- The local arithmetic test sees the two states and the
intermediate block of the right state in their original order. -/
abbrev RoutedStateTransitionQuery (d b : ℕ) (L R P : Type) :=
  P × (StateWord d × (L × (Fin b × R)))

/-- The bit encoding of `RoutedStateTransitionQuery d b L R P`. -/
abbrev routedStateTransitionBits (d b : ℕ) {L R P : Type}
    (leftBits : BitEncoding L) (rightBits : BitEncoding R) (parentBits : BitEncoding P) :
    BitEncoding (RoutedStateTransitionQuery d b L R P) :=
  prodBitEncoding parentBits (prodBitEncoding (stateWordBits d)
    (prodBitEncoding leftBits (prodBitEncoding (finBitEncoding b) rightBits)))

/-- Enumerate the physically supplied tuples and retain the
ones that follow the right predecessor and pass the test. -/
def routedParentFrameCandidates {d b : ℕ} {L R P : Type}
    (accept : RoutedStateTransitionQuery d b L R P → Bool)
    (input : RoutedParentFrameInput d b L R P) : List (RoutedStateCandidate d b L R) :=
  let menu := input.2.2.2
  (menu.1.flatMap fun labels => menu.2.1.flatMap fun right => menu.2.2.map fun left =>
    (labels,right,left)).filter fun item =>
      decide (item.2.2.1.1 = item.2.1.1.1) &&
      accept (input.2.1,item.1,item.2.2.1.2,item.2.1.1)

variable {d b : ℕ} {L R P : Type}
variable (leftBits : BitEncoding L) (rightBits : BitEncoding R) (parentBits : BitEncoding P)
variable (accept : Program (RoutedStateTransitionQuery d b L R P) Bool
  (routedStateTransitionBits d b leftBits rightBits parentBits) boolBitEncoding)

local notation "I" => routedParentFrameBits d b leftBits rightBits parentBits
local notation "C" => routedStateCandidateBits d b leftBits rightBits
local notation "LB" => columnStateFrameBits d b leftBits
local notation "RB" => columnStateFrameBits d b rightBits
local notation "M" => menuBits d b leftBits rightBits
local notation "W" => stateWordBits d
local notation "F" => recordFrameCodeBits d
local notation "block" => finBitEncoding b

def routedMenuProgram :
    Program (RouteMenu d b L R) (List (RoutedStateCandidate d b L R)) M (listBitEncoding C) :=
  (cartesianFramedList W (prodBitEncoding RB LB)).comp
    ((projectFirst (listBitEncoding W) (prodBitEncoding (listBitEncoding RB) (listBitEncoding LB))).fanout
      ((cartesianFramedList RB LB).comp
        (projectSecond (listBitEncoding W) (prodBitEncoding (listBitEncoding RB) (listBitEncoding LB)))))

def routedParentMenu : Program (RoutedParentFrameInput d b L R P) (RouteMenu d b L R) I M :=
  (projectSecond tiesBits M).comp
    ((projectSecond parentBits (prodBitEncoding tiesBits M)).comp
      (projectSecond MarkerBits (prodBitEncoding parentBits (prodBitEncoding tiesBits M))))

/-- Read the literal local word and both ordered child states
from the same physical candidate that builds the frame. -/
def routedCandidateQueryProgram :
    Program (RoutedParentFrameInput d b L R P × RoutedStateCandidate d b L R)
      (RoutedStateTransitionQuery d b L R P) (prodBitEncoding I C)
      (routedStateTransitionBits d b leftBits rightBits parentBits) := by
  let input := projectFirst I C
  let node := (projectSecond MarkerBits (prodBitEncoding parentBits (prodBitEncoding tiesBits M))).comp input
  let parent := (projectFirst parentBits (prodBitEncoding tiesBits M)).comp node
  let row := projectSecond I C
  let labels := (projectFirst W (prodBitEncoding RB LB)).comp row
  let both := (projectSecond W (prodBitEncoding RB LB)).comp row
  let right := (projectFirst (prodBitEncoding block rightBits) F).comp ((projectFirst RB LB).comp both)
  let left := (projectFirst (prodBitEncoding block leftBits) F).comp ((projectSecond RB LB).comp both)
  let parts := (projectSecond block leftBits).comp left
  exact parent.fanout (labels.fanout (parts.fanout right))

/-- Running `routedCandidateQueryProgram` on `(input,row)` returns
    `(input.2.1,row.1,row.2.2.1.2,row.2.1.1)`. -/
@[simp] theorem routedCandidateQueryProgram_run (input : RoutedParentFrameInput d b L R P)
    (row : RoutedStateCandidate d b L R) :
    (routedCandidateQueryProgram leftBits rightBits parentBits).run (input,row) =
      (input.2.1,row.1,row.2.2.1.2,row.2.1.1) := rfl

def routedCandidateTest :
    Program (RoutedParentFrameInput d b L R P × RoutedStateCandidate d b L R) Bool
      (prodBitEncoding I C) boolBitEncoding := by
  let row := projectSecond I C
  let both := (projectSecond W (prodBitEncoding RB LB)).comp row
  let right := (projectFirst (prodBitEncoding block rightBits) F).comp ((projectFirst RB LB).comp both)
  let left := (projectFirst (prodBitEncoding block leftBits) F).comp ((projectSecond RB LB).comp both)
  let leftBlock := (projectFirst block leftBits).comp left
  let rightBlock := (projectFirst block rightBits).comp right
  let eq : Program (Fin b × Fin b) Bool (prodBitEncoding block block) boolBitEncoding :=
    fixedFiniteValueTableProgram (prodBitEncoding block block) boolBitEncoding Finset.univ.toList
      (fun pair => decide (pair.1 = pair.2)) false
  let sameBlock := eq.comp (leftBlock.fanout rightBlock)
  let test := accept.comp (routedCandidateQueryProgram leftBits rightBits parentBits)
  exact (selectByBool boolBitEncoding).comp
    (sameBlock.fanout (test.fanout (constant (prodBitEncoding I C) boolBitEncoding false)))

private theorem routedCandidateTest_run (input : RoutedParentFrameInput d b L R P)
    (row : RoutedStateCandidate d b L R) :
    (routedCandidateTest leftBits rightBits parentBits accept).run (input,row) =
      (decide (row.2.2.1.1 = row.2.1.1.1) &&
        accept.run (input.2.1,row.1,row.2.2.1.2,row.2.1.1)) := by
  have exactEq := fixedFiniteValueTableProgram_mem (prodBitEncoding block block) boolBitEncoding
    Finset.univ.toList (fun pair : Fin b × Fin b => decide (pair.1 = pair.2)) false
    (row.2.2.1.1,row.2.1.1.1) (Finset.mem_toList.mpr (Finset.mem_univ _))
  simp only [routedCandidateTest,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    selectByBool_run,constant_run,exactEq,routedCandidateQueryProgram_run]
  cases decide (row.2.2.1.1 = row.2.1.1.1) <;> rfl

/-- The original paid enumeration with an optional target
test. A constant-true test prints every matched route. -/
def routedParentFrameCandidatesProgram :
    Program (RoutedParentFrameInput d b L R P) (List (RoutedStateCandidate d b L R)) I
      (listBitEncoding C) := by
  let menu : Program (RoutedParentFrameInput d b L R P) (List (RoutedStateCandidate d b L R)) I
      (listBitEncoding C) :=
    (routedMenuProgram leftBits rightBits).comp (routedParentMenu leftBits rightBits parentBits)
  exact retainedFramedFilter I C menu (routedCandidateTest leftBits rightBits parentBits accept)

/-- Running `routedParentFrameCandidatesProgram` on `input` returns `routedParentFrameCandidates
    accept.run input`. -/
@[simp] theorem routedParentFrameCandidatesProgram_run (input : RoutedParentFrameInput d b L R P) :
    (routedParentFrameCandidatesProgram leftBits rightBits parentBits accept).run input =
      routedParentFrameCandidates accept.run input := by
  have test : (fun row => (routedCandidateTest leftBits rightBits parentBits accept).run (input,row)) =
      fun row => decide (row.2.2.1.1 = row.2.1.1.1) && accept.run (input.2.1,row.1,row.2.2.1.2,row.2.1.1) :=
    funext (routedCandidateTest_run leftBits rightBits parentBits accept input)
  simp only [routedParentFrameCandidatesProgram,retainedFramedFilter_run,Program.comp_run,
    routedParentFrameCandidates,routedMenuProgram,routedParentMenu,Program.fanout_run,
    projectFirst_run,projectSecond_run,cartesianFramedList_run,test]
  have printed :
      (cartesianFramedList RB LB).run input.2.2.2.2 =
        input.2.2.2.2.1.flatMap (fun right => input.2.2.2.2.2.map (fun left => (right,left))) :=
    cartesianFramedList_run RB LB _ _
  rw [printed]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]

/-- Change only the requested target of the same physical
frame input. The label word and both child rosters are kept. -/
def routedParentRetargetProgram :
    Program (RoutedParentFrameInput d b L R P × P) (RoutedParentFrameInput d b L R P)
      (prodBitEncoding I parentBits) I := by
  let prior := projectFirst I parentBits
  let marker := (projectFirst MarkerBits (prodBitEncoding parentBits (prodBitEncoding tiesBits M))).comp prior
  let tail := (projectSecond parentBits (prodBitEncoding tiesBits M)).comp
    ((projectSecond MarkerBits (prodBitEncoding parentBits (prodBitEncoding tiesBits M))).comp prior)
  exact marker.fanout ((projectSecond I parentBits).fanout tail)

/-- Running `routedParentRetargetProgram` on `(input,target)` returns `(input.1,target,input.2.2)`. -/
@[simp] theorem routedParentRetargetProgram_run (input : RoutedParentFrameInput d b L R P) (target : P) :
    (routedParentRetargetProgram leftBits rightBits parentBits).run (input,target) =
      (input.1,target,input.2.2) := rfl

end SymPlGH.Record
