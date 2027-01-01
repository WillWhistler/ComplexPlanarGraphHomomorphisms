module

public import SymPlGH.Problem.Entrance.EntrancePaidRosterProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Count and number old lanes by their two physical shores

Each key names the original comparison, its directed half and the
original transverse lane. Within a shore the address is the position
of that key in the filtered occurrence word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

/-- Original comparison rank, directed half and transverse ordinal. -/
abbrev EntranceHalfLaneKey := ℕ × Bool × ℕ

abbrev N_entranceHalfLaneKeys := natBitEncoding
abbrev B_entranceHalfLaneKeys := boolBitEncoding

/-- The bit encoding of `EntranceHalfLaneKey`. -/
abbrev entranceHalfLaneKeyBits : BitEncoding EntranceHalfLaneKey :=
  prodBitEncoding N_entranceHalfLaneKeys (prodBitEncoding B_entranceHalfLaneKeys N_entranceHalfLaneKeys)

/-- The bit encoding of `List EntranceHalfLaneKey × List EntranceHalfLaneKey`. -/
abbrev entranceHalfLaneKeysBits : BitEncoding (List EntranceHalfLaneKey × List EntranceHalfLaneKey) :=
  prodBitEncoding (listBitEncoding entranceHalfLaneKeyBits) (listBitEncoding entranceHalfLaneKeyBits)

/-- The bit encoding of `List Bool × List Bool`. -/
abbrev entranceHalfLaneShorePairBits : BitEncoding (List Bool × List Bool) :=
  prodBitEncoding (listBitEncoding B_entranceHalfLaneKeys) (listBitEncoding B_entranceHalfLaneKeys)

abbrev Key_entranceHalfLaneKeys := entranceHalfLaneKeyBits
abbrev SideWord := listBitEncoding B_entranceHalfLaneKeys
abbrev Pair_entranceHalfLaneKeys := entranceHalfLaneShorePairBits
abbrev EntranceHalfLaneKeys.Stored := prodBitEncoding Key_entranceHalfLaneKeys B_entranceHalfLaneKeys
open EntranceHalfLaneKeys
abbrev Lane := prodBitEncoding N_entranceHalfLaneKeys B_entranceHalfLaneKeys
abbrev Row_entranceHalfLaneKeys := listBitEncoding Stored
abbrev EntranceHalfLaneKeys.Result := listBitEncoding Key_entranceHalfLaneKeys

def taggedLaneProgram (direction : Bool) :
    Program (ℕ × (ℕ × Bool)) (EntranceHalfLaneKey × Bool) (prodBitEncoding N_entranceHalfLaneKeys Lane) Stored := by
  let input := prodBitEncoding N_entranceHalfLaneKeys Lane
  let comparison := projectFirst N_entranceHalfLaneKeys Lane
  let position := projectSecond N_entranceHalfLaneKeys Lane
  let ord := (projectFirst N_entranceHalfLaneKeys B_entranceHalfLaneKeys).comp position
  let shore := (projectSecond N_entranceHalfLaneKeys B_entranceHalfLaneKeys).comp position
  exact (comparison.fanout ((constant input B_entranceHalfLaneKeys direction).fanout ord)).fanout shore

def taggedHalfWordProgram (direction : Bool) :
    Program (ℕ × List Bool) (List (EntranceHalfLaneKey × Bool)) (prodBitEncoding N_entranceHalfLaneKeys SideWord) Row_entranceHalfLaneKeys := by
  let source := projectFirst N_entranceHalfLaneKeys SideWord
  let tag := (enumerateFramedList B_entranceHalfLaneKeys).comp (projectSecond N_entranceHalfLaneKeys SideWord)
  exact (retainedWordRow (taggedLaneProgram direction)).comp (source.fanout tag)

private theorem taggedHalfWordProgram_run (direction : Bool) (i : ℕ) (sides : List Bool) :
    (taggedHalfWordProgram direction).run (i,sides) = sides.mapIdx (fun j b => ((i,direction,j),b)) := by
  simp only [taggedHalfWordProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    enumerateFramedList_run,retainedWordRow_run,List.mapIdx_eq_ofFn,List.map_ofFn]
  rfl

def taggedComparisonProgram : Program (ℕ × (List Bool × List Bool)) (List (EntranceHalfLaneKey × Bool))
    (prodBitEncoding N_entranceHalfLaneKeys Pair_entranceHalfLaneKeys) Row_entranceHalfLaneKeys := by
  let place := projectFirst N_entranceHalfLaneKeys Pair_entranceHalfLaneKeys
  let words := projectSecond N_entranceHalfLaneKeys Pair_entranceHalfLaneKeys
  let source := (taggedHalfWordProgram false).comp (place.fanout ((projectFirst SideWord SideWord).comp words))
  let target := (taggedHalfWordProgram true).comp (place.fanout ((projectSecond SideWord SideWord).comp words))
  exact (appendFramedList Stored).comp (source.fanout target)

private theorem taggedComparisonProgram_run (i : ℕ) (words : List Bool × List Bool) :
    taggedComparisonProgram.run (i,words) =
      (words.1.mapIdx (fun j b => ((i,false,j),b))) ++ (words.2.mapIdx (fun j b => ((i,true,j),b))) := by
  simp only [taggedComparisonProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    appendFramedList_run,taggedHalfWordProgram_run]

/-- The original comparison order is kept through both half-words. -/
def entranceMarkedHalfLanes (words : List (List Bool × List Bool)) : List (EntranceHalfLaneKey × Bool) :=
  (words.mapIdx fun i row =>
    (row.1.mapIdx (fun j b => ((i,false,j),b))) ++ (row.2.mapIdx (fun j b => ((i,true,j),b)))).flatten

/-- Read the address keys on one of the two physical shores. -/
def entranceHalfLaneKeys (words : List (List Bool × List Bool)) (shore : Bool) : List EntranceHalfLaneKey :=
  ((entranceMarkedHalfLanes words).filter (fun a => decide (a.2 = shore))).map Prod.fst

def laneKeysOnShoreProgram (shore : Bool) : Program (List (EntranceHalfLaneKey × Bool)) (List EntranceHalfLaneKey)
    Row_entranceHalfLaneKeys Result :=
  let keep := (ofFiniteDomain B_entranceHalfLaneKeys B_entranceHalfLaneKeys (fun b => decide (b = shore))).comp (projectSecond Key_entranceHalfLaneKeys B_entranceHalfLaneKeys)
  (mapFramedList (projectFirst Key_entranceHalfLaneKeys B_entranceHalfLaneKeys)).comp (filterFramedList keep)

/-- The two filtered columns share the literal original lane keys. -/
def entranceHalfLaneKeysProgram :
    Program (List (List Bool × List Bool)) (List EntranceHalfLaneKey × List EntranceHalfLaneKey)
      (listBitEncoding Pair_entranceHalfLaneKeys) (prodBitEncoding Result Result) :=
  let tagged := (mapFramedList taggedComparisonProgram).comp (enumerateFramedList Pair_entranceHalfLaneKeys)
  let lanes := (flattenFramedList Stored).comp tagged
  ((laneKeysOnShoreProgram false).fanout (laneKeysOnShoreProgram true)).comp lanes

private theorem laneKeysOnShoreProgram_run (s : Bool) (xs : List (EntranceHalfLaneKey × Bool)) :
    (laneKeysOnShoreProgram s).run xs = (xs.filter (fun a => decide (a.2 = s))).map Prod.fst := by
  simp only [laneKeysOnShoreProgram,Program.comp_run,mapFramedList_run,filterFramedList_run]
  rfl

/-- The half-lane keys of a word list are its keys for `false` paired with its keys for `true`. -/
theorem entranceHalfLaneKeysProgram_run (words : List (List Bool × List Bool)) :
    entranceHalfLaneKeysProgram.run words = (entranceHalfLaneKeys words false,entranceHalfLaneKeys words true) := by
  have tagged : ((enumerateFramedList Pair_entranceHalfLaneKeys).run words).map taggedComparisonProgram.run =
      words.mapIdx (fun i row => row.1.mapIdx (fun j b => ((i,false,j),b)) ++ row.2.mapIdx (fun j b => ((i,true,j),b))) := by
    simp only [enumerateFramedList_run,List.mapIdx_eq_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simpa only [Function.comp_apply,List.mapIdx_eq_ofFn] using taggedComparisonProgram_run i.val (words.get i)
  simp only [entranceHalfLaneKeysProgram,Program.comp_run,Program.fanout_run,flattenFramedList_run,mapFramedList_run,
    tagged,laneKeysOnShoreProgram_run,entranceHalfLaneKeys,entranceMarkedHalfLanes]

/-- Binary address for a supplied marked lane, in the actual
filtered column that contains it. -/
def entranceHalfLaneAddressProgram :
    Program ((List EntranceHalfLaneKey × List EntranceHalfLaneKey) × (EntranceHalfLaneKey × Bool))
      TemplateSocket (prodBitEncoding (prodBitEncoding Result Result) Stored) templateSocketBits := by
  let both := projectFirst (prodBitEncoding Result Result) Stored
  let request := projectSecond (prodBitEncoding Result Result) Stored
  let side := (projectSecond Key_entranceHalfLaneKeys B_entranceHalfLaneKeys).comp request
  let lane := (projectFirst Key_entranceHalfLaneKeys B_entranceHalfLaneKeys).comp request
  let left := (projectFirst Result Result).comp both
  let right := (projectSecond Result Result).comp both
  let column := (selectByBool Result).comp (side.fanout (right.fanout left))
  exact side.fanout ((firstIndexFramedList Key_entranceHalfLaneKeys).comp (lane.fanout column))

end SymPlGH.TwoSorted.NativeSourceOneRoster
