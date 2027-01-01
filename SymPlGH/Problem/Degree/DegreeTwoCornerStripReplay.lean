module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanClock
public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Replay the live physical corner strips at a degree-two move

A physical corner flag indexes the handle of its live strip. Each
retained black flag of the old opposite root gets one concatenation
with the same marked middle word, in its measured local order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_degreeTwoCornerStripReplay := natBitEncoding
abbrev B_degreeTwoCornerStripReplay := boolBitEncoding
abbrev DegreeTwoCornerStripReplay.Names := listBitEncoding N_degreeTwoCornerStripReplay
open DegreeTwoCornerStripReplay
abbrev DegreeTwoCornerStripReplay.Orders := listBitEncoding B_degreeTwoCornerStripReplay
private abbrev Step := fieldedCheckerboardStepBits
abbrev State_degreeTwoCornerStripReplay := prodBitEncoding addressedWordBits Names
private abbrev Control := prodBitEncoding Step (prodBitEncoding N_degreeTwoCornerStripReplay Orders)
abbrev FanControl := prodBitEncoding Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)
abbrev DegreeTwoCornerStripReplay.Read := prodBitEncoding Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)
abbrev Pair_degreeTwoCornerStripReplay := prodBitEncoding N_degreeTwoCornerStripReplay N_degreeTwoCornerStripReplay
abbrev CatInput := prodBitEncoding Read N_degreeTwoCornerStripReplay

/-- The two operands are the old strip at the original corner and
the middle word. The order bit reads the chart at that corner. -/
def degreeTwoCornerStripOperands (old : List ℕ) (middle : ℕ) (oldFirst : List Bool)
    (corner : ℕ) : ℕ × ℕ :=
  let previous := old[corner]?.getD 0
  if oldFirst[corner]?.getD false then (previous,middle) else (middle,previous)

def degreeTwoCornerCatProgram : Program ((List ℕ × (ℕ × List Bool)) × ℕ) AddressedWordRow
    CatInput addressedWordRowBits := by
  let read := projectFirst Read N_degreeTwoCornerStripReplay
  let corner := projectSecond Read N_degreeTwoCornerStripReplay
  let addresses := (projectFirst Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)).comp read
  let controls := (projectSecond Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)).comp read
  let previous := (selectFramedListGetD N_degreeTwoCornerStripReplay 0).comp (corner.fanout addresses)
  let middle := (projectFirst N_degreeTwoCornerStripReplay Orders).comp controls
  let oldFirst := (selectFramedListGetD B_degreeTwoCornerStripReplay false).comp (corner.fanout ((projectSecond N_degreeTwoCornerStripReplay Orders).comp controls))
  let operands := (selectByBool Pair_degreeTwoCornerStripReplay).comp (oldFirst.fanout ((previous.fanout middle).fanout (middle.fanout previous)))
  let letter := optionBitEncoding (prodBitEncoding N_degreeTwoCornerStripReplay B_degreeTwoCornerStripReplay)
  exact (constant CatInput letter none).fanout
    ((constant CatInput B_degreeTwoCornerStripReplay true).fanout ((constant CatInput B_degreeTwoCornerStripReplay false).fanout operands))

private theorem degreeTwoCornerCatProgram_run (old : List ℕ) (middle : ℕ) (oldFirst : List Bool) (flag : ℕ) :
    degreeTwoCornerCatProgram.run ((old,middle,oldFirst),flag) =
      (WordNode.cat (degreeTwoCornerStripOperands old middle oldFirst flag).1
        (degreeTwoCornerStripOperands old middle oldFirst flag).2 : WordNode ℕ ℕ).addressedRow := by
  let operands := degreeTwoCornerStripOperands old middle oldFirst flag
  change (none,true,false,operands) = (none,true,false,operands.1,operands.2)
  rfl

abbrev DirectoryInput := prodBitEncoding (prodBitEncoding N_degreeTwoCornerStripReplay Names) Pair_degreeTwoCornerStripReplay

def nextCornerStripAddressProgram : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ DirectoryInput N_degreeTwoCornerStripReplay := by
  let control := projectFirst (prodBitEncoding N_degreeTwoCornerStripReplay Names) Pair_degreeTwoCornerStripReplay
  let site := projectSecond (prodBitEncoding N_degreeTwoCornerStripReplay Names) Pair_degreeTwoCornerStripReplay
  let base := (projectFirst N_degreeTwoCornerStripReplay Names).comp control
  let fan := (projectSecond N_degreeTwoCornerStripReplay Names).comp control
  let flag := (projectFirst N_degreeTwoCornerStripReplay N_degreeTwoCornerStripReplay).comp site
  let previous := (projectSecond N_degreeTwoCornerStripReplay N_degreeTwoCornerStripReplay).comp site
  let index := (firstIndexFramedList N_degreeTwoCornerStripReplay).comp (flag.fanout fan)
  let hit := lessThan.comp (index.fanout ((lengthFramedList N_degreeTwoCornerStripReplay).comp fan))
  exact (selectByBool N_degreeTwoCornerStripReplay).comp (hit.fanout ((add.comp (base.fanout index)).fanout previous))

private theorem nextCornerStripAddressProgram_run (base : ℕ) (fan : List ℕ) (flag previous : ℕ) :
    nextCornerStripAddressProgram.run ((base,fan),flag,previous) =
      if flag ∈ fan then base+fan.idxOf flag else previous := by
  simp only [nextCornerStripAddressProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,firstIndexFramedList_run,lengthFramedList_run,lessThan_run,
    selectByBool_run,add_run,decide_eq_true_eq,List.idxOf_lt_length_iff]

/-- Only the listed live addresses change. The new table has
one ordinary word instruction per selected flag. -/
def cornerFanStripReplayProgram : Program
    ((AddressedWord × List ℕ) × (List ℕ × (ℕ × List Bool)))
    (AddressedWord × List ℕ) (prodBitEncoding State_degreeTwoCornerStripReplay FanControl) State_degreeTwoCornerStripReplay := by
  let prior := projectFirst State_degreeTwoCornerStripReplay FanControl
  let input := projectSecond State_degreeTwoCornerStripReplay FanControl
  let words := (projectFirst addressedWordBits Names).comp prior
  let old := (projectSecond addressedWordBits Names).comp prior
  let cornerFan := (projectFirst Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)).comp input
  let orders := (projectSecond Names (prodBitEncoding N_degreeTwoCornerStripReplay Orders)).comp input
  let newWords := (retainedWordRow degreeTwoCornerCatProgram).comp ((old.fanout orders).fanout cornerFan)
  let fresh := ((lengthFramedList addressedWordRowBits).comp words).fanout cornerFan
  let newDirectory := (retainedWordRow nextCornerStripAddressProgram).comp
    (fresh.fanout ((enumerateFramedList N_degreeTwoCornerStripReplay).comp old))
  exact ((appendFramedList addressedWordRowBits).comp (words.fanout newWords)).fanout newDirectory

/-- Replaying a corner fan strip appends one concatenation row per fan flag to the words, and sends
    each old handle whose flag is in the fan to the new row of that flag, keeping the other
    handles. -/
theorem cornerFanStripReplayProgram_run (words : AddressedWord) (old fan : List ℕ)
    (middle : ℕ) (oldFirst : List Bool) :
    let operands := degreeTwoCornerStripOperands old middle oldFirst
    cornerFanStripReplayProgram.run ((words,old),fan,middle,oldFirst) =
      (words ++ fan.map (fun flag => (WordNode.cat (operands flag).1 (operands flag).2 : WordNode ℕ ℕ).addressedRow),
        old.mapIdx (fun flag handle => if flag ∈ fan then words.length+fan.idxOf flag else handle)) := by
  intro operands
  simp only [cornerFanStripReplayProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    appendFramedList_run,retainedWordRow_run,lengthFramedList_run,enumerateFramedList_run,
    degreeTwoCornerCatProgram_run]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,List.length_mapIdx]
  · intro index _ inOld
    simp only [List.getElem_map,List.getElem_mapIdx]
    have bound : index < old.length := by simpa only [List.length_mapIdx] using inOld
    exact nextCornerStripAddressProgram_run words.length fan index old[index]

/-- In the original physical numbering the directory retains its
length, preserves every untouched strip handle, and references the
new rows in the actual cyclic fan order. -/
theorem cornerFanStripReplayProgram_addresses (words : AddressedWord) (old fan : List ℕ)
    (middle : ℕ) (oldFirst : List Bool) :
    let out := cornerFanStripReplayProgram.run ((words,old),fan,middle,oldFirst)
    words <+: out.1 ∧ out.1.length = words.length+fan.length ∧ out.2.length = old.length ∧
      (∀ flag, flag ∉ fan → out.2[flag]? = old[flag]?) ∧
      ∀ flag ∈ fan, flag < old.length → out.2[flag]? = some (words.length+fan.idxOf flag) := by
  intro out
  rw [show out = _ from cornerFanStripReplayProgram_run words old fan middle oldFirst]
  simp only [List.length_append,List.length_map,List.length_mapIdx]
  refine ⟨List.prefix_append _ _,trivial,trivial,?_,?_⟩
  · intro flag outside
    rw [List.getElem?_mapIdx]
    change (old[flag]?).map (fun a => if flag ∈ fan then words.length+fan.idxOf flag else a) = old[flag]?
    simp only [ite_eq_right outside,Option.map_id_fun',id_eq]
  · intro flag present live
    rw [List.getElem?_mapIdx,List.getElem?_eq_getElem live,Option.map_some,ite_eq_left present]

end SymPlGH.Record
