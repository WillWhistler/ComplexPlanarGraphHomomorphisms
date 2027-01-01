module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanRead
public import SymPlGH.Problem.Degree.DegreeTwoCornerStripReplay
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Write the original mate at the retained live corner addresses

The selected unary strip supplies the old signed word. One dual
row is shared by the retained corner visits. Each such visit
keeps its original directory index and its measured local order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_blackBigonOneStripCornerReplay := natBitEncoding
abbrev B_blackBigonOneStripCornerReplay := boolBitEncoding
abbrev BlackBigonOneStripCornerReplay.Names := listBitEncoding N_blackBigonOneStripCornerReplay
open BlackBigonOneStripCornerReplay
abbrev BlackBigonOneStripCornerReplay.Orders := listBitEncoding B_blackBigonOneStripCornerReplay
abbrev BlackBigonOneStripCornerReplay.WordState := prodBitEncoding addressedWordBits Names
abbrev BlackBigonOneStripCornerReplay.Fan := prodBitEncoding (prodBitEncoding liveHostProjectorMarkBits rootRosterBits)
  (prodBitEncoding fieldedCheckerboardStepBits N_blackBigonOneStripCornerReplay)
abbrev BlackBigonOneStripCornerReplay.Source := prodBitEncoding Names (prodBitEncoding N_blackBigonOneStripCornerReplay Orders)
abbrev Input_blackBigonOneStripCornerReplay := prodBitEncoding Fan (prodBitEncoding WordState Source)

/-- Retain the actual live black marks in their printed fan order. -/
def blackBigonOneStripCornerFanProgram : Program BlackBigonOneStripFanInput (List ℕ) Fan Names :=
  let keep := (ofFiniteDomain B_blackBigonOneStripCornerReplay B_blackBigonOneStripCornerReplay Bool.not).comp (projectFirst B_blackBigonOneStripCornerReplay N_blackBigonOneStripCornerReplay)
  (mapFramedList (projectSecond B_blackBigonOneStripCornerReplay N_blackBigonOneStripCornerReplay)).comp ((filterFramedList keep).comp blackBigonOneStripFanProgram)

/-- The corner fan program keeps the entries of the one-strip fan output whose flag is `false` and
    returns their second components. -/
theorem blackBigonOneStripCornerFanProgram_run (input : BlackBigonOneStripFanInput) :
    blackBigonOneStripCornerFanProgram.run input =
      ((blackBigonOneStripFanProgram.run input).filter (fun p => !p.1)).map Prod.snd := by
  have keep : ((ofFiniteDomain B_blackBigonOneStripCornerReplay B_blackBigonOneStripCornerReplay Bool.not).comp (projectFirst B_blackBigonOneStripCornerReplay N_blackBigonOneStripCornerReplay)).run =
      (fun p : DecoratedRootSlot => !p.1) := by
    funext p
    rw [Program.comp_run,projectFirst_run,ofFiniteDomain_run]
  have name : (projectSecond B_blackBigonOneStripCornerReplay N_blackBigonOneStripCornerReplay).run = (Prod.snd : DecoratedRootSlot → ℕ) := rfl
  rw [blackBigonOneStripCornerFanProgram,Program.comp_run,Program.comp_run,
    filterFramedList_run,mapFramedList_run,keep,name]

/-- Every name in the corner fan output occurs, flagged `false`, in the one-strip fan output. -/
theorem blackBigonOneStripCornerFanProgram_mem (input : BlackBigonOneStripFanInput) {name : ℕ}
    (listed : name ∈ blackBigonOneStripCornerFanProgram.run input) :
    (false,name) ∈ blackBigonOneStripFanProgram.run input := by
  rw [blackBigonOneStripCornerFanProgram_run] at listed
  obtain ⟨⟨tag,id⟩,inside,rfl⟩ := List.mem_map.mp listed
  obtain ⟨used,typed⟩ := List.mem_filter.mp inside
  cases tag <;> simp_all

def mateRowProgram : Program ℕ AddressedWordRow N_blackBigonOneStripCornerReplay addressedWordRowBits :=
  (constant N_blackBigonOneStripCornerReplay (optionBitEncoding (prodBitEncoding N_blackBigonOneStripCornerReplay B_blackBigonOneStripCornerReplay)) none).fanout
    ((constant N_blackBigonOneStripCornerReplay B_blackBigonOneStripCornerReplay true).fanout ((constant N_blackBigonOneStripCornerReplay B_blackBigonOneStripCornerReplay true).fanout ((Program.identity N_blackBigonOneStripCornerReplay).fanout (constant N_blackBigonOneStripCornerReplay N_blackBigonOneStripCornerReplay 0))))

/-- The input of the one-strip corner replay. -/
abbrev BlackBigonOneStripCornerReplayInput :=
  BlackBigonOneStripFanInput × ((AddressedWord × List ℕ) × (List ℕ × (ℕ × List Bool)))

/-- Find the mate operand at the original strip registry entry.
The appended dual and concatenations share its old handle. -/
def blackBigonOneStripCornerReplayProgram : Program BlackBigonOneStripCornerReplayInput
    (Option (AddressedWord × List ℕ)) Input_blackBigonOneStripCornerReplay (optionBitEncoding WordState) := by
  let fan := blackBigonOneStripCornerFanProgram.comp (projectFirst Fan (prodBitEncoding WordState Source))
  let request := projectSecond Fan (prodBitEncoding WordState Source)
  let tape := (projectFirst WordState Source).comp request
  let words := (projectFirst addressedWordBits Names).comp tape
  let old := (projectSecond addressedWordBits Names).comp tape
  let source := (projectSecond WordState Source).comp request
  let registry := (projectFirst Names (prodBitEncoding N_blackBigonOneStripCornerReplay Orders)).comp source
  let controls := (projectSecond Names (prodBitEncoding N_blackBigonOneStripCornerReplay Orders)).comp source
  let address := (projectFirst N_blackBigonOneStripCornerReplay Orders).comp controls
  let order := (projectSecond N_blackBigonOneStripCornerReplay Orders).comp controls
  let handle := (selectOptionalFramedList N_blackBigonOneStripCornerReplay).comp (address.fanout registry)
  let row := mateRowProgram.comp ((optionGetD N_blackBigonOneStripCornerReplay 0).comp handle)
  let mate := (singletonFramedList addressedWordRowBits).comp row
  let extended := (appendFramedList addressedWordRowBits).comp (words.fanout mate)
  let fresh := ((lengthFramedList addressedWordRowBits).comp words).fanout order
  let replay := cornerFanStripReplayProgram.comp ((extended.fanout old).fanout (fan.fanout fresh))
  let out := optionBitEncoding WordState
  exact (selectByBool out).comp (((optionIsSome N_blackBigonOneStripCornerReplay).comp handle).fanout
    (((optionSome WordState).comp replay).fanout (constant Input_blackBigonOneStripCornerReplay out none)))

attribute [local irreducible] cornerFanStripReplayProgram blackBigonOneStripCornerFanProgram blackBigonOneStripFanProgram

set_option maxRecDepth 1700 in
/-- Every flag returned by the one-strip corner fan program is one of the step's recorded flags. -/
theorem blackBigonOneStripCornerFanProgram_isBlack (mark : LiveHostProjectorMark) (roots : RootRoster)
    (step : FieldedCheckerboardStep) (next : ℕ) {flag : ℕ}
    (present : flag ∈ blackBigonOneStripCornerFanProgram.run ((mark,roots),step,next)) :
    flag ∈ step.1.2.map Prod.fst := by
  have onFan := blackBigonOneStripCornerFanProgram_mem ((mark,roots),step,next) present
  rw [blackBigonOneStripFanProgram_run,physicalVisitsOfRootContourProgram_exact] at onFan
  simpa only [Bool.false_or,decide_eq_true_eq] using (List.mem_filter.mp onFan).2

end SymPlGH.Record
