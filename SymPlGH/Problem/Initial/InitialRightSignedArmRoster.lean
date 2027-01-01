module

public import SymPlGH.Problem.Initial.InitialRightOriginalWeights
public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitPaidCoupons
public import SymPlGH.Problem.NativeRight.NativeRightCarryNumbers
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Emit the original right signed arm labels in their actual positive order

The old flags retain the literal dart addresses. The numbered suffix
supplies the source-one label from the fixed finite carry table. The
terminal arm uses the same last carry as the paid split construction.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.Bridge.FiniteNetworkCyclicSmith (fixedNaturalModuloProgram fixedNaturalModuloProgram_run)

variable {period phasePeriod : ℕ} (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

abbrev N_initialRightSignedArmRoster := natBitEncoding
abbrev Flag_initialRightSignedArmRoster := exteriorSiteFlagBits
abbrev InitialRightSignedArmRoster.Old := listBitEncoding Flag_initialRightSignedArmRoster
open InitialRightSignedArmRoster
abbrev Entry_initialRightSignedArmRoster := prodBitEncoding Flag_initialRightSignedArmRoster N_initialRightSignedArmRoster
abbrev InitialRightSignedArmRoster.Entries := listBitEncoding Entry_initialRightSignedArmRoster
abbrev Context_initialRightSignedArmRoster := prodBitEncoding Old N_initialRightSignedArmRoster
abbrev Position_initialRightSignedArmRoster := prodBitEncoding Context_initialRightSignedArmRoster N_initialRightSignedArmRoster
abbrev InitialRightSignedArmRoster.flags (row : List ExteriorSiteFlag) := (checkerboardArmWord row).reverse
abbrev defaultFlag : ExteriorSiteFlag := (0,false,0)

def rawSourceTagProgram : Program ℕ ℕ N_initialRightSignedArmRoster N_initialRightSignedArmRoster :=
  let menu := List.ofFn fun k : Fin period =>
    (rightCarryNumber (splitAtDegrees divides twoPower last 1 k.val).val.1).val
  (selectFramedListGetD N_initialRightSignedArmRoster 0).comp ((fixedNaturalModuloProgram period).fanout (constant N_initialRightSignedArmRoster (listBitEncoding N_initialRightSignedArmRoster) menu))

private theorem rawSourceTagProgram_run (n : ℕ) :
    (rawSourceTagProgram divides twoPower last).run n =
      (rightCarryNumber (splitAtDegrees divides twoPower last 1 n).val.1).val := by
  have positive := Nat.zero_lt_of_lt last.val.isLt
  simp only [rawSourceTagProgram,Program.comp_run,Program.fanout_run,fixedNaturalModuloProgram_run,
    constant_run,selectFramedListGetD_run,List.getElem?_ofFn,dite_eq_left (Nat.mod_lt n positive),
    Option.getD_some,splitAtDegrees_mod_right]

def oneRightSignedArmProgram : Program ((List ExteriorSiteFlag × ℕ) × ℕ) (ExteriorSiteFlag × ℕ) Position_initialRightSignedArmRoster Entry_initialRightSignedArmRoster :=
  let context := projectFirst Context_initialRightSignedArmRoster N_initialRightSignedArmRoster
  let arms := (projectFirst Old N_initialRightSignedArmRoster).comp context
  let count := (projectSecond Old N_initialRightSignedArmRoster).comp context
  let j := projectSecond Context_initialRightSignedArmRoster N_initialRightSignedArmRoster
  let next := add.comp (j.fanout (constant Position_initialRightSignedArmRoster N_initialRightSignedArmRoster 1))
  let suffix := subtract.comp (count.fanout next)
  let label := (rawSourceTagProgram divides twoPower last).comp suffix
  let terminal := constant Position_initialRightSignedArmRoster N_initialRightSignedArmRoster (rightCarryNumber (endsAt divides twoPower last 1)).val
  let more := lessThan.comp (next.fanout count)
  let mark := (selectByBool N_initialRightSignedArmRoster).comp (more.fanout (label.fanout terminal))
  let flag := (selectFramedListGetD Flag_initialRightSignedArmRoster defaultFlag).comp (j.fanout arms)
  flag.fanout mark

private theorem oneRightSignedArmProgram_run (arms : List ExteriorSiteFlag) (n j : ℕ) :
    (oneRightSignedArmProgram divides twoPower last).run ((arms,n),j) =
      (arms[j]?.getD defaultFlag, (rightCarryNumber (if j+1 < n then
        (tailSplitNode divides twoPower last n j).val.1 else endsAt divides twoPower last 1)).val) := by
  simp only [oneRightSignedArmProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    add_run,constant_run,subtract_run,rawSourceTagProgram_run,lessThan_run,selectByBool_run,decide_eq_true_eq,
    selectFramedListGetD_run,tailSplitNode]
  split <;> rfl

def reversedSignedFlagsProgram : Program (List ExteriorSiteFlag) (List ExteriorSiteFlag) Old Old :=
  let tag := (projectFirst boolBitEncoding N_initialRightSignedArmRoster).comp (projectSecond N_initialRightSignedArmRoster (prodBitEncoding boolBitEncoding N_initialRightSignedArmRoster))
  let keep := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp tag
  (reverseFramedList Flag_initialRightSignedArmRoster).comp (filterFramedList keep)

private theorem reversedSignedFlagsProgram_run (row : List ExteriorSiteFlag) :
    reversedSignedFlagsProgram.run row = flags row := by
  first | rw [reversedSignedFlagsProgram,Program.comp_run,reverseFramedList_run,filterFramedList_run] | (rw [reversedSignedFlagsProgram]; dsimp only; rw [Program.comp_run, reverseFramedList_run, filterFramedList_run])
  rfl

/-- The actual clockwise chart consumes all the signed occurrences,
including the terminal arm of a degree-two source. -/
def rightSignedArmRosterProgram : Program (List ExteriorSiteFlag) (List (ExteriorSiteFlag × ℕ)) Old Entries :=
  let count := (framedListLengthUnary Flag_initialRightSignedArmRoster).comp reversedSignedFlagsProgram
  let data := reversedSignedFlagsProgram.fanout (unaryToBinary.comp count)
  let input := data.fanout (unaryRange.comp count)
  (retainedWordRow (oneRightSignedArmProgram divides twoPower last)).comp input

/-- The signed arm roster of a row pairs each flag of the row with the right carry number of the
    tail split node after it, or of the end node for the last flag. -/
theorem rightSignedArmRosterProgram_run (row : List ExteriorSiteFlag) :
    (rightSignedArmRosterProgram divides twoPower last).run row =
      (List.range (flags row).length).map fun j => ((flags row)[j]?.getD defaultFlag,
        (rightCarryNumber (if j+1 < (flags row).length then (tailSplitNode divides twoPower last (flags row).length j).val.1
          else endsAt divides twoPower last 1)).val) := by
  simp only [rightSignedArmRosterProgram,Program.comp_run,retainedWordRow_run,Program.fanout_run,
    reversedSignedFlagsProgram_run,framedListLengthUnary_run,unaryToBinary_run,unaryRange_run,oneRightSignedArmProgram_run]

/-- The right signed arm roster has, at position `j`, the `j`-th flag of the row paired with the
    carry number of the `j`-th right tail arm label. -/
theorem rightSignedArmRosterProgram_at (row : List ExteriorSiteFlag) (j : Fin (flags row).length) :
    ((rightSignedArmRosterProgram divides twoPower last).run row)[j.val]? =
      some ((flags row).get j,(rightCarryNumber (rightTailArmLabel divides twoPower last (flags row).length j)).val) := by
  rw [rightSignedArmRosterProgram_run]
  simp only [List.getElem?_map,List.getElem?_range,j.isLt,Option.map_some,List.getElem?_eq_getElem,Option.getD_some]
  rfl

section Fielded

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Root_initialRightSignedArmRoster := checkerboardInitialRootBits D.presentation
abbrev InitialRightSignedArmRoster.Roots := listBitEncoding (Root_initialRightSignedArmRoster D)
abbrev Site_initialRightSignedArmRoster := checkerboardSiteSocketControlBits
abbrev Mark_initialRightSignedArmRoster := listBitEncoding (valueBitEncoding D.presentation.field.toValueCodecPresentation)
abbrev Sockets_initialRightSignedArmRoster := listBitEncoding (prodBitEncoding Flag_initialRightSignedArmRoster (listBitEncoding checkerboardSocketAddressBits))

def rightOriginalFlagsProgram : Program (CheckerboardInitialRoot D.presentation) (List ExteriorSiteFlag) (Root_initialRightSignedArmRoster D) Old :=
  let raw := projectFirst Site_initialRightSignedArmRoster (Mark_initialRightSignedArmRoster D)
  let rows := (projectFirst Sockets_initialRightSignedArmRoster (listBitEncoding N_initialRightSignedArmRoster)).comp raw
  (mapFramedList (projectFirst Flag_initialRightSignedArmRoster (listBitEncoding checkerboardSocketAddressBits))).comp rows

private theorem rightOriginalFlagsProgram_run (negative : List ℕ) (row : CheckerboardSiteControl)
    (product : List D.presentation.field.K) :
    (rightOriginalFlagsProgram D).run (checkerboardSiteSocketControl negative row,product) = row.1 := by
  simp only [rightOriginalFlagsProgram,Program.comp_run,projectFirst_run,mapFramedList_run,checkerboardSiteSocketControl,List.map_map]
  exact List.map_id _

/-- The selected source labels are printed from the original
fielded input, grouped by the actual old right vertex number. -/
def fieldedInitialRightSignedArmRosterProgram : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (List (List (ExteriorSiteFlag × ℕ))) (fieldedNonzeroConnectedInputBits D.residuePalette) (listBitEncoding Entries) :=
  let initial := fieldedCheckerboardInitialRosterProgram D.residuePalette
  let fields := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits D.presentation)).comp initial
  let sides := (projectFirst (prodBitEncoding (Roots D) (Roots D)) _).comp fields
  let originals := (projectSecond (Roots D) (Roots D)).comp sides
  (mapFramedList ((rightSignedArmRosterProgram divides twoPower last).comp (rightOriginalFlagsProgram D))).comp originals

/-- The initial right signed arm roster lists, for each right vertex `v`, the signed arm roster of
    the checkerboard printed site row of `.inr v`. -/
theorem fieldedInitialRightSignedArmRosterProgram_exact (x : FieldedNonzeroConnectedInput D.residuePalette) :
    (fieldedInitialRightSignedArmRosterProgram divides twoPower last D).run x =
      List.ofFn fun v => (rightSignedArmRosterProgram divides twoPower last).run
        (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inr v)) := by
  simp only [fieldedInitialRightSignedArmRosterProgram,Program.comp_run,projectSecond_run,projectFirst_run]
  rw [fieldedCheckerboardInitialRosterProgram_right]
  rw [mapFramedList_run,List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  change ((rightSignedArmRosterProgram divides twoPower last).comp (rightOriginalFlagsProgram D)).run
    (checkerboardSiteSocketControl (publicNegativeRoster x.val.val.val.val.graph)
      (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inr v),(x.val.val.val.val.rightMarks v).map Fin.val),_) = _
  rw [Program.comp_run,rightOriginalFlagsProgram_run]

end Fielded
end SymPlGH.Record
