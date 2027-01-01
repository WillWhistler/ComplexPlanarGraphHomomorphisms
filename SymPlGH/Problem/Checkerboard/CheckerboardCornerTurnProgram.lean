module

public import SymPlGH.Problem.Checkerboard.CheckerboardCornerProgram
public import SymPlGH.Source.Checkerboard.CheckerboardCornerTurns
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Read the next root and host slots at the original addresses

For each black slot, the current rotation and face rows give its
successors at the root and at the host. The crosswalk translates
both successors back to their original input addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_checkerboardCornerTurnProgram := natBitEncoding
abbrev B_checkerboardCornerTurnProgram := boolBitEncoding
abbrev Row_checkerboardCornerTurnProgram := listBitEncoding N_checkerboardCornerTurnProgram
abbrev Indexed_checkerboardCornerTurnProgram := prodBitEncoding N_checkerboardCornerTurnProgram N_checkerboardCornerTurnProgram
abbrev CheckerboardCornerTurnProgram.Colours := checkerboardDartRowBits
open CheckerboardCornerTurnProgram

/-- A corner turn row: three numbers. -/
abbrev PhysicalCornerTurnRow := ℕ × ℕ × ℕ
/-- The bit encoding of `PhysicalCornerTurnRow`, as pairs of `N` and `Indexed`. -/
abbrev physicalCornerTurnRowBits : BitEncoding PhysicalCornerTurnRow := prodBitEncoding N_checkerboardCornerTurnProgram Indexed_checkerboardCornerTurnProgram
/-- The bit encoding of lists encoded by `physicalCornerTurnRowBits`. -/
abbrev physicalCornerTurnRowsBits := listBitEncoding physicalCornerTurnRowBits

abbrev TurnFrame := (List (ℕ × Bool) × List ℕ) × (List ℕ × List ℕ)
abbrev CheckerboardCornerTurnProgram.Frame := prodBitEncoding (prodBitEncoding Colours Row_checkerboardCornerTurnProgram) (prodBitEncoding Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram)
abbrev Entry_checkerboardCornerTurnProgram := prodBitEncoding Frame Indexed_checkerboardCornerTurnProgram

/-- A read at a current local slot uses the original colour row,
then the exact current root and face turns with the same crosswalk. -/
def cornerTurnEntry : Program (TurnFrame × (ℕ × ℕ)) (List PhysicalCornerTurnRow)
    Entry_checkerboardCornerTurnProgram physicalCornerTurnRowsBits := by
  let frame := projectFirst Frame Indexed_checkerboardCornerTurnProgram
  let point := projectSecond Frame Indexed_checkerboardCornerTurnProgram
  let row := (projectFirst N_checkerboardCornerTurnProgram N_checkerboardCornerTurnProgram).comp point
  let original := (projectSecond N_checkerboardCornerTurnProgram N_checkerboardCornerTurnProgram).comp point
  let indexed := (projectFirst (prodBitEncoding Colours Row_checkerboardCornerTurnProgram) (prodBitEncoding Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram)).comp frame
  let tables := (projectSecond (prodBitEncoding Colours Row_checkerboardCornerTurnProgram) (prodBitEncoding Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram)).comp frame
  let colors := (projectFirst Colours Row_checkerboardCornerTurnProgram).comp indexed
  let origins := (projectSecond Colours Row_checkerboardCornerTurnProgram).comp indexed
  let rotate := (projectFirst Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram).comp tables
  let face := (projectSecond Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram).comp tables
  let lookup := selectFramedListGetD N_checkerboardCornerTurnProgram 0
  let next := lookup.comp (row.fanout rotate)
  let root := lookup.comp ((lookup.comp (next.fanout rotate)).fanout origins)
  let host := lookup.comp ((lookup.comp (row.fanout face)).fanout origins)
  let mark := (projectSecond N_checkerboardCornerTurnProgram B_checkerboardCornerTurnProgram).comp ((selectFramedListGetD (prodBitEncoding N_checkerboardCornerTurnProgram B_checkerboardCornerTurnProgram) (0,false)).comp
    (original.fanout colors))
  let included := (singletonFramedList physicalCornerTurnRowBits).comp (original.fanout (root.fanout host))
  exact (selectByBool physicalCornerTurnRowsBits).comp
    (mark.fanout (included.fanout (constant Entry_checkerboardCornerTurnProgram physicalCornerTurnRowsBits [])))

private theorem cornerTurnEntry_run (frame : TurnFrame) (localIndex original : ℕ) :
    cornerTurnEntry.run (frame,localIndex,original) =
      if (frame.1.1[original]?.getD (0,false)).2 then
        [(original,
          frame.1.2[frame.2.1[frame.2.1[localIndex]?.getD 0]?.getD 0]?.getD 0,
          frame.1.2[frame.2.2[localIndex]?.getD 0]?.getD 0)]
      else [] := rfl

/-- The input of the corner turn program. -/
abbrev PhysicalCornerTurnInput := (NumericCheckerboardMap × NumericCheckerboardMap) × List ℕ
/-- The bit encoding of `PhysicalCornerTurnInput`. -/
abbrev physicalCornerTurnInputBits : BitEncoding PhysicalCornerTurnInput :=
  prodBitEncoding (prodBitEncoding checkerboardMapBits checkerboardMapBits) Row_checkerboardCornerTurnProgram

/-- Print a row for every physical incidence, in the order of the
current dart table. The public colours are computed only once. -/
def physicalCornerTurnProgram : Program PhysicalCornerTurnInput (List PhysicalCornerTurnRow)
    physicalCornerTurnInputBits physicalCornerTurnRowsBits := by
  let pair := projectFirst (prodBitEncoding checkerboardMapBits checkerboardMapBits) Row_checkerboardCornerTurnProgram
  let old := (projectFirst checkerboardMapBits checkerboardMapBits).comp pair
  let current := (projectSecond checkerboardMapBits checkerboardMapBits).comp pair
  let origins := projectSecond (prodBitEncoding checkerboardMapBits checkerboardMapBits) Row_checkerboardCornerTurnProgram
  let colors := (projectSecond B_checkerboardCornerTurnProgram Colours).comp (numberedCheckerboardDartRowsProgram.comp old)
  let rotate := (projectFirst Row_checkerboardCornerTurnProgram Row_checkerboardCornerTurnProgram).comp current
  let face := faceSuccessorTableProgram.comp current
  let frame := (colors.fanout origins).fanout (rotate.fanout face)
  exact (flattenFramedList physicalCornerTurnRowBits).comp
    ((retainedWordRow cornerTurnEntry).comp (frame.fanout ((enumerateFramedList N_checkerboardCornerTurnProgram).comp origins)))

/-- The printed rows are the two exact cyclic successor reads at
each black corner of the same live prefix. -/
theorem physicalCornerTurnProgram_exact
    {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
    (read : source.CheckerboardForestRead well state current valid origin)
    (lengths : state.1.1.length = current.dartCount)
    (inherited : ∀ d, colour.faceColour d = computedCheckerboardBit source (origin d)) :
    physicalCornerTurnProgram.run ((numericCheckerboardTables source,numericCheckerboardTables current),state.1.1) =
      (List.finRange current.dartCount).flatMap (fun d => if h : colour.faceColour d = true then
        [( (origin d).val,
           (origin (checkerboardCornerRootTurn colour ⟨d,h⟩).val).val,
           (origin (checkerboardCornerHostTurn colour ⟨d,h⟩).val).val)] else []) := by
  let ink := (List.ofFn fun d : Fin source.dartCount => (d.val,computedCheckerboardBit source d))
  let frame : TurnFrame := ((ink,state.1.1),numericSuccessorTable current.rotation,
    numericSuccessorTable current.faceRotation)
  have left :
      physicalCornerTurnProgram.run ((numericCheckerboardTables source,numericCheckerboardTables current),state.1.1) =
        (state.1.1.zipIdx.map (fun pair => cornerTurnEntry.run (frame,pair.2,pair.1))).flatten := by
    change (((enumerateFramedList N_checkerboardCornerTurnProgram).run state.1.1).map (fun indexed => cornerTurnEntry.run
      ((((numberedCheckerboardDartRowsProgram.run (numericCheckerboardTables source)).2,state.1.1),
        numericSuccessorTable current.rotation,faceSuccessorTableProgram.run (numericCheckerboardTables current)),indexed))).flatten = _
    rw [numberedCheckerboardDartRowsProgram_exact,faceSuccessorTableProgram_mapCode,enumerateFramedList_run]
    simp only [List.mapIdx_eq_zipIdx_map,List.map_map]
    rfl
  have zip : state.1.1.zipIdx = List.ofFn (fun d : Fin current.dartCount => ((origin d).val,d.val)) := by
    apply List.ext_getElem
    · simpa only [List.length_zipIdx,List.length_ofFn] using lengths
    · intro i hi hj
      have idx : i < current.dartCount := by simpa only [List.length_ofFn] using hj
      have fits : i < state.1.1.length := lengths.symm ▸ idx
      have address := read.address ⟨i,idx⟩
      rw [List.getElem?_eq_getElem fits,Option.getD_some] at address
      simp only [List.getElem_zipIdx,Nat.zero_add,List.getElem_ofFn]
      exact Prod.ext address.symm rfl
  rw [left,zip,List.ofFn_eq_map (f := fun d : Fin current.dartCount => ((origin d).val,d.val)),
    List.map_map,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro d _
  change cornerTurnEntry.run (frame,d.val,(origin d).val) = _
  rw [cornerTurnEntry_run]
  have originalFits : (origin d).val < ink.length := by simp [ink]
  change (if (ink[(origin d).val]?.getD (0,false)).2 then _ else []) = _
  rw [List.getElem?_eq_getElem originalFits,Option.getD_some]
  simp only [ink,List.getElem_ofFn,← inherited]
  by_cases black : colour.faceColour d = true
  · simp only [ite_eq_left black,dite_eq_left black,checkerboardCornerRootTurn_val,checkerboardCornerHostTurn_val]
    dsimp only [frame]
    rw [numericSuccessorTable_getD,numericSuccessorTable_getD,numericSuccessorTable_getD,
      ← read.address,← read.address]
  · simp only [ite_eq_right black,dite_eq_right black]

end SymPlGH.Record
