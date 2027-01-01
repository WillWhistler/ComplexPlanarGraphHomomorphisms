module

public import SymPlGH.Source.Numeric.NumericOddBoundaryRowsProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Print the initial mate columns for odd curve routing

The local column pairs consecutive port positions. The physical edge
column pairs consecutive flag positions. Write the effective mate
column by enumerating the dense flags and reading one port mate or
fixed boundary flag for each.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev NumericOddInitialColumnsProgram.N := natBitEncoding
open NumericOddInitialColumnsProgram
abbrev NumericOddInitialColumnsProgram.U := unitBitEncoding
abbrev NumericOddInitialColumnsProgram.LN := listBitEncoding N
abbrev NumericOddInitialColumnsProgram.LU := listBitEncoding U
abbrev NumericOddInitialColumnsProgram.LLN := listBitEncoding LN
abbrev NumericOddInitialColumnsProgram.NN := prodBitEncoding N N
abbrev NumericOddInitialColumnsProgram.LNN := listBitEncoding NN

/-- The mate of a position when each adjacent ordered pair is joined. -/
def numericAdjacentPosition (i : ℕ) : ℕ :=
  if i % 2 = 1 then i - 1 else i + 1

noncomputable def numericAdjacentPositionProgram : Program ℕ ℕ N N := by
  let down := subtract.comp ((Program.identity N).fanout (constant N N 1))
  exact (selectByBool N).comp (parity.fanout (down.fanout successor))

@[simp] theorem numericAdjacentPositionProgram_run (i : ℕ) :
    numericAdjacentPositionProgram.run i = numericAdjacentPosition i := by
  by_cases odd : i % 2 = 1 <;> simp [numericAdjacentPositionProgram,numericAdjacentPosition,odd]

noncomputable def framedPositionRoster {A : Type} (bits : BitEncoding A) :
    Program (List A) (List ℕ) (listBitEncoding bits) LN :=
  (mapFramedList (projectFirst N bits)).comp (enumerateFramedList bits)

@[simp] theorem framedPositionRoster_run {A : Type} (bits : BitEncoding A) (row : List A) :
    (framedPositionRoster bits).run row = List.range row.length := by
  simp only [framedPositionRoster,Program.comp_run,mapFramedList_run,enumerateFramedList_run,
    List.mapIdx_eq_ofFn,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact List.map_coe_finRange_eq_range

/-- Print one adjacent mate per frame, using the physical number of frames. -/
noncomputable def numericAdjacentColumnProgram {A : Type} (bits : BitEncoding A) :
    Program (List A) (List ℕ) (listBitEncoding bits) LN :=
  (mapFramedList numericAdjacentPositionProgram).comp (framedPositionRoster bits)

/-- The adjacent column lists the adjacent position of every index. -/
@[simp] theorem numericAdjacentColumnProgram_run {A : Type} (bits : BitEncoding A) (row : List A) :
    (numericAdjacentColumnProgram bits).run row = (List.range row.length).map numericAdjacentPosition := by
  simp only [numericAdjacentColumnProgram,Program.comp_run,mapFramedList_run,framedPositionRoster_run]
  exact congrArg (fun f : ℕ → ℕ => (List.range row.length).map f)
    (funext numericAdjacentPositionProgram_run)

/-- Two flag-clock frames for every original edge and every added boundary edge. -/
noncomputable def numericOddFlagClockProgram {E : Type} (edgeBits : BitEncoding E) :
    Program (List E × List ℕ) (List Unit) (prodBitEncoding (listBitEncoding edgeBits) LN) LU := by
  let edges := projectFirst (listBitEncoding edgeBits) LN
  let odds := projectSecond (listBitEncoding edgeBits) LN
  let oldClock := (mapFramedList (constant edgeBits U ())).comp edges
  let newClock := (mapFramedList (constant N U ())).comp odds
  let clock := (appendFramedList U).comp (oldClock.fanout newClock)
  let twice := (mapFramedList (constant U LU [(),()])).comp clock
  exact (flattenFramedList U).comp twice

/-- The flag clock has twice the number of edges plus odd rows entries. -/
@[simp] theorem numericOddFlagClockProgram_length {E : Type} (bits : BitEncoding E)
    (edges : List E) (odds : List ℕ) :
    ((numericOddFlagClockProgram bits).run (edges,odds)).length = 2 * (edges.length + odds.length) := by
  simp [numericOddFlagClockProgram,List.length_flatten,Function.comp_def,Nat.add_mul,Nat.mul_comm]

noncomputable def numericAdjacentFlagPairProgram :
    Program (List ℕ × (ℕ × ℕ)) (ℕ × ℕ) (prodBitEncoding LN NN) NN := by
  let row := projectFirst LN NN
  let entry := projectSecond LN NN
  let i := (projectFirst N N).comp entry
  let flag := (projectSecond N N).comp entry
  let mate := numericAdjacentPositionProgram.comp i
  exact flag.fanout ((selectFramedListGetD N 0).comp (mate.fanout row))

/-- Accessible flag–mate pairs for one ordered row. -/
noncomputable def numericAdjacentFlagRowProgram : Program (List ℕ) (List (ℕ × ℕ)) LN LNN :=
  (indexedRetainedWordRow numericAdjacentFlagPairProgram).comp
    ((Program.identity LN).fanout (Program.identity LN))

/-- The adjacent flag row pairs each flag with the flag at its adjacent position. -/
@[simp] theorem numericAdjacentFlagRowProgram_run (row : List ℕ) :
    numericAdjacentFlagRowProgram.run row =
      row.mapIdx (fun i flag => (flag,row[numericAdjacentPosition i]?.getD 0)) := by
  simp [numericAdjacentFlagRowProgram,numericAdjacentFlagPairProgram]

/-- Keyed effective mates on all internal ports and boundary flags. -/
noncomputable def numericInitialFlagPairsProgram :
    Program (List (List ℕ) × List ℕ) (List (ℕ × ℕ)) (prodBitEncoding LLN LN) LNN := by
  let ports := projectFirst LLN LN
  let boundary := projectSecond LLN LN
  let localPairs := ((flattenFramedList NN).comp (mapFramedList numericAdjacentFlagRowProgram)).comp ports
  let fixedBoundary := (mapFramedList ((Program.identity N).fanout (Program.identity N))).comp boundary
  exact (appendFramedList NN).comp (localPairs.fanout fixedBoundary)

/-- The initial flag pairs are the adjacent pairs of all port rows and each boundary flag paired
    with itself. -/
@[simp] theorem numericInitialFlagPairsProgram_run (ports : List (List ℕ)) (boundary : List ℕ) :
    numericInitialFlagPairsProgram.run (ports,boundary) =
      ports.flatMap numericAdjacentFlagRowProgram.run ++ boundary.map (fun flag => (flag,flag)) := by
  simp only [numericInitialFlagPairsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,flattenFramedList_run,mapFramedList_run,appendFramedList_run]
  rfl

noncomputable def numericFlagPairLookupProgram :
    Program ((List ℕ × List (ℕ × ℕ)) × ℕ) ℕ (prodBitEncoding (prodBitEncoding LN LNN) N) N := by
  let entries := projectFirst (prodBitEncoding LN LNN) N
  let keys := (projectFirst LN LNN).comp entries
  let pairs := (projectSecond LN LNN).comp entries
  let flag := projectSecond (prodBitEncoding LN LNN) N
  let atFlag := (firstIndexFramedList N).comp (flag.fanout keys)
  let pair := (selectFramedListGetD NN (0,0)).comp (atFlag.fanout pairs)
  exact (projectSecond N N).comp pair

@[simp] theorem numericFlagPairLookupProgram_run
    (keys : List ℕ) (pairs : List (ℕ × ℕ)) (flag : ℕ) :
    numericFlagPairLookupProgram.run ((keys,pairs),flag) =
      (pairs[keys.idxOf flag]?.getD (0,0)).2 := by
  simp [numericFlagPairLookupProgram]

end SymPlGH.Source
