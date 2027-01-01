module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwo
public import SymPlGH.Problem.Checkerboard.CheckerboardReplaySeed
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayClosedFold

/-!
# Costed replay of the original checkerboard trace

The original input supplies both the initial recipe and the numbered
trace. One polynomial cap bounds the encoded prefix states of the
fold. Its branch equations use the selected original cut, including
the printed terminal bit of a folded white petal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "State" => CheckerboardReplayState G k
local notation "Move" => CheckerboardReplayCutProgram G k
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Result" => optionBitEncoding StateBits

abbrev CheckerboardReplayProgram.Step := fieldedCheckerboardStepBits
open CheckerboardReplayProgram

/-- The terminal bit of the original row selects the closed fold. -/
def checkerboardReplayFoldedWhiteProgram (openFold : Move) : Move :=
  let flag := foldedWhiteTerminalBitProgram.comp (projectSecond StateBits Step)
  (selectByBool Result).comp (flag.fanout (checkerboardReplayClosedFoldProgram.fanout openFold))

/-- The folded-white replay closes the fold when the terminal bit is set and runs the open fold
    otherwise. -/
@[simp] theorem checkerboardReplayFoldedWhiteProgram_run (openFold : Move) (state : State)
    (step : FieldedCheckerboardStep) :
    (checkerboardReplayFoldedWhiteProgram openFold).run (state,step) =
      if foldedWhiteTerminalBitProgram.run step then checkerboardReplayClosedFoldProgram.run (state,step)
      else openFold.run (state,step) := by
  simp only [checkerboardReplayFoldedWhiteProgram,Program.comp_run,Program.fanout_run,
    projectSecond_run,selectByBool_run]

set_option maxRecDepth 2400 in
/-- All numbered branches act on the same current recipe. -/
def checkerboardReplayNumberedBranch (left right : E) (menu : List Factors) (turn : E →* E)
    (whiteBigon openFold : Move) : Fin 5 → Move :=
  checkerboardReplayBranch left right menu turn (checkerboardDegreeTwoReplayProgram turn left right menu)
    whiteBigon (checkerboardReplayFoldedWhiteProgram openFold)

set_option maxRecDepth 2400 in
/-- The selected row supplies the tag for the shared move compiler. -/
def checkerboardReplayNumberedMoveProgram (left right : E) (menu : List Factors) (turn : E →* E)
    (whiteBigon openFold : Move) :
    Program (Option State × FieldedCheckerboardStep) (Option State) (prodBitEncoding Result Step) Result :=
  checkerboardReplayMoveProgram left right menu turn (checkerboardDegreeTwoReplayProgram turn left right menu)
    whiteBigon (checkerboardReplayFoldedWhiteProgram openFold)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_checkerboardReplayProgram := FieldedNonzeroConnectedInput D.residuePalette
abbrev InputBits_checkerboardReplayProgram := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev source (x : Input_checkerboardReplayProgram D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input_checkerboardReplayProgram D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardReplayClosedFoldProgram checkerboardReplayClosedFoldReadProgram checkerboardDegreeTwoReplayProgram

set_option maxRecDepth 2400 in
/-- Compile the numbered fold from a costed producer of its initial recipe. -/
def framedCheckerboardReplayFromProgram (left right : E) (menu : List Factors) (turn : E →* E)
    (whiteBigon openFold : Move) (D : FramedProductData P R)
    (seed : Program (Input_checkerboardReplayProgram D) (Option State) (InputBits_checkerboardReplayProgram D) Result) (coefficient degree : ℕ) :
    Program (Input_checkerboardReplayProgram D) (Option State) (InputBits_checkerboardReplayProgram D) Result :=
  fieldedCheckerboardReplayProgram D.residuePalette Result
    (checkerboardReplayNumberedMoveProgram left right menu turn whiteBigon openFold)
    (InputBits_checkerboardReplayProgram D) (fieldedNonzeroConnectedEdgefulProgram D.residuePalette) seed none coefficient degree

/-- Replay from the basic host and decoder entrance. -/
def framedCheckerboardReplayProgram (left right : E) (menu : List Factors) (turn : E →* E)
    (whiteBigon openFold : Move) (D : FramedProductData P R) (coefficient degree : ℕ) :
    Program (Input_checkerboardReplayProgram D) (Option State) (InputBits_checkerboardReplayProgram D) Result :=
  framedCheckerboardReplayFromProgram left right menu turn whiteBigon openFold D
    (framedInitialCheckerboardReplayStateProgram D) coefficient degree

attribute [local irreducible] framedInitialCheckerboardReplayStateProgram initialCheckerboardReplayState
  checkerboardReplayNumberedMoveProgram checkerboardReplayNumberedBranch

end SymPlGH.Record
