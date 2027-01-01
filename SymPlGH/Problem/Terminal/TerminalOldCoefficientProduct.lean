module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedFullRecord
public import SymPlGH.Problem.NormLedgerRoots
public import SymPlGH.Statement.ScalarLedgerListProduct

/-!
# Multiply the surviving old coefficients on one assignment

The live roots are read in the numbered owner order saved by the
terminal cut. Every factor takes the same logical label assignment.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2750

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Optional" => optionBitEncoding L
local notation "Options" => listBitEncoding Optional

/-- A local zero kills the product. The empty coefficient list has value one. -/
def terminalLedgerProductProgram : Program (List (Option E)) (Option E) Options Optional := by
  let live := allBoolFramedListProgram.comp (mapFramedList (optionIsSome L))
  let product := scalarLedgerListProductProgram.comp (mapFramedList (optionGetD L 1))
  exact (selectByBool Optional).comp (live.fanout
    (((optionSome L).comp product).fanout (constant Options Optional none)))

variable {Kind : Type} {a w cols d : ℕ} (kindBits : BitEncoding Kind)

local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "FullBits" => checkerboardClosedFullRecordBits kindBits a w cols
local notation "Labels" => listBitEncoding (finBitEncoding d)
local notation "Input" => (Full × List (Fin d))
local notation "InputBits" => prodBitEncoding FullBits Labels
local notation "Keys" => listBitEncoding natBitEncoding

private def terminalCoefficientRootsProgram : Program Full (List ℕ) FullBits Keys := by
  let old := prodBitEncoding (closedWordOwnerReportBits kindBits a w cols)
    (prodBitEncoding natBitEncoding terminalPaidOccurrenceRowsBits)
  let tape := prodBitEncoding (terminalOwnerLedgerTapeBits kindBits a w) terminalOccurrenceChartBits
  let recipes := listBitEncoding (optionBitEncoding terminalFoldedRecipeBits)
  let roots := prodBitEncoding foldedOwnerSourceArchiveBits Keys
  exact (projectSecond foldedOwnerSourceArchiveBits Keys).comp ((projectSecond recipes roots).comp
    ((projectSecond tape terminalFoldedCoefficientRecordBits).comp
      (projectSecond old (prodBitEncoding tape terminalFoldedCoefficientRecordBits))))

private theorem terminalCoefficientRootsProgram_run (out : Full) :
    (terminalCoefficientRootsProgram kindBits).run out = out.2.2.2.2 := rfl

variable (read : Program ((CheckerboardClosedFullRecord Kind a w cols × List (Fin d)) × ℕ)
  (Option (ScalarLedger G k))
  (prodBitEncoding (prodBitEncoding (checkerboardClosedFullRecordBits kindBits a w cols)
    (listBitEncoding (finBitEncoding d))) natBitEncoding)
  (optionBitEncoding (scalarLedgerBits G k)))

end SymPlGH.Record
