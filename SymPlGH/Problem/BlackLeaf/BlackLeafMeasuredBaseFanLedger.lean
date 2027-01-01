module

public import SymPlGH.Problem.BlackLeaf.BlackLeafMeasuredBaseFan
public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseFanLedger

/-!
# Price the surviving base on the measured tag-two reply

The price writer reads the entering word once and prices only
the second stack. Its output retains the paid tip, surviving
group, and next path banks of the measured fan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E

abbrev N_blackLeafMeasuredBaseFanLedger := natBitEncoding
abbrev Names_blackLeafMeasuredBaseFanLedger := listBitEncoding N_blackLeafMeasuredBaseFanLedger
abbrev Input_blackLeafMeasuredBaseFanLedger := blackLeafMeasuredBaseFanInputBits
abbrev BlackLeafMeasuredBaseFanLedger.Out := blackLeafFrozenBaseFanOutputBits
open BlackLeafMeasuredBaseFanLedger

def measuredBaseFanPriceRows (leftUnit rightUnit : E) (menu : List Factors) (turn : E →* E) :
    Program (BlackLeafFrozenBaseFanOutput × BlackLeafMeasuredBaseFanInput)
      (List (Option (BlackBigonStackPaidFan G k))) (prodBitEncoding Out Input_blackLeafMeasuredBaseFanLedger)
      (listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k))) := by
  let input := projectSecond Out Input_blackLeafMeasuredBaseFanLedger
  let stack := (projectFirst blackLeafFrozenStackInputBits Names_blackLeafMeasuredBaseFanLedger).comp input
  let request := blackLeafResolvedFreezeInputBits liveCornerLiteralRootInputBits
  let word := (projectFirst addressedWordBits N_blackLeafMeasuredBaseFanLedger).comp ((projectFirst groupedWordStateBits Names_blackLeafMeasuredBaseFanLedger).comp
    ((projectSecond request (prodBitEncoding groupedWordStateBits Names_blackLeafMeasuredBaseFanLedger)).comp stack))
  exact (blackLeafBaseFanPriceRowsProgram leftUnit rightUnit menu turn).comp ((projectFirst Out Input_blackLeafMeasuredBaseFanLedger).fanout word)

/-- Attach the printed base prices to the original measured tag-two response. -/
def blackLeafMeasuredBaseFanLedgerProgram (leftUnit rightUnit : E) (menu : List Factors) (turn : E →* E) :
    Program BlackLeafMeasuredBaseFanInput (Option (BlackLeafBaseFanLedgerOutput G k)) Input_blackLeafMeasuredBaseFanLedger
      (optionBitEncoding (blackLeafBaseFanLedgerOutputBits G k)) :=
  (mapOptionWithRetained (measuredBaseFanPriceRows leftUnit rightUnit menu turn) default).comp
    (blackLeafMeasuredBaseFanProgram.fanout (Program.identity Input_blackLeafMeasuredBaseFanLedger))

attribute [local irreducible] blackLeafBaseFanPriceRowsProgram blackLeafMeasuredBaseFanProgram
  blackLeafFrozenBaseFanProgram blackBigonProjectedMarksProgram nativePassageLedgerProgram
  blackBigonStackPaidFansProgram

end SymPlGH.Record
