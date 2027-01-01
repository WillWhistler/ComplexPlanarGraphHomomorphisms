module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamPaidFans
public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Read the fan payments from the original signed word address

The emitted receipt names the same source before and after the
fan visits. Its source handle selects the native payment row.
The original shore and the conjugation character fix both scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonSeamTapePayments := natBitEncoding
abbrev Names_blackBigonSeamTapePayments := listBitEncoding N_blackBigonSeamTapePayments
abbrev BlackBigonSeamTapePayments.Position := prodBitEncoding N_blackBigonSeamTapePayments (prodBitEncoding N_blackBigonSeamTapePayments N_blackBigonSeamTapePayments)
open BlackBigonSeamTapePayments
abbrev Seam := prodBitEncoding Names_blackBigonSeamTapePayments Position
abbrev BlackBigonSeamTapePayments.Receipt := blackBigonStripReceiptBits
abbrev B_blackBigonSeamTapePayments := boolBitEncoding

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "LedgerBits" => scalarLedgerBits G k
local notation "Factor" => NativePassageFactors E
local notation "F" => nativePassageFactorsBits G k
local notation "Rows" => listBitEncoding F
local notation "Input" => prodBitEncoding Receipt Rows
local notation "Output" => optionBitEncoding (prodBitEncoding LedgerBits LedgerBits)

/-- Follow the original strip in the receipt's registry to the
native projector and both shore payments at that exact word address. -/
def seamFanTapeFactorRowProgram :
    Program (BlackBigonStripReceipt × List Factor) (Option Factor) Input (optionBitEncoding F) := by
  let seam := (projectSecond liveHostProjectorMarkBits Seam).comp (projectFirst Receipt Rows)
  let registry := (projectFirst Names_blackBigonSeamTapePayments Position).comp seam
  let address := (projectFirst N_blackBigonSeamTapePayments (prodBitEncoding N_blackBigonSeamTapePayments N_blackBigonSeamTapePayments)).comp ((projectSecond Names_blackBigonSeamTapePayments Position).comp seam)
  let row := (selectOptionalFramedList N_blackBigonSeamTapePayments).comp (address.fanout registry)
  exact (bindOptionWithRetained (selectOptionalFramedList F) 0).comp (row.fanout (projectSecond Receipt Rows))

/-- Select one exact source row and apply the fixed conjugation
on the reverse branch. Both payments stay in the common ledger. -/
def blackBigonSeamFanTapePaymentsProgram (turn : E →* E) :
    Program (BlackBigonStripReceipt × List Factor) (Option (E × E)) Input Output := by
  let receipt := projectFirst Receipt Rows
  let mark := (projectFirst liveHostProjectorMarkBits Seam).comp receipt
  let side := (projectFirst B_blackBigonSeamTapePayments N_blackBigonSeamTapePayments).comp mark
  let row := seamFanTapeFactorRowProgram (G := G) (k := k)
  let paid := ((projectSecond LedgerBits (prodBitEncoding LedgerBits LedgerBits)).comp
      ((optionGetD F (1, 1, 1)).comp row))
  let live := (selectByBool LedgerBits).comp (side.fanout
      (((projectSecond LedgerBits LedgerBits).comp paid).fanout ((projectFirst LedgerBits LedgerBits).comp paid)))
  let found := (optionIsSome F).comp row
  let result := (optionSome (prodBitEncoding LedgerBits LedgerBits)).comp (((ledgerHomProgram turn).comp live).fanout
      live)
  exact (selectByBool Output).comp (found.fanout (result.fanout (constant Input Output none)))

attribute [local irreducible] ledgerHomProgram seamFanTapeFactorRowProgram

namespace NativeArchivedHostStrip

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n}

end NativeArchivedHostStrip

namespace BlackBigonOneStripCut

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {host : ProjectedHostTree} {mark : LiveHostProjectorMark}

end BlackBigonOneStripCut

end SymPlGH.Record
