module

public import SymPlGH.Problem.NativeRight.NativeRightTailMateLabel
public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitProgram

/-!
# Print both original carry labels of a right site

The old tail ends at the specified source. The opposite carry
feeds the field on its return from that same source. Both labels
are fixed-table reads of the exact old signed arm count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.Bridge.FiniteNetworkCyclicSmith (fixedNaturalModuloProgram fixedNaturalModuloProgram_run)

variable {period phasePeriod : ℕ}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

abbrev N_nativeRightCarryNumbers := natBitEncoding
abbrev Pair_nativeRightCarryNumbers := prodBitEncoding N_nativeRightCarryNumbers N_nativeRightCarryNumbers
abbrev Site_nativeRightCarryNumbers := checkerboardSiteSocketControlBits

/-- Use the same fixed original carrier alphabet on both directed labels. -/
def rightCarryNumber : RightCarryLabel period phasePeriod ≃ Fin (Fintype.card (RightCarryLabel period phasePeriod)) :=
  Fintype.equivFin _

/-- Print the two exact ends of the old tail and its complementary
grade in the same numbered alphabet. -/
def rightTailCarryNumbers (m : ℕ) : ℕ × ℕ :=
  let a := endsAt divides twoPower last m
  ((rightCarryNumber a).val,(rightCarryNumber a.mate).val)

/-- Print both carry labels at the original signed arm count. -/
def rightTailCarryNumbersProgram : Program CheckerboardSiteSocketControl (ℕ × ℕ) Site_nativeRightCarryNumbers Pair_nativeRightCarryNumbers :=
  let count := unaryToBinary.comp checkerboardSiteArmCountProgram
  let residue := (fixedNaturalModuloProgram period).comp count
  let table := constant Site_nativeRightCarryNumbers (listBitEncoding Pair_nativeRightCarryNumbers)
    (List.ofFn fun k : Fin period => rightTailCarryNumbers divides twoPower last k.val)
  (selectFramedListGetD Pair_nativeRightCarryNumbers (0,0)).comp (residue.fanout table)

end SymPlGH.Record
