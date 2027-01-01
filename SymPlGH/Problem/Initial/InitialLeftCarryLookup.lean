module

public import SymPlGH.Problem.Initial.InitialRightCarryLookup

/-!
# Read the mirrored carry at the original left decoder address

The original combined numbering already starts with the left sites.
The selected mark and the mirrored carry read that same left row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

abbrev Input_initialLeftCarryLookup := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_initialLeftCarryLookup := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev N_initialLeftCarryLookup := natBitEncoding
abbrev InitialLeftCarryLookup.Tag := prodBitEncoding boolBitEncoding N_initialLeftCarryLookup
open InitialLeftCarryLookup
abbrev InitialLeftCarryLookup.Numbers := prodBitEncoding N_initialLeftCarryLookup N_initialLeftCarryLookup
abbrev Site_initialLeftCarryLookup := checkerboardSiteSocketControlBits
abbrev Marks_initialLeftCarryLookup := listBitEncoding (valueBitEncoding D.presentation.field.toValueCodecPresentation)
abbrev InitialLeftCarryLookup.Roots := listBitEncoding (checkerboardInitialRootBits D.presentation)

def rootCarryNumbers :
    Program (CheckerboardInitialRoot D.presentation) (ℕ × ℕ) (checkerboardInitialRootBits D.presentation) Numbers :=
  (rightTailCarryNumbersProgram divides twoPower last).comp (projectFirst Site_initialLeftCarryLookup (Marks_initialLeftCarryLookup D))

/-- Look up the left carry without shifting the original site numeral. -/
def framedInitialLeftCarryLookup : Program (Input_initialLeftCarryLookup D) (Option (ℕ × ℕ)) (I_initialLeftCarryLookup D) (optionBitEncoding Numbers) :=
  let decoded := (projectFirst N_initialLeftCarryLookup (optionBitEncoding Tag)).comp (framedInitialDegreeTwoDecoderLabelProgram D)
  let roster := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits D.presentation)).comp
    (fieldedCheckerboardInitialRosterProgram D.residuePalette)
  let roots := (projectFirst (prodBitEncoding (Roots D) (Roots D)) _).comp roster
  let left := (mapFramedList (rootCarryNumbers D divides twoPower last)).comp
    ((projectFirst (Roots D) (Roots D)).comp roots)
  (selectOptionalFramedList Numbers).comp (decoded.fanout left)

end SymPlGH.Record
