module

public import SymPlGH.Problem.NativeRight.NativeRightCarryNumbers
public import SymPlGH.Problem.Initial.InitialDegreeTwoDecoderLabel
public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster

/-!
# Read the original right carry at the selected first decoder

The same combined site address reads the original mark and the
carry pair. The right row's index is obtained by removing the
unchanged count of left roots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev N := natBitEncoding
private abbrev Tag := prodBitEncoding boolBitEncoding N
private abbrev Numbers := prodBitEncoding N N
private abbrev Site := checkerboardSiteSocketControlBits
private abbrev Marks := listBitEncoding (valueBitEncoding D.presentation.field.toValueCodecPresentation)
private abbrev Roots := listBitEncoding (checkerboardInitialRootBits D.presentation)

end SymPlGH.Record
