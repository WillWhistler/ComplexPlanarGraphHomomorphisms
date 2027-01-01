module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitial
public import SymPlGH.Problem.BlackFace.BlackFacePaidDecoder

/-!
# Recover the marked input value from an entrance answer and its ledger
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

abbrev OriginalEntranceDecodeProgram.A := FieldedNonzeroConnectedInput D.residuePalette
open OriginalEntranceDecodeProgram
abbrev OriginalEntranceDecodeProgram.X := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev F_originalEntranceDecodeProgram := D.presentation.field.toValueCodecPresentation
abbrev OriginalEntranceDecodeProgram.V := valueBitEncoding (F_originalEntranceDecodeProgram D)
abbrev U_originalEntranceDecodeProgram := listBitEncoding unitBitEncoding
abbrev W_originalEntranceDecodeProgram := prodBitEncoding U_originalEntranceDecodeProgram U_originalEntranceDecodeProgram
abbrev E_originalEntranceDecodeProgram := prodBitEncoding (V D) (V D)
local notation "B" => prodBitEncoding (X D) (E_originalEntranceDecodeProgram D)
local notation "K" => (F_originalEntranceDecodeProgram D).K

def signedMarkerProgram : Program (A D) (List Unit) (X D) U_originalEntranceDecodeProgram :=
  let seed := fieldedNonzeroConnectedSeedProgram D.residuePalette
  let marks := (fieldedCheckerboardScaleMarkers D.presentation).restrictInput
    (predicate := HasCheckerboardSeed D.presentation)
  let erase := Program.eraseSubtype (seededCheckerboardInputBits D.presentation)
    (HasEvenCheckerboardLaw D.residuePalette)
  (projectSecond U_originalEntranceDecodeProgram U_originalEntranceDecodeProgram).comp ((projectFirst W_originalEntranceDecodeProgram W_originalEntranceDecodeProgram).comp (marks.comp (erase.comp seed)))

variable (scale : (F_originalEntranceDecodeProgram D).K)

/-- Divide by the emitted row payment and by one copy of the
original chart factor for each actual negative edge. -/
def fieldedOriginalEntranceDecodeProgram : Program (A D × ((F_originalEntranceDecodeProgram D).K × (F_originalEntranceDecodeProgram D).K)) K (B) (V D) :=
  let input := projectFirst (X D) (E_originalEntranceDecodeProgram D)
  let scalars := projectSecond (X D) (E_originalEntranceDecodeProgram D)
  let bound := (signedMarkerProgram D).comp input
  let n := (checkerboardScalePowerProgram (F_originalEntranceDecodeProgram D)).comp ((constant (B) (V D) scale).fanout bound)
  let payment := (projectFirst (V D) (V D)).comp scalars
  let value := (projectSecond (V D) (V D)).comp scalars
  let divisor := (bitizedFieldMultiplicationProgram (F_originalEntranceDecodeProgram D)).comp (payment.fanout n)
  (bitizedFieldDivisionProgram (F_originalEntranceDecodeProgram D)).comp (value.fanout divisor)

end SymPlGH.Record
