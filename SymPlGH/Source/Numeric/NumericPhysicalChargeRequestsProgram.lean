module

public import SymPlGH.Source.Numeric.NumericPhysicalLocalChargeRequestProgram
public import SymPlGH.Source.Numeric.NumericPhysicalRootChargeRequestProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid full physical charge-request list

The physical prefix-site printer enumerates local sites. A retained
row prints each complete local request from the same source tables.
The dual-root request is printed once and appended last.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalChargeRequestsProgram := natBitEncoding
abbrev LN_numericPhysicalChargeRequestsProgram := listBitEncoding N_numericPhysicalChargeRequestsProgram
abbrev NumericPhysicalChargeRequestsProgram.NN := prodBitEncoding N_numericPhysicalChargeRequestsProgram N_numericPhysicalChargeRequestsProgram
open NumericPhysicalChargeRequestsProgram
abbrev NumericPhysicalChargeRequestsProgram.LNN := listBitEncoding NN
abbrev NumericPhysicalChargeRequestsProgram.Letter := prodBitEncoding N_numericPhysicalChargeRequestsProgram boolBitEncoding
abbrev NumericPhysicalChargeRequestsProgram.Word := listBitEncoding Letter
abbrev NumericPhysicalChargeRequestsProgram.RequestEncoding :=
  prodBitEncoding NN Word
abbrev RequestsEncoding := listBitEncoding RequestEncoding
abbrev NumericPhysicalChargeRequestsProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalChargeRequestsProgram LN_numericPhysicalChargeRequestsProgram) N_numericPhysicalChargeRequestsProgram
abbrev NumericPhysicalChargeRequestsProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN_numericPhysicalChargeRequestsProgram
abbrev InputEncoding_numericPhysicalChargeRequestsProgram := prodBitEncoding SourceEncoding N_numericPhysicalChargeRequestsProgram
abbrev NumericPhysicalChargeRequestsProgram.Input :=
  ((((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ)

/-- Print all local-prefix requests in physical site order, then the
root request, from framed map and certificate data. -/
noncomputable def numericPhysicalChargeRequestsProgram :
    Program Input (List ((ℕ × ℕ) × List (ℕ × Bool)))
      InputEncoding_numericPhysicalChargeRequestsProgram RequestsEncoding := by
  let source : Program _ _ InputEncoding_numericPhysicalChargeRequestsProgram SourceEncoding :=
    projectFirst SourceEncoding N_numericPhysicalChargeRequestsProgram
  let sites : Program _ _ InputEncoding_numericPhysicalChargeRequestsProgram LNN :=
    numericPhysicalPrefixSitesProgram.comp source
  let localRequests : Program _ _ InputEncoding_numericPhysicalChargeRequestsProgram
      RequestsEncoding :=
    (retainedWordRow
      numericPhysicalLocalChargeRequestProgram).comp
        (source.fanout sites)
  let rootRequest : Program _ _ InputEncoding_numericPhysicalChargeRequestsProgram
      RequestEncoding :=
    numericPhysicalRootChargeRequestProgram
  let rootRow : Program _ _ InputEncoding_numericPhysicalChargeRequestsProgram RequestsEncoding :=
    (singletonFramedList RequestEncoding).comp rootRequest
  exact (appendFramedList RequestEncoding).comp
    (localRequests.fanout rootRow)

/-- The charge requests are the local requests of the prefix sites followed by the root request. -/
@[simp] theorem numericPhysicalChargeRequestsProgram_run
    (source : ((List ℕ × List ℕ) × ℕ) × List ℕ)
    (dualRoot : ℕ) :
    numericPhysicalChargeRequestsProgram.run
      (source, dualRoot) =
      (numericPhysicalPrefixSitesProgram.run source).map
        (fun site =>
          numericPhysicalLocalChargeRequestProgram.run
            (source, site)) ++
        [numericPhysicalRootChargeRequestProgram.run
          (source, dualRoot)] := by
  simp [numericPhysicalChargeRequestsProgram]

end SymPlGH.Source
