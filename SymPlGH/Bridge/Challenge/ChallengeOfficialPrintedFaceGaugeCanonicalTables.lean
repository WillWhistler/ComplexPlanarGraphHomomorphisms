module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceLabelRowProgram
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Official face-gauge writer with source-printed map tables

The ordered official rows determine the primal numeric rotation and
pairing tables. Their standard-TM2 printers feed the complete
source-paid face-gauge writer, leaving only the selected primal
tree darts and the two root identifiers as supplied numeric fields.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_challengeOfficialPrintedFaceGaugeCanonicalTables := natBitEncoding
abbrev LN_challengeOfficialPrintedFaceGaugeCanonicalTables := listBitEncoding N_challengeOfficialPrintedFaceGaugeCanonicalTables
abbrev Primal := List ℕ × ℕ
abbrev SourceInput_challengeOfficialPrintedFaceGaugeCanonicalTables := NumericCode × Primal
abbrev Input_challengeOfficialPrintedFaceGaugeCanonicalTables := SourceInput_challengeOfficialPrintedFaceGaugeCanonicalTables × ℕ
abbrev SourceEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables :=
  prodBitEncoding numericCodeBitEncoding
    (prodBitEncoding LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables)
abbrev InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables := prodBitEncoding SourceEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables

/-- Standard-TM2 full face-gauge writer from a proof-free official
code, selected primal tree-dart row, primal root and dual root. The
rotation, pairing, cyclic family labels and complete CSP rows are all
computed by composed source programs. -/
noncomputable def officialPrintedFaceGaugeCanonicalTablesProgram
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program Input_challengeOfficialPrintedFaceGaugeCanonicalTables RawInstance InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables
      RawInstance.complexityBitEncoding := by
  let source : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables SourceEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    projectFirst SourceEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables
  let dualRoot : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    projectSecond SourceEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables
  let code : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables numericCodeBitEncoding :=
    (projectFirst numericCodeBitEncoding (prodBitEncoding LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables)).comp
      source
  let primal : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables (prodBitEncoding LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables) :=
    (projectSecond numericCodeBitEncoding (prodBitEncoding LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables)).comp
      source
  let selected : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables LN_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    (projectFirst LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables).comp primal
  let primalRoot : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    (projectSecond LN_challengeOfficialPrintedFaceGaugeCanonicalTables N_challengeOfficialPrintedFaceGaugeCanonicalTables).comp primal
  let pairing : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables LN_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    numericRawPairingTableProgram.comp code
  let rotation : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables LN_challengeOfficialPrintedFaceGaugeCanonicalTables :=
    numericRawRotationTableProgram.comp code
  let physical : Program _ _ InputEncoding_challengeOfficialPrintedFaceGaugeCanonicalTables
      (prodBitEncoding
        (prodBitEncoding (prodBitEncoding LN_challengeOfficialPrintedFaceGaugeCanonicalTables LN_challengeOfficialPrintedFaceGaugeCanonicalTables) N_challengeOfficialPrintedFaceGaugeCanonicalTables) LN_challengeOfficialPrintedFaceGaugeCanonicalTables) :=
    ((pairing.fanout selected).fanout primalRoot).fanout rotation
  exact (officialPrintedFaceGaugeFullProgram palette states).comp
    ((code.fanout physical).fanout dualRoot)

/-- The canonical tables program computes the face gauge tables. -/
@[simp] theorem officialPrintedFaceGaugeCanonicalTablesProgram_run
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G)
    (code : NumericCode) (selected : List ℕ)
    (primalRoot dualRoot : ℕ) :
    (officialPrintedFaceGaugeCanonicalTablesProgram palette states).run
      ((code, (selected, primalRoot)), dualRoot) =
      (officialPrintedFaceGaugeFullProgram palette states).run
        ((code,
          (((numericRawPairingTableProgram.run code, selected),
            primalRoot),
            numericRawRotationTableProgram.run code)),
          dualRoot) :=
  rfl

end SymPlGH.Bridge
