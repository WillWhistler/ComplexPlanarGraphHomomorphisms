module

public import SymPlGH.Bridge.OfficialPrimalScannedCotree
public import SymPlGH.Bridge.Numeric.NumericRawPrimalSelectedDartTable
public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceGaugeCanonicalTables
public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceLabelRowProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeOfficialValue
/-!
# Source-paid official face-gauge writer from public code

The primal selected-dart scan and the two zero root identifiers are
composed with the complete face-gauge writer. On a connected plane
code with a dart, these fields belong to one physical tree-cotree
certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- The full face-gauge CSP code is printed from the numeric official
code alone, using the primal scan and literal zero roots. -/
noncomputable def officialPrintedFaceGaugePublicProgram
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program NumericCode RawInstance numericCodeBitEncoding
      RawInstance.complexityBitEncoding := by
  let zero : Program NumericCode ℕ numericCodeBitEncoding
      natBitEncoding :=
    constant numericCodeBitEncoding natBitEncoding 0
  let primal := numericRawPrimalSelectedDartTableProgram.fanout zero
  let source := (Program.identity numericCodeBitEncoding).fanout primal
  exact (officialPrintedFaceGaugeCanonicalTablesProgram
    palette states).comp (source.fanout zero)

/-- The public face gauge program computes the canonical face gauge tables of the input. -/
@[simp] theorem officialPrintedFaceGaugePublicProgram_run
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G)
    (raw : NumericCode) :
    (officialPrintedFaceGaugePublicProgram palette states).run raw =
      (officialPrintedFaceGaugeCanonicalTablesProgram
        palette states).run
          ((raw, (numericRawPrimalSelectedDartTableProgram.run raw, 0)), 0) :=
  rfl

end SymPlGH.Bridge
