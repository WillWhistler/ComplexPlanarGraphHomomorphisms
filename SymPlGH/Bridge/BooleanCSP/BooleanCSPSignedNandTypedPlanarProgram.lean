module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandTypedPlanarSource
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed typed signed-NAND planar CSP compiler

The base numeric code machine already prints the exact numeric image
of the certified RawCode. The numeric and dependent RawCode bit
encodings agree on this image, so its standard TM2 is also a typed
RawCode printer. Pairing it with the source-paid CSP code and erasing
the checked planar proof yields one costed program into the exact
fixed-language full-incidence source type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open SymPlGH.GHStatement

noncomputable abbrev BooleanCSPSignedNandTypedPlanarProgram.SourceBits :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)
open BooleanCSPSignedNandTypedPlanarProgram

/-- The already paid base-incidence numeric program, with LR-plus-unary
rows rather than the flat occurrence order. -/
noncomputable def caiFuSignedNandCandidateNumericCodeProgram :
    Program CaiFuSignedNandPlanarSource NumericCode
      SourceBits numericCodeBitEncoding :=
  physicalBooleanCSPBaseNumericProgram.comp
    (caiFuSignedNandIncidenceNumericProgram.fanout
      caiFuSignedNandCandidateRowsProgram)

/-- The candidate numeric code program computes the numeric form of the candidate raw code. -/
@[simp] theorem caiFuSignedNandCandidateNumericCodeProgram_run
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    caiFuSignedNandCandidateNumericCodeProgram.run input =
      (caiFuSignedNandCandidateRawCode palette input).toNumeric := by
  change physicalBooleanCSPBaseNumericProgram.run
    (mixedToBinaryUnaryRaw input.val,
      caiFuSignedNandCandidateRowsProgram.run input) = _
  rw [caiFuSignedNandCandidateRowsProgram_run]
  exact (caiFuSignedNandCandidateRawCode_toNumeric
    palette input).symm

/-- The exact numeric table has byte-for-byte the dependent RawCode
bit representation, including all bounded port IDs. -/
theorem caiFuSignedNandCandidateNumericCodeProgram_encode
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    numericCodeBitEncoding.encode
      (caiFuSignedNandCandidateNumericCodeProgram.run input) =
    rawCodeBitEncoding.encode
      (caiFuSignedNandCandidateRawCode palette input) := by
  rw [caiFuSignedNandCandidateNumericCodeProgram_run palette]
  exact rawCode_toNumeric_encode _

/-- A standard-TM2 program outputs the actual dependent RawCode,
using the same machine that paid for its complete numeric tables. -/
noncomputable def caiFuSignedNandCandidateRawCodeProgram
    (palette : Palette ℚ 2) :
    Program CaiFuSignedNandPlanarSource RawCode
      SourceBits rawCodeBitEncoding := by
  let raw := caiFuSignedNandCandidateNumericCodeProgram
  have hinput : ∀ input : CaiFuSignedNandPlanarSource,
      SourceBits.encode input = SourceBits.encode input :=
    fun _ => rfl
  have houtput : ∀ input : CaiFuSignedNandPlanarSource,
      numericCodeBitEncoding.encode (raw.run input) =
        rawCodeBitEncoding.encode
          (caiFuSignedNandCandidateRawCode palette input) :=
    caiFuSignedNandCandidateNumericCodeProgram_encode palette
  exact Program.ofPolytime SourceBits rawCodeBitEncoding
    (caiFuSignedNandCandidateRawCode palette)
    (PolytimeComputable.transport_encoding
      (fun input : CaiFuSignedNandPlanarSource => input)
      (caiFuSignedNandCandidateRawCode palette)
      hinput houtput raw.polytime)

/-- The candidate raw code program computes the candidate raw code. -/
@[simp] theorem caiFuSignedNandCandidateRawCodeProgram_run
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCodeProgram palette).run input =
      caiFuSignedNandCandidateRawCode palette input := rfl

/-- One standard TM2 prints the ordered numeric CSP and its complete
public planar incidence RawCode in the target product encoding. -/
noncomputable def caiFuSignedNandCandidatePairProgram
    (palette : Palette ℚ 2) :
    Program CaiFuSignedNandPlanarSource
      (RawInstance × RawCode)
      SourceBits
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding) :=
  caiFuSignedNandIncidenceNumericProgram.fanout
    (caiFuSignedNandCandidateRawCodeProgram palette)

/-- The candidate pair program pairs the binary-unary raw code with the candidate raw code. -/
@[simp] theorem caiFuSignedNandCandidatePairProgram_run
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidatePairProgram palette).run input =
      (mixedToBinaryUnaryRaw input.val,
        caiFuSignedNandCandidateRawCode palette input) := by
  simp [caiFuSignedNandCandidatePairProgram]

/-- The costed printed pair carries the exact fixed-language planar
certificate, which has no representation cost. -/
noncomputable def caiFuSignedNandTypedPlanarSourceProgram
    (palette : Palette ℚ 2) :
    Program CaiFuSignedNandPlanarSource
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuSignedNandTwoStatePresentation palette)
        caiFuNandUnaryLanguage)
      SourceBits
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuSignedNandTwoStatePresentation palette)
        caiFuNandUnaryLanguage) := by
  let pair := caiFuSignedNandCandidatePairProgram palette
  exact pair.certifyOutput (by
    intro input
    rw [caiFuSignedNandCandidatePairProgram_run]
    exact cai_fu_signed_nand_candidate_raw_planar_incidence_valid
      palette input)

/-- The typed planar source program pairs the binary-unary raw code with the candidate raw code. -/
@[simp] theorem caiFuSignedNandTypedPlanarSourceProgram_run_val
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    ((caiFuSignedNandTypedPlanarSourceProgram palette).run input).val =
      (mixedToBinaryUnaryRaw input.val,
        caiFuSignedNandCandidateRawCode palette input) := by
  simp [caiFuSignedNandTypedPlanarSourceProgram]

end SymPlGH.Bridge
