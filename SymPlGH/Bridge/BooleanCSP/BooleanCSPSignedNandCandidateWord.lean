module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandCandidateCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandIncidenceWord

/-!
# Exact encoded CSP incidence word with the LR plus unary rotation

The mixed source writer, LR row machine, and unary filter are composed
into one standard TM2 printer. The public right-major RawCode has
ordered constraint scopes and the computed left cyclic rows. Its
physical numeric rotation checker accepts unconditionally. The
geometric planarity of the resulting incidence map remains a separate
theorem about edge subdivision and leaf insertion.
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

noncomputable abbrev BooleanCSPSignedNandCandidateWord.SourceBits :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)
open BooleanCSPSignedNandCandidateWord

/-- Source-paid LR rows and unary leaves on an encoded planar mixed
source. -/
noncomputable def caiFuSignedNandCandidateRowsProgram :
    Program CaiFuSignedNandPlanarSource (List (List ℕ))
      SourceBits (listBitEncoding (listBitEncoding natBitEncoding)) :=
  caiFuSignedNandPlanarCandidateRowsProgram.restrictInput
    (predicate := MixedCode.PlanarValid 1 1)

/-- The candidate rows program computes the planar candidate rows of the signed-NAND source. -/
@[simp] theorem caiFuSignedNandCandidateRowsProgram_run
    (input : CaiFuSignedNandPlanarSource) :
    caiFuSignedNandCandidateRowsProgram.run input =
      caiFuSignedNandPlanarCandidateRows input.val := by
  simp [caiFuSignedNandCandidateRowsProgram]

/-- The physical numeric checker accepts precisely these computed
rows for every encoded planar mixed source. -/
theorem caiFuSignedNandCandidateRowsProgram_accepted
    (input : CaiFuSignedNandPlanarSource) :
    physicalRawRotationValidityProgram.run
      (mixedToBinaryUnaryRaw input.val,
        caiFuSignedNandCandidateRowsProgram.run input) = true := by
  rw [caiFuSignedNandCandidateRowsProgram_run]
  exact caiFuSignedNandPlanarCandidateRows_accepted
    input.val input.property.1

/-- The semantic numbered incidence map uses the exact LR and unary
rotations paid for by the source program. -/
noncomputable def caiFuSignedNandCandidateRawCode
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) : RawCode :=
  rawIncidenceExpectedCode (caiFuSignedNandTwoStatePresentation palette)
    caiFuNandUnaryLanguage (mixedToBinaryUnaryRaw input.val)
    (mixedToBinaryUnaryRaw_wellFormed input.val input.property.1)
    (caiFuSignedNandCandidateRowsProgram.run input)
    (caiFuSignedNandCandidateRowsProgram_accepted input)

end SymPlGH.Bridge
