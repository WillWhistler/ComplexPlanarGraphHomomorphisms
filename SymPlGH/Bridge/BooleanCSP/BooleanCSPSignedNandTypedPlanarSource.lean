module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandPlanarCertificate
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion

/-!
# Certified full-incidence signed-NAND planar CSP source

The numeric CSP and the literally printed right-major RawCode form
the fixed-language planar source expected by the CSP bridge.
The standard-TM2 word printer emits its exact public code, and its
partition function is the original signed-NAND mixed-source value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The source-paid numeric CSP and the checked planar incidence code
satisfy the exact fixed-language full-incidence input convention. -/
theorem cai_fu_signed_nand_candidate_raw_planar_incidence_valid
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    RawPlanarIncidenceValid
      (caiFuSignedNandTwoStatePresentation palette)
      caiFuNandUnaryLanguage
      (mixedToBinaryUnaryRaw input.val,
        caiFuSignedNandCandidateRawCode palette input) := by
  let code := mixedToBinaryUnaryRaw input.val
  let raw := caiFuSignedNandCandidateRawCode palette input
  have hrows := caiFuSignedNandCandidateRawCode_leftRows
    palette input
  have hnumeric : raw.toNumeric =
      physicalBooleanCSPBaseNumericProgram.run
        (code, raw.left.map
          (fun row => row.ports.map Fin.val)) := by
    rw [hrows]
    exact caiFuSignedNandCandidateRawCode_toNumeric
      palette input
  have haccepted : physicalRawRotationValidityProgram.run
      (code, raw.left.map
        (fun row => row.ports.map Fin.val)) = true := by
    rw [hrows]
    simpa only [code, caiFuSignedNandCandidateRowsProgram_run]
      using caiFuSignedNandCandidateRowsProgram_accepted input
  exact rawPlanarIncidenceValid_of_baseNumeric
    (caiFuSignedNandTwoStatePresentation palette)
    caiFuNandUnaryLanguage code
    (mixedToBinaryUnaryRaw_wellFormed
      input.val input.property.1)
    raw
    (caiFuSignedNandCandidateRawCode_leftIncidence
      palette input)
    (caiFuSignedNandCandidateRawCode_rightIncidence
      palette input)
    hnumeric haccepted
    (caiFuSignedNandCandidateRawCode_isPlane
      palette input)

/-- A physically encoded, certified planar input for the exact
rational signed-NAND plus sign-unary fixed language. -/
noncomputable def caiFuSignedNandTypedPlanarSource
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    FixedLanguageRawPlanarIncidenceSource
      (caiFuSignedNandTwoStatePresentation palette)
      caiFuNandUnaryLanguage :=
  ⟨(mixedToBinaryUnaryRaw input.val,
      caiFuSignedNandCandidateRawCode palette input),
    cai_fu_signed_nand_candidate_raw_planar_incidence_valid
      palette input⟩

end SymPlGH.Bridge
