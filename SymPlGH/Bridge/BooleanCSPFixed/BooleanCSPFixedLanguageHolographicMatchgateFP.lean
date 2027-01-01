module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalDispatch
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryHolographicTractability
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator

/-!
# Fixed-language planar-incidence CSPs through a matchgate palette

The source physically encodes a numeric Boolean CSP and its planar
variable rotations. A fixed right-resource realizes each local table
and copy tensor as an actual fixed-palette query. If that *whole*
palette has a supplied bordered-matchgate chart after one fixed
invertible holographic change, the established Pfaffian evaluator
composes with the query printer to evaluate the source exactly.

The binary parity pattern is not substituted for the
whole-palette chart or the fixed copy-resource hypothesis. This file
also does not claim an algorithm for a bare CSP code without rotation
data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core.Gaussian
open scoped Matrix

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- A fixed-palette challenge evaluator composes with the physical
Boolean CSP query printer under the same exact public value encoding. -/
noncomputable def fixedLanguagePhysicalOfPaletteFPProgram
    (hfp : HasPolynomialTimeAlgorithm P) :
    Program (FixedLanguagePhysicalPlanarSource P language) P.K
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (valueBitEncoding P) :=
  (Program.ofPolytime
    (planeInputBitEncoding P) (valueBitEncoding P)
    (planarHolantTarget P)
    ((hasPolynomialTimeAlgorithm_iff_inFP P).mp hfp)).comp
      (fixedLanguagePhysicalOfficialQueryProgram P language
        resource signatureEncoding)

/-- The physical program built from a palette algorithm computes the physical CSP value. -/
theorem fixedLanguagePhysicalOfPaletteFPProgram_exact
    (hfp : HasPolynomialTimeAlgorithm P)
    (input : FixedLanguagePhysicalPlanarSource P language) :
    (fixedLanguagePhysicalOfPaletteFPProgram P language
      resource signatureEncoding hfp).run input =
      fixedLanguagePhysicalCSPValue P language input := by
  exact fixedLanguagePhysicalOfficialQueryProgram_value
    P language resource signatureEncoding input

/-- The fixed holographic bordered-matchgate chart provides the
challenge evaluator used by the physical source program. -/
noncomputable def fixedLanguagePhysicalHolographicMatchgateProgram
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (hunit : IsUnit A.det)
    (charts : OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation P A)) :
    Program (FixedLanguagePhysicalPlanarSource P language) P.K
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (valueBitEncoding P) :=
  fixedLanguagePhysicalOfPaletteFPProgram P language resource
    signatureEncoding
    (Gaussian.holographicallyBorderedMatchgate_hasPolynomialTimeAlgorithm
      P A hunit charts)

/-- The holographic matchgate program computes the physical CSP value. -/
theorem fixedLanguagePhysicalHolographicMatchgateProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (hunit : IsUnit A.det)
    (charts : OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation P A))
    (input : FixedLanguagePhysicalPlanarSource P language) :
    (fixedLanguagePhysicalHolographicMatchgateProgram
      P language resource signatureEncoding A hunit charts).run input =
      fixedLanguagePhysicalCSPValue P language input :=
  fixedLanguagePhysicalOfPaletteFPProgram_exact
    P language resource signatureEncoding
    (Gaussian.holographicallyBorderedMatchgate_hasPolynomialTimeAlgorithm
      P A hunit charts) input

/-- The complete encoded planar-incidence source pays for its numeric
constraints, all cyclic variable rows, and the complete base map word.
The source-paid erasure adapters feed it to the matchgate
physical-source program without synthesizing an embedding. -/
noncomputable def fixedLanguageRawIncidenceHolographicMatchgateProgram
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (hunit : IsUnit A.det)
    (charts : OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation P A)) :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) :=
  (fixedLanguagePhysicalHolographicMatchgateProgram P language
    resource signatureEncoding A hunit charts).comp
      ((fixedLanguagePhysicalCheckedToPlanarProgram P language).comp
        (fixedLanguageRawPlanarIncidenceToCheckedProgram P language))

/-- Exact polynomial-time evaluation of the fully encoded planar
incidence source under fixed copy and whole-palette chart resources. -/
theorem fixedLanguageRawIncidenceHolographicMatchgateProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (hunit : IsUnit A.det)
    (charts : OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation P A))
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageRawIncidenceHolographicMatchgateProgram
      P language resource signatureEncoding A hunit charts).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  change (fixedLanguagePhysicalHolographicMatchgateProgram
      P language resource signatureEncoding A hunit charts).run
      ((fixedLanguagePhysicalCheckedToPlanarProgram P language).run
        ((fixedLanguageRawPlanarIncidenceToCheckedProgram
          P language).run input)) = _
  rw [fixedLanguagePhysicalHolographicMatchgateProgram_exact,
    fixedLanguagePhysicalCheckedToPlanarProgram_value,
    fixedLanguageRawPlanarIncidenceToCheckedProgram_value]

end SymPlGH.Bridge
