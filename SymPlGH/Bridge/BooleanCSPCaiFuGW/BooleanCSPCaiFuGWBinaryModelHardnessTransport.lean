module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryPlaneModelCompiler
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceResponseBound
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Adaptive transport from the degree-three/four planar binary model

The published Cai–Kowalczyk/Guo–Williams bounded-degree hard theorem
would naturally be stated on planar Holant inputs with degree-three/four
equality rows and one binary interaction. The previous module compiles
that model to the exact complete-incidence CSP source. Here a costed
one-query reduction and the fixed-field answer-size bound transport any
adaptive hardness premise on the model to the encoded CSP source.

No model hardness is assumed implicitly or proved here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The exact-value TM2 printer as a composable
one-query reduction. Its answer decoder is the identity. -/
noncomputable def caiFuGWBinaryPlaneDegree34FiniteQuery
    (P : Presentation 2) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4) input.val)
      (fun input : CaiFuGWBinaryDegree34Source P =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val) :=
  ({ transformProgram :=
       caiFuGWBinaryPlaneDegree34ToSourceProgram P
     recoverProgram :=
       projectSecond (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
         (valueBitEncoding P)
     correct := fun input => by
       change fixedLanguageRawPlanarIncidenceCSPValue P
           (languageOfList P.palette.right)
           (caiFuGWBinaryPlaneDegree34ToSource P input).val =
         planarHolantTarget (caiFuBoundedCopyPresentation P 4) input.val
       exact (caiFuGWBinaryPlaneDegree34ToSource_value P input).symm } :
    ProgramRecovery
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4) input.val)
      (fun input : CaiFuGWBinaryDegree34Source P =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)).toStructuredFiniteQuery 0

/-- The restricted source inherits the exact-field answer-size bound
from the full complete-incidence source without a new field estimate. -/
theorem caiFuGWBinaryDegree34_polynomialOutputSize
    (P : Presentation 2) :
    PolynomialOutputSize
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      (valueBitEncoding P)
      (fun input : CaiFuGWBinaryDegree34Source P =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize
      P (languageOfList P.palette.right)
  refine ⟨constant, exponent, ?_⟩
  intro input
  exact hbound input.val

/-- The published theorem-level hardness premise on the explicit
planar EQ₃/EQ₄ binary model, with its physical rotation certificate
and fixed exact-field answer encoding. -/
def CaiFuGWBinaryPlaneDegree34ModelEncodedHard
    (P : Presentation 2) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      problem.count
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4) input.val))

/-- The paid model compiler transfers an adaptive #P-hard source to
the exact encoded degree-three/four CSP source. The only hardness
premise is the explicit model theorem above. -/
theorem CaiFuGWBinaryDegree34EncodedHard.of_model
    (P : Presentation 2)
    (hmodel : CaiFuGWBinaryPlaneDegree34ModelEncodedHard P) :
    CaiFuGWBinaryDegree34EncodedHard P := by
  intro problem
  obtain ⟨outer⟩ := hmodel problem
  exact ⟨outer.compOfOracleOutputSize
    (caiFuGWBinaryPlaneDegree34FiniteQuery P) []
    (caiFuGWBinaryDegree34_polynomialOutputSize P)⟩

/-- The exact remaining paper-level premise, stated on the explicit
planar binary Holant model rather than on an already compiled CSP code.
Every matrix outside the four GW equations is covered. -/
def CaiFuGWBinaryPlaneDegree34HardSeed
    (P : Presentation 2) : Prop :=
  ∀ x y z : P.K,
    ¬ GuoWilliamsBinaryEasyEquations x y z →
    CaiFuGWBinaryPlaneDegree34ModelEncodedHard
      (caiFuGWBinarySinglePresentation P
        (caiFuSymmetricBinaryMatrix x y z))

end SymPlGH.Bridge
