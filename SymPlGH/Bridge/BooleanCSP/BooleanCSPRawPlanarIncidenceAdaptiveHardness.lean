module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveReduction
public import SymPlGH.Bridge.Challenge.ChallengeHolantOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Adaptive hardness from fully encoded planar Boolean CSP incidence

The fixed-language source records the numeric CSP, its complete incidence
code and the accepted variable rotations. The source printer and
fixed-palette query compiler give a costed one-query reduction from that
source to official planar Holant. Composing it with a source-paid adaptive
hardness reduction preserves the published Turing strength. The fixed-field
Holant answer-height theorem bounds the response transcript.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The complete incidence source has a one-query costed reduction to the
official fixed palette when its right signatures have actual resources. -/
noncomputable def fixedLanguageRawPlanarIncidenceFiniteQuery
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity)) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : FixedLanguageRawPlanarIncidenceSource P language =>
        fixedLanguageRawPlanarIncidenceCSPValue P language input)
      (planarHolantTarget P) := by
  let printer := fixedLanguageRawPlanarIncidencePrinter P language
  let toChecked :=
    (ProgramRecovery.ofParsimonious (valueBitEncoding P)
      (printer.toCheckedParsimonious P language)).toStructuredFiniteQuery 0
  let toPhysical :=
    (ProgramRecovery.ofParsimonious (valueBitEncoding P)
      (fixedLanguagePhysicalCheckedParsimonious P language)).toStructuredFiniteQuery 0
  let toOfficial := fixedLanguagePhysicalFiniteQuery P language resource
    signatureEncoding
  exact toOfficial.comp (toPhysical.comp toChecked)

/-- Source-strength hypothesis at the published adaptive oracle level,
for the precise full-incidence encoding used by the compiler. -/
def FixedLanguageRawPlanarIncidenceCSPTuringHard : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      natBitEncoding (valueBitEncoding P)
      problem.count (fixedLanguageRawPlanarIncidenceCSPValue P language))

end SymPlGH.Bridge
