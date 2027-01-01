module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportEvaluatorCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceFiniteFrameFP
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Fixed-language affine-support evaluation on planar incidence inputs

The public input pays for a complete planar incidence code. The
quadratic arithmetic backend reads its numeric CSP component. Fixed
local affine-support tables, an exact presentation and a fourth root
supply one standard-TM2 evaluator in the public value encoding.
The construction makes no claim that arbitrary affine-class
membership has been decided from a variable palette encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

/-- A complete standard-TM2 evaluator for a fixed Boolean language
equipped with local affine-support equations and quadratic phases. -/
noncomputable def fixedLanguageRawPlanarIncidenceAffineSupportProgram :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) :=
  ((presentation_value_encoding_adapters P).toStatementProgram).comp
    ((tables.evaluatorProgram P language).comp
      (fixedLanguageRawPlanarIncidenceCodeProgram P language))

/-- The public program returns the exact native weighted CSP value
on every certified planar incidence input. Planarity is charged to
the input encoding, though the Gaussian backend does not inspect
its rotation data. -/
theorem fixedLanguageRawPlanarIncidenceAffineSupportProgram_exact
    (hι : ι ^ 2 = -1)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageRawPlanarIncidenceAffineSupportProgram
      P language tables).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  change (tables.evaluatorProgram P language).run input.val.1 = _
  exact tables.evaluatorProgram_exact P language hι
    input.val.1 input.property.wellFormed

end SymPlGH.Bridge
