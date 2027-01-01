module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketConcrete
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Problem.CSPRawWellFormedTotalizer
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Finite-frame evaluation on encoded planar Boolean CSP incidence inputs

The fixed-language finite-frame evaluator is already a standard-TM2
program for checked numeric CSPs. This adapter reads the numeric CSP
from a fully encoded planar incidence input, validates it with the
source-paid totalizer, and converts the exact result to the public
fixed-presentation value encoding. The geometry bytes are part of the
input size, even though this algorithm does not need to inspect them.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.CaiChen
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Read the numeric CSP component of the encoded planar incidence
input. The complete incidence witness remains charged to the input. -/
noncomputable def fixedLanguageRawPlanarIncidenceCodeProgram :
    Program (FixedLanguageRawPlanarIncidenceSource P language)
      RawInstance
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      RawInstance.complexityBitEncoding :=
  (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp
      (Program.eraseSubtype
        (prodBitEncoding RawInstance.complexityBitEncoding
          rawCodeBitEncoding)
        (RawPlanarIncidenceValid P language))

/-- The code program returns the code of a raw planar incidence source. -/
@[simp] theorem fixedLanguageRawPlanarIncidenceCodeProgram_run
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageRawPlanarIncidenceCodeProgram P language).run input =
      input.val.1 := by
  rfl

end SymPlGH.Bridge
