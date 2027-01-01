module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAffineSupportFP

/-!
# Source-level FP for Cai–Fu's affine parity-term representation

The fixed support rows and affine parity terms compile to the
quadratic-phase tables of the checked Gaussian evaluator.  This
module exposes its exact standard-TM2 source-level FP consequence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
  {ι : P.K}
  (data : FixedLanguageCaiFuAffineData P language ι)

/-- The public exact evaluator for fixed Cai–Fu affine parity data. -/
noncomputable def fixedLanguageCaiFuAffineProgram
    (hι : ι ^ 2 = -1) :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) :=
  fixedLanguageRawPlanarIncidenceAffineSupportProgram P language
    (data.toSupportPhaseTables P language hι)

/-- The affine counting program computes the planar value of every source instance. -/
theorem fixedLanguageCaiFuAffineProgram_exact
    (hι : ι ^ 2 = -1)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageCaiFuAffineProgram P language data hι).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input :=
  fixedLanguageRawPlanarIncidenceAffineSupportProgram_exact
    P language (data.toSupportPhaseTables P language hι) hι input

end SymPlGH.Bridge
