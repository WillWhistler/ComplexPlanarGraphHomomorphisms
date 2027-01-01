module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeWeightedCorrect
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Fixed product-type evaluation on checked Boolean CSP words

The product-type evaluator reads only the numeric CSP word. An
ordinary checked raw CSP source therefore suffices: its well-formedness
proof is erased, and the physical input contains the variable count
and every ordered constraint occurrence. This directly covers the
fixed binary Boolean languages used in orbit and twin-class descents,
including loops and repeated edges, under an explicit product-type
membership hypothesis. No planar embedding is needed by this
algorithm or silently generated from the input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Erase the checked source proof while retaining exactly the
physical numeric CSP code. -/
noncomputable def fixedLanguageCheckedRawCodeProgram :
    Program (CheckedRawCSP language) RawInstance
      (checkedRawCSPBitEncoding language)
      RawInstance.complexityBitEncoding :=
  Program.eraseSubtype RawInstance.complexityBitEncoding
    (fun code => code.WellFormed language.toIndexedArityFamily)

/-- The checked raw code program returns the underlying raw code. -/
@[simp] theorem fixedLanguageCheckedRawCodeProgram_run
    (input : CheckedRawCSP language) :
    (fixedLanguageCheckedRawCodeProgram P language).run input =
      input.val := rfl

end SymPlGH.Bridge
