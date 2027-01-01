module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerPlanarQuery
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendListQuery

/-!
# Reverse identity-byte presentation cast for a fixed helper list

The fixed CSP language and complete incidence bytes are unchanged
when an ambient presentation's temporary helper list is forgotten.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPFixedPresentationExtendListBackwardQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPFixedPresentationExtendListBackwardQuery

/-- The identity program from sources over the extended presentation back to the original one. -/
noncomputable def fixedCSPPresentationExtendListBackwardProgram
    (P : Presentation 2)
    (sigs : List (Statement.Signature P.K 2))
    (language : WeightedLanguage P.K 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource
        (P.extend [] sigs) language)
      (FixedLanguageRawPlanarIncidenceSource P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] sigs) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        P language) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid
      (P.extend [] sigs) language)
  exact raw.certifyOutput (by
    intro input
    exact (rawPlanarIncidenceValid_extendList_iff
      P sigs language input.val).mpr input.property)

/-- The backward program for a list extension keeps the underlying instance. -/
@[simp] theorem fixedCSPPresentationExtendListBackwardProgram_run_val
    (P : Presentation 2)
    (sigs : List (Statement.Signature P.K 2))
    (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (P.extend [] sigs) language) :
    ((fixedCSPPresentationExtendListBackwardProgram
      P sigs language).run input).val = input.val := rfl

end SymPlGH.Bridge
