module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderEncoding
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyTensor

/-!
# Source-paid size of the Boolean copy spiders

Each degree counts literal occurrence ports at one source variable.
The numeric CSP input stores every such port, including repeated
variables within one constraint scope. Its dimension witness also
pays for isolated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))

include numbering

omit [Field K] in
/-- A local copy degree is bounded by the stored number of scope
entries, even when the same variable occurs repeatedly in a scope. -/
theorem numeric_booleanCopyDegree_le_scopeEntryCount
    (v : (code.denoteWeighted language hwell).Variable) :
    booleanCopyDegree (code.denoteWeighted language hwell) v ≤
      code.scopeEntryCount := by
  have hsub : Fintype.card
      {port : BooleanOccurrencePort
        (code.denoteWeighted language hwell) //
        port.variable (code.denoteWeighted language hwell) = v} ≤
      Fintype.card (BooleanOccurrencePort
        (code.denoteWeighted language hwell)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have htotal := numbering.numeric_edge_count language code hwell
  change Fintype.card (BooleanOccurrencePort
    (code.denoteWeighted language hwell)) = code.scopeEntryCount at htotal
  simpa only [booleanCopyDegree, htotal] using hsub

omit [Field K] in
/-- Every local copy degree is paid by the complete dimension-witnessed
source bitstring. -/
theorem numeric_booleanCopyDegree_le_sourceSize
    (v : (code.denoteWeighted language hwell).Variable) :
    booleanCopyDegree (code.denoteWeighted language hwell) v ≤
      RawInstance.complexityBitEncoding.size code := by
  calc
    booleanCopyDegree (code.denoteWeighted language hwell) v ≤
        code.scopeEntryCount :=
      numeric_booleanCopyDegree_le_scopeEntryCount language code hwell numbering v
    _ ≤ RawInstance.complexityBitEncoding.size code :=
      code.scopeEntryCount_le_complexityBitEncoding_size

end SymPlGH.Bridge
