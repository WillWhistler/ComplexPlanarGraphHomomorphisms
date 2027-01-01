module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectedCandidateProgram

/-!
# Candidate products from one selected CSP table

The auxiliary language keeps the chosen table and replaces every
other table by the constant one. Its assignment weight is exactly the
selected product in the original language. Fixed-palette
candidate enumeration therefore prints values generated only by the
chosen table, with a polynomial number of distinct nonzero nodes.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix

variable {K : Type*} {d : ℕ}

/-- Preserve one chosen table and replace the other language tables
by constant one at their original arities. -/
def WeightedLanguage.onlyLabel
    [One K] (L : WeightedLanguage K d)
    (chosen : Fin L.signatureCount) : WeightedLanguage K d where
  signatureCount := L.signatureCount
  arity := L.arity
  signature label row :=
    if label = chosen then L.signature label row else 1

open SymPlGH.Statement
open SymPlGH.Bridge

/-- Source-paid enumeration of only the selected table's nonzero
candidate products. -/
noncomputable def CSP.RawInstance.onlyLabelProductCandidatesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount) :
    Complexity.Structured.Program CSP.RawInstance (List P.K)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding (valueBitEncoding P)) :=
  CSP.RawInstance.selectedProductCandidatesProgram
    P (L.onlyLabel chosen)

/-- The physical one-label candidates supply the query-count frames
for the selective source-language query printer. -/
noncomputable def CSP.RawInstance.onlyLabelPowerQueriesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount) :
    Complexity.Structured.Program CSP.RawInstance
      (List CSP.RawInstance)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding CSP.RawInstance.complexityBitEncoding) :=
  CSP.RawInstance.selectedCandidatePowerQueriesProgram
    P (L.onlyLabel chosen) chosen.val

/-- The only-label power queries program writes the power queries. -/
theorem CSP.RawInstance.onlyLabelPowerQueriesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.onlyLabelPowerQueriesProgram
      P L chosen).run code =
      (List.range
        ((CSP.RawInstance.onlyLabelProductCandidatesProgram
          P L chosen).run code).length).map
        (code.repeatSelectedConstraints chosen.val ·) := by
  classical
  exact CSP.RawInstance.selectedCandidatePowerQueriesProgram_run
    P (L.onlyLabel chosen) chosen.val code

end SymPlGH.Problem
