module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelRecoveryTranscript
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Fixed-table homomorphic change as a costed CSP reduction

A language with one changed table reduces to the original fixed
language by positive selective queries. The query printer, candidate
images, exact-field interpolation and final sum are all standard-TM2
polynomial-time programs. The local value homomorphism is a fixed
mathematical hypothesis on the selected table.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ}

/-- Change one fixed CSP table while keeping every arity and label. -/
def WeightedLanguage.changeLabel {K : Type*}
    (L : WeightedLanguage K d)
    (chosen : Fin L.signatureCount)
    (change : K → K) : WeightedLanguage K d where
  signatureCount := L.signatureCount
  arity := L.arity
  signature label row :=
    if label = chosen then change (L.signature label row)
    else L.signature label row

end SymPlGH.Problem
