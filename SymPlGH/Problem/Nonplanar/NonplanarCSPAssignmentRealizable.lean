module

public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum

/-!
# The original encoded CSP weight is in the nonplanar closure

Every validated CSP code denotes a finite product of language
generators after variable reindexing. This connects the actual
original-language assignment function to the finite-type row results.
It is a semantic statement; the encoded code itself already supplies
the polynomial input size used by later evaluator machines.
-/

@[expose] public section

namespace SymPlGH.Problem

open CSP
open scoped BigOperators Classical

variable {F : Type*} [Field F] {d : ℕ}

/-- The assignment weight function of a well-formed CSP code is realizable in the nonplanar frame
    of the language. -/
theorem CSP.RawInstance.assignmentWeight_nonplanarRealizable
    (L : WeightedLanguage F d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    NonplanarRealizable L code.variableCount
      (fun assignment =>
        (code.denoteWeighted L hwell).assignmentWeight assignment) := by
  let factor (constraint : Fin code.constraints.length) :
      (Fin code.variableCount → Fin d) → F :=
    fun assignment =>
      L.signature (code.labelAt hwell constraint)
        (assignment ∘ code.variableAt hwell constraint)
  have hfactor (constraint : Fin code.constraints.length) :
      NonplanarRealizable L code.variableCount
        (factor constraint) := by
    exact (NonplanarRealizable.generator
      (code.labelAt hwell constraint)).reindex
        (code.variableAt hwell constraint)
  have hproduct (selected : Finset (Fin code.constraints.length)) :
      NonplanarRealizable L code.variableCount
        (fun assignment => ∏ constraint ∈ selected,
          factor constraint assignment) := by
    induction selected using Finset.induction_on with
    | empty =>
        simpa using NonplanarRealizable.one
          (L := L) code.variableCount
    | @insert constraint selected hnot ih =>
        simpa [Finset.prod_insert hnot] using
          (NonplanarRealizable.mul (hfactor constraint) ih)
  have h := hproduct Finset.univ
  change NonplanarRealizable L code.variableCount
    (fun assignment =>
      ∏ constraint : Fin code.constraints.length,
        L.signature (code.labelAt hwell constraint)
          (assignment ∘ code.variableAt hwell constraint))
  simpa [factor] using h

/-- The original-language assignment weight after summing an ordered
suffix block. The equality transports the public variable indices to
the requested front/suffix split. -/
noncomputable def CSP.RawInstance.nonplanarMarginal
    (L : WeightedLanguage F d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (front suffix : ℕ)
    (hcount : front + suffix = code.variableCount) :
    (Fin front → Fin d) → F :=
  nonplanarSumSuffix
    (fun assignment : Fin (front + suffix) → Fin d =>
      (code.denoteWeighted L hwell).assignmentWeight
        (fun i => assignment (Fin.cast hcount.symm i)))

/-- Every marginal used by the descending evaluator stays inside the
original fixed language's nonplanar closure. -/
theorem CSP.RawInstance.nonplanarMarginal_realizable
    (L : WeightedLanguage F d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (front suffix : ℕ)
    (hcount : front + suffix = code.variableCount) :
    NonplanarRealizable L front
      (code.nonplanarMarginal L hwell front suffix hcount) := by
  have hfull := code.assignmentWeight_nonplanarRealizable L hwell
  have hreindexed : NonplanarRealizable L (front + suffix)
      (fun assignment : Fin (front + suffix) → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          (fun i => assignment (Fin.cast hcount.symm i))) :=
    hfull.reindex (Fin.cast hcount.symm)
  exact hreindexed.sum_suffix L

end SymPlGH.Problem
