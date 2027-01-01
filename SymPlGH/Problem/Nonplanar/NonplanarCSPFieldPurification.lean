module

public import SymPlGH.Problem.Nonplanar.NonplanarExactPurification
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerMachine
public import SymPlGH.Statement.FieldArithmeticProgram

/-!
# Exact-field interpretation of purified CSP queries

Prime purification can be chosen inside the original presented field.
The checked CSP instance with those field-valued local weights has an
ordinary exact field partition value. Applying the fixed complex
embedding gives precisely the complex query value used by the
Vandermonde identity.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators Matrix

variable {d : ℕ} {R S : Type*}

/-- Field embedding commutes with the partition value of a checked CSP
code after its finite language is mapped pointwise. -/
theorem RawInstance.partitionFunction_mapValues
    [CommSemiring R] [CommSemiring S]
    (f : R →+* S)
    (L : WeightedLanguage R d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (code.denoteWeighted (L.mapValues f) hwell).partitionFunction =
      f ((code.denoteWeighted L hwell).partitionFunction) := by
  classical
  unfold WeightedInstance.partitionFunction
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  unfold WeightedInstance.assignmentWeight
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro constraint _
  rfl

end SymPlGH.Problem.CSP

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix

variable {d : ℕ}

/-- Candidate values computed with an exact field-valued purification.
The factor palette and count cap are fixed by the original language and
the raw constraint count. -/
noncomputable def RawCSP.exactPurifiedCandidateAssignmentWeights
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (pure : P.K → P.K) : Finset P.K :=
  Core.candidateProductValues
    (fun factor => pure (familyFactorValue P L.arity
      (paddedLanguageFamily L) factor))
    code.constraints.length

/-- The exact-field target named by an occurrence-count vector. -/
def RawCSP.exactPurifiedCandidateWeight
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (pure : P.K → P.K)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) : P.K :=
  Core.countVectorProduct
    (fun factor => pure (familyFactorValue P L.arity
      (paddedLanguageFamily L) factor))
    code.constraints.length counts

end SymPlGH.Problem
