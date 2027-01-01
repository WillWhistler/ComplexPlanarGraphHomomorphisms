module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateList

/-!
# Power queries indexed by the exact candidate list

The distinct candidate list has exactly the semantic candidate-set
cardinality. Its physical frames pay for that many checked power-query
codes. This joins the polynomial candidate enumerator with the
query generator at the semantic Vandermonde dimension.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- The distinct candidate value list has the exact purified candidate assignment weights as its
    set of entries. -/
theorem CSP.RawInstance.exactDistinctCandidateValuesProgram_toFinset
    (P : Presentation d)
    [DecidableEq P.K]
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    ((CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L pure).run code).toFinset =
      RawCSP.exactPurifiedCandidateAssignmentWeights
        P L code pure := by
  classical
  ext value
  simpa using RawCSP.exactCandidate_mem_distinctMachineList_iff
    P L pure code value

/-- The distinct candidate value list has as many entries as there are purified candidate
    assignment weights. -/
theorem CSP.RawInstance.exactDistinctCandidateValuesProgram_length
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    ((CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L pure).run code).length =
      (RawCSP.exactPurifiedCandidateAssignmentWeights
        P L code pure).card := by
  classical
  rw [← CSP.RawInstance.exactDistinctCandidateValuesProgram_toFinset
    P L pure code]
  exact (List.toFinset_card_of_nodup
    (CSP.RawInstance.exactDistinctCandidateValuesProgram_nodup
      P L pure code)).symm

/-- Produce exactly one checked power-query code per distinct
candidate, using the physical candidate frames as the unary count. -/
noncomputable def CSP.RawInstance.exactCandidatePowerQueriesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List CSP.RawInstance)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding CSP.RawInstance.complexityBitEncoding) :=
  (CSP.RawInstance.powerQueryRangeFromFramesProgram
    (valueBitEncoding P)).comp
      ((Program.identity CSP.RawInstance.complexityBitEncoding).fanout
        (CSP.RawInstance.exactDistinctCandidateValuesProgram P L pure))

/-- The candidate power queries program returns, for each `k` below the number of exact purified
    candidate weights, the code with its constraint list repeated `k` times. -/
@[simp] theorem CSP.RawInstance.exactCandidatePowerQueriesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.exactCandidatePowerQueriesProgram
      P L pure).run code =
      (List.range
        (RawCSP.exactPurifiedCandidateAssignmentWeights
          P L code pure).card).map
        (code.repeatConstraints ·) := by
  rw [CSP.RawInstance.exactCandidatePowerQueriesProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run,
    CSP.RawInstance.powerQueryRangeFromFramesProgram_run,
    CSP.RawInstance.exactDistinctCandidateValuesProgram_length]

end SymPlGH.Problem
