module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRecoveryTranscript
public import SymPlGH.Reduction.Basic

/-!
# Semantic finite-query purification of a checked CSP language

Every source code carries its well-formedness proof. The purified
target queries repeat its constraints at powers determined by the
physical distinct-candidate list. The costed recovery transcript then
returns the original partition value from their exact answers.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Reduction.Exact

variable {d : ℕ}

/-- Checked raw codes for one fixed weighted language. -/
abbrev CheckedRawCSP {K : Type*} (L : WeightedLanguage K d) :=
  {code : CSP.RawInstance // code.WellFormed L.toIndexedArityFamily}

/-- The native partition value of a checked raw code. -/
noncomputable def checkedRawCSPPartition
    {K : Type*} [CommSemiring K]
    (L : WeightedLanguage K d) (input : CheckedRawCSP L) : K :=
  (input.val.denoteWeighted L input.property).partitionFunction

/-- One query at each candidate index, carrying the same checked-code
proof through the repeated-constraint construction. -/
noncomputable def checkedRawCSPPowerQueries
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) (input : CheckedRawCSP L) :
    List (CheckedRawCSP (L.mapValues pure)) :=
  let nodes :=
    (CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L pure).run input.val
  List.ofFn fun k : Fin nodes.length =>
    ⟨input.val.repeatConstraints k.val,
      input.val.repeatConstraints_wellFormed
        (L.mapValues pure).toIndexedArityFamily
        input.property k.val⟩

/-- The raw instances of the checked power queries are the output of the exact candidate power
    queries program on the raw instance. -/
theorem checkedRawCSPPowerQueries_raw
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) (input : CheckedRawCSP L) :
    (checkedRawCSPPowerQueries P L pure input).map Subtype.val =
      (CSP.RawInstance.exactCandidatePowerQueriesProgram
        P L pure).run input.val := by
  rw [CSP.RawInstance.exactCandidatePowerQueriesProgram_run,
    ← CSP.RawInstance.exactDistinctCandidateValuesProgram_length]
  simp only [checkedRawCSPPowerQueries,
    List.ofFn_eq_map, List.map_map,
    Function.comp_def]
  calc
    _ = ((List.finRange
        ((CSP.RawInstance.exactDistinctCandidateValuesProgram
          P L pure).run input.val).length).map
          Fin.val).map input.val.repeatConstraints := by
            rw [List.map_map]
            rfl
    _ = _ := by rw [List.map_coe_finRange_eq_range]

end SymPlGH.Problem
