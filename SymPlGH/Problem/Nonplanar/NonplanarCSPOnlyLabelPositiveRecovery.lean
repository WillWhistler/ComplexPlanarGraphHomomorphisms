module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelCandidates
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Bridge.Challenge.ChallengePositiveMomentRecoveryVector

/-!
# Costed positive-moment recovery for one CSP table

The selected-table candidate printer gives the node order. The query
printer repeats only occurrences of that table. Its exact answers are
the positive moments consumed by the public-encoding recovery machine.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge

variable {d : ℕ}


/-- Checked versions of all physically printed selective queries. -/
noncomputable def checkedRawCSPOnlyLabelPowerQueries
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (input : CheckedRawCSP L) :
    List (CheckedRawCSP L) :=
  let nodes :=
    (CSP.RawInstance.onlyLabelProductCandidatesProgram
      P L chosen).run input.val
  List.ofFn fun k : Fin nodes.length =>
    ⟨input.val.repeatSelectedConstraints chosen.val k.val,
      input.val.repeatSelectedConstraints_wellFormed
        L.toIndexedArityFamily input.property chosen.val k.val⟩

/-- Erasing the checking proofs gives the standard-TM2 raw query row. -/
theorem checkedRawCSPOnlyLabelPowerQueries_raw
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (input : CheckedRawCSP L) :
    (checkedRawCSPOnlyLabelPowerQueries P L chosen input).map
        Subtype.val =
      (CSP.RawInstance.onlyLabelPowerQueriesProgram
        P L chosen).run input.val := by
  rw [CSP.RawInstance.onlyLabelPowerQueriesProgram_run]
  simp only [checkedRawCSPOnlyLabelPowerQueries,
    List.ofFn_eq_map, List.map_map, Function.comp_def]
  calc
    _ = ((List.finRange
        ((CSP.RawInstance.onlyLabelProductCandidatesProgram
          P L chosen).run input.val).length).map
          Fin.val).map
            (input.val.repeatSelectedConstraints chosen.val) := by
              rw [List.map_map]
              rfl
    _ = _ := by rw [List.map_coe_finRange_eq_range]

end SymPlGH.Problem
