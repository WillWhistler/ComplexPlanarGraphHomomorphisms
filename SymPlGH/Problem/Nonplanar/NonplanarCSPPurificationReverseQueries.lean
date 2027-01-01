module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPFieldPurification
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerQueries
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# Costed queries for reverse CSP purification

The original product values are the candidate nodes for reverse
interpolation. The established raw power-query writer with the
identity value map prints exactly the checked original-language codes.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- One checked original-language query for each distinct original
candidate product. -/
noncomputable def checkedRawCSPReversePowerQueries
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (input : CheckedRawCSP (L.mapValues pure)) :
    List (CheckedRawCSP L) :=
  let nodes :=
    (CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L id).run input.val
  List.ofFn fun k : Fin nodes.length =>
    ⟨input.val.repeatConstraints k.val,
      input.val.repeatConstraints_wellFormed
        L.toIndexedArityFamily input.property k.val⟩

/-- The reverse power queries are, as raw codes, the exact candidate power queries of the source
    language. -/
theorem checkedRawCSPReversePowerQueries_raw
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (input : CheckedRawCSP (L.mapValues pure)) :
    (checkedRawCSPReversePowerQueries P L pure input).map Subtype.val =
      (CSP.RawInstance.exactCandidatePowerQueriesProgram
        P L id).run input.val := by
  rw [CSP.RawInstance.exactCandidatePowerQueriesProgram_run,
    ← CSP.RawInstance.exactDistinctCandidateValuesProgram_length]
  simp only [checkedRawCSPReversePowerQueries,
    List.ofFn_eq_map, List.map_map, Function.comp_def]
  calc
    _ = ((List.finRange
        ((CSP.RawInstance.exactDistinctCandidateValuesProgram
          P L id).run input.val).length).map Fin.val).map
            input.val.repeatConstraints := by rw [List.map_map]; rfl
    _ = _ := by rw [List.map_coe_finRange_eq_range]

/-- A standard-TM2 program writes the complete checked reverse-query
list. The proof-irrelevant well-formedness witnesses change no bits. -/
noncomputable def checkedRawCSPReversePurificationQueriesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (CheckedRawCSP (L.mapValues pure))
      (List (CheckedRawCSP L))
      (checkedRawCSPBitEncoding (L.mapValues pure))
      (listBitEncoding (checkedRawCSPBitEncoding L)) := by
  let raw := CSP.RawInstance.exactCandidatePowerQueriesProgram
    P L id
  let sourceEncoding :=
    checkedRawCSPBitEncoding (L.mapValues pure)
  let targetEncoding := checkedRawCSPBitEncoding L
  have hpoly : PolytimeComputable sourceEncoding
      (listBitEncoding targetEncoding)
      (checkedRawCSPReversePowerQueries P L pure) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        CheckedRawCSP (L.mapValues pure) => input.val)
      (function := checkedRawCSPReversePowerQueries P L pure)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rw [← checkedRawCSPReversePowerQueries_raw P L pure input]
      exact listBitEncoding_encode_map_of_encode_eq
        targetEncoding CSP.RawInstance.complexityBitEncoding
        Subtype.val (fun _ => rfl)
        (checkedRawCSPReversePowerQueries P L pure input)
  exact Program.ofPolytime sourceEncoding
    (listBitEncoding targetEncoding)
    (checkedRawCSPReversePowerQueries P L pure) hpoly

/-- Running `checkedRawCSPReversePurificationQueriesProgram` on `input` returns
    `checkedRawCSPReversePowerQueries P L pure input`. -/
@[simp] theorem checkedRawCSPReversePurificationQueriesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (input : CheckedRawCSP (L.mapValues pure)) :
    (checkedRawCSPReversePurificationQueriesProgram
      P L pure).run input =
        checkedRawCSPReversePowerQueries P L pure input := rfl

end SymPlGH.Problem
