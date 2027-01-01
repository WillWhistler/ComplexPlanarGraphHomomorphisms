module

public import SymPlGH.Problem.Counting.CountingExactThreeCNF

/-!
# Numeric row operation for exact-three CNF normalization

This file removes dependent `Fin` indices from the exact-three clause
operation. The total numeric operation pads short rows, and the raw
word printer uses the established public `ThreeCNF` encoding. On a
well-typed formula, the printed word is exactly the semantic
`exactify` output. The TM2 realization and running-time certificate
are not part of this file.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

namespace ThreeCNF

/-- Total fixed-width operation on a clause of raw numeric literals. -/
def padRawClause : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | [a] => [a, a, a]
  | [a, b] => [a, b, b]
  | a :: b :: c :: _ => [a, b, c]

/-- Erase the finite-bound proof from a numbered literal. -/
def rawLiteral {n : ℕ} (literal : Fin n × Bool) : ℕ × Bool :=
  (literal.1.val, literal.2)

/-- Padding commutes with taking raw literals. -/
theorem padRawClause_map_rawLiteral
    {n : ℕ} (clause : List (Fin n × Bool)) :
    padRawClause (clause.map rawLiteral) =
      (padClause clause).map rawLiteral := by
  rcases clause with _ | ⟨a, rest⟩
  · rfl
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

/-- Raw clause tables are handled by the same empty-clause branch as
the typed normalization. The fixed contradiction is already encoded
as a public word. -/
def rawExactCNFWord (varCount : ℕ)
    (clauses : List (List (ℕ × Bool))) : List Alphabet :=
  if [] ∈ clauses then
    exactContradiction.encode
  else
    encodePair encodeUnaryCount
      (encodeList
        (encodeList (encodePair encodeNat encodeBool)))
      (varCount, clauses.map padRawClause)

/-- The ordinary raw numeric formula word before exact-width
normalization. -/
def rawCNFWord (varCount : ℕ)
    (clauses : List (List (ℕ × Bool))) : List Alphabet :=
  encodePair encodeUnaryCount
    (encodeList
      (encodeList (encodePair encodeNat encodeBool)))
    (varCount, clauses)

private theorem encodeRawClause_eq_encodeClause
    {n : ℕ} (clause : List (Fin n × Bool)) :
    encodeList (encodePair encodeNat encodeBool)
        (clause.map rawLiteral) =
      encodeList encodeLiteral clause := by
  simp [encodeList, rawLiteral, encodeLiteral, List.flatMap_map]

private theorem encodeList_map_congr
    {A B : Type} (first : B → List Alphabet)
    (second : A → List Alphabet) (convert : A → B)
    (xs : List A) (h : ∀ value, first (convert value) = second value) :
    encodeList first (xs.map convert) = encodeList second xs := by
  simp [encodeList, List.flatMap_map, h]

private theorem encodeRawClauseTable_eq_encodeClauseTable
    {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    encodeList
        (encodeList (encodePair encodeNat encodeBool))
        (clauses.map (List.map rawLiteral)) =
      encodeList (encodeList encodeLiteral) clauses := by
  apply encodeList_map_congr
  intro clause
  exact encodeRawClause_eq_encodeClause clause

/-- Erasing `Fin` proofs from typed clauses prints their exact
ordinary public formula word. -/
theorem rawCNFWord_eq_encode
    (formula : ThreeCNF) :
    rawCNFWord formula.varCount
        (formula.clauses.map (List.map rawLiteral)) =
      formula.encode := by
  have htable := encodeRawClauseTable_eq_encodeClauseTable
    formula.clauses
  simpa [rawCNFWord, ThreeCNF.encode, encodePair] using congrArg
    (fun word => [Computability.Γ'.bra] ++
      encodeUnaryCount formula.varCount ++
      [Computability.Γ'.comma] ++ word ++
      [Computability.Γ'.ket]) htable

/-- The raw clause table has an empty clause exactly when the formula does. -/
theorem empty_mem_rawClauseTable_iff
    {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    [] ∈ clauses.map (List.map rawLiteral) ↔
      [] ∈ clauses := by
  simp

/-- The total numeric row operation prints exactly the typed
parsimonious normalized formula word. -/
theorem rawExactCNFWord_eq_exactify_encode
    (formula : ThreeCNF) :
    rawExactCNFWord formula.varCount
        (formula.clauses.map (List.map rawLiteral)) =
      formula.exactify.encode := by
  by_cases h : [] ∈ formula.clauses
  · have hr : [] ∈
        formula.clauses.map (List.map rawLiteral) :=
      (empty_mem_rawClauseTable_iff (clauses := formula.clauses)).mpr h
    simp [rawExactCNFWord, exactify, h, hr]
  · have hr : [] ∉
        formula.clauses.map (List.map rawLiteral) :=
      mt (empty_mem_rawClauseTable_iff (clauses := formula.clauses)).mp h
    have htable := encodeRawClauseTable_eq_encodeClauseTable
      (formula.clauses.map padClause)
    have hrows :
        (formula.clauses.map (List.map rawLiteral)).map
            padRawClause =
          (formula.clauses.map padClause).map
            (List.map rawLiteral) := by
      simp [List.map_map, padRawClause_map_rawLiteral,
        Function.comp_def]
    have hexact : formula.exactify = exactifyNoEmpty formula h := by
      simp [exactify, h]
    rw [hexact]
    simp only [rawExactCNFWord, ite_eq_right hr,
      ExactThreeCNF.encode, exactifyNoEmpty, ThreeCNF.encode]
    rw [hrows]
    simpa [encodePair] using congrArg
      (fun word => [Computability.Γ'.bra] ++
        encodeUnaryCount formula.varCount ++
        [Computability.Γ'.comma] ++ word ++
        [Computability.Γ'.ket]) htable

end ThreeCNF

/-- The total numeric circuit-to-exact-three-CNF word operation. This
composes the raw Tseitin table writer with the raw padding
writer. -/
def rawCircuitExactCNFWord
    (inputs gates output : ℕ) (rows : List (List ℕ)) :
    List Alphabet :=
  ThreeCNF.rawExactCNFWord (inputs + gates)
    (rawCircuitCNF inputs output rows)

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- On a typed circuit, the total numeric operation prints exactly
the public word of the parsimonious exact-three-CNF reduction. -/
theorem rawCircuitExactCNFWord_eq_toExactThreeCNF_encode
    (circuit : SequentialBooleanCircuit inputs gates) :
    rawCircuitExactCNFWord inputs gates circuit.output.val
        circuit.rawGateRows =
      circuit.toThreeCNF.exactify.encode := by
  unfold rawCircuitExactCNFWord
  rw [circuit.rawCircuitCNF_eq_toThreeCNF_numbers]
  change ThreeCNF.rawExactCNFWord
      circuit.toThreeCNF.varCount
      (circuit.toThreeCNF.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
    circuit.toThreeCNF.exactify.encode
  exact ThreeCNF.rawExactCNFWord_eq_exactify_encode
    circuit.toThreeCNF

end SequentialBooleanCircuit

end SymPlGH.Problem
