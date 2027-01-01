module

public import SymPlGH.Problem.Counting.CountingCircuitRawCNF

/-!
# Parsimonious normalization to clauses of exactly three literals

The circuit compiler produces numbered CNF clauses of length
at most three. Standard graph-gadget constructions are easier to state
with a fixed three-literal clause interface. Repeating an existing
literal pads a nonempty short clause without changing its truth value
or adding witnesses. An empty clause is replaced by a fixed, explicitly
contradictory pair of three-literal clauses. The transformation is total
and preserves the number of satisfying assignments exactly.

This is a semantic and public-size step.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

namespace ThreeCNF

/-- Repeat literals so a nonempty clause of width at most three has
exactly three positions. On longer inputs the total function keeps the
first three literals; the correctness theorem uses the width proof. -/
def padClause {n : ℕ} :
    List (Fin n × Bool) → List (Fin n × Bool)
  | [] => []
  | [a] => [a, a, a]
  | [a, b] => [a, b, b]
  | a :: b :: c :: _ => [a, b, c]

/-- Padding a nonempty clause gives three literals. -/
theorem padClause_length_eq_three_of_nonempty
    {n : ℕ} (clause : List (Fin n × Bool))
    (hne : clause ≠ []) :
    (padClause clause).length = 3 := by
  rcases clause with _ | ⟨a, rest⟩
  · exact (hne rfl).elim
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

/-- Padding a clause does not change whether it is satisfied. -/
theorem padClause_satisfies_iff
    {n : ℕ} (clause : List (Fin n × Bool))
    (hlen : clause.length ≤ 3) (hne : clause ≠ [])
    (bits : Fin n → Bool) :
    (∃ literal ∈ padClause clause,
        bits literal.1 = literal.2) ↔
      ∃ literal ∈ clause, bits literal.1 = literal.2 := by
  rcases clause with _ | ⟨a, rest⟩
  · exact (hne rfl).elim
  rcases rest with _ | ⟨b, rest⟩
  · simp [padClause]
  rcases rest with _ | ⟨c, rest⟩
  · simp [padClause]
  rcases rest with _ | ⟨d, rest⟩
  · simp [padClause]
  · simp at hlen
    omega

/-- A one-variable exact-width-three formula with no models. -/
def contradiction : ThreeCNF where
  varCount := 1
  clauses :=
    [[(0, true), (0, true), (0, true)],
     [(0, false), (0, false), (0, false)]]
  width := by simp

/-- The contradiction formula is unsatisfiable. -/
theorem contradiction_unsatisfiable
    (bits : Fin contradiction.varCount → Bool) :
    ¬ contradiction.Satisfies bits := by
  intro hs
  let z : Fin contradiction.varCount := ⟨0, by decide⟩
  have hmtrue : [(z, true), (z, true), (z, true)] ∈
      contradiction.clauses := by
    change [(z, true), (z, true), (z, true)] ∈
      [[(z, true), (z, true), (z, true)],
       [(z, false), (z, false), (z, false)]]
    exact List.mem_cons_self
  have hmfalse : [(z, false), (z, false), (z, false)] ∈
      contradiction.clauses := by
    change [(z, false), (z, false), (z, false)] ∈
      [[(z, true), (z, true), (z, true)],
       [(z, false), (z, false), (z, false)]]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have htrue : bits z = true := by
    obtain ⟨literal, hliteral, hvalue⟩ := hs _ hmtrue
    rcases List.mem_cons.mp hliteral with h | h
    · rw [h] at hvalue
      exact hvalue
    rcases List.mem_cons.mp h with h | h
    · rw [h] at hvalue
      exact hvalue
    rcases List.mem_cons.mp h with h | h
    · rw [h] at hvalue
      exact hvalue
    cases h
  have hfalse : bits z = false := by
    obtain ⟨literal, hliteral, hvalue⟩ := hs _ hmfalse
    rcases List.mem_cons.mp hliteral with h | h
    · rw [h] at hvalue
      exact hvalue
    rcases List.mem_cons.mp h with h | h
    · rw [h] at hvalue
      exact hvalue
    rcases List.mem_cons.mp h with h | h
    · rw [h] at hvalue
      exact hvalue
    cases h
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- The contradiction formula has no satisfying assignments. -/
theorem contradiction_count_zero : contradiction.count = 0 := by
  classical
  have hunsat : ∀ bits : Fin contradiction.varCount → Bool,
      ¬ contradiction.Satisfies bits := contradiction_unsatisfiable
  simp [count, hunsat]

/-- A formula with an empty clause is unsatisfiable. -/
theorem not_satisfies_of_empty_clause
    (formula : ThreeCNF) (h : [] ∈ formula.clauses)
    (bits : Fin formula.varCount → Bool) :
    ¬ formula.Satisfies bits := by
  intro hs
  obtain ⟨literal, hliteral, _⟩ := hs [] h
  simp at hliteral

/-- A formula with an empty clause has no satisfying assignments. -/
theorem count_zero_of_empty_clause
    (formula : ThreeCNF) (h : [] ∈ formula.clauses) :
    formula.count = 0 := by
  classical
  simp [count, formula.not_satisfies_of_empty_clause h]

/-- The exact-width target carries its invariant separately from the
ordinary numbered CNF formula. -/
structure ExactThreeCNF where
  formula : ThreeCNF
  exactWidth : ∀ clause ∈ formula.clauses, clause.length = 3

namespace ExactThreeCNF

/-- The number of satisfying assignments of the formula. -/
def count (formula : ExactThreeCNF) : ℕ := formula.formula.count
/-- The public word of the formula. -/
def encode (formula : ExactThreeCNF) : List Alphabet := formula.formula.encode

end ExactThreeCNF

/-- An exact-width contradiction, used only when an input clause is
empty. -/
def exactContradiction : ExactThreeCNF where
  formula := contradiction
  exactWidth := by
    intro clause hclause
    change clause ∈
      ([[(0, true), (0, true), (0, true)],
        [(0, false), (0, false), (0, false)]] :
        List (List (Fin 1 × Bool))) at hclause
    rcases List.mem_cons.mp hclause with hfirst | htail
    · subst clause
      rfl
    rcases List.mem_cons.mp htail with hsecond | hnil
    · subst clause
      rfl
    cases hnil

/-- The nonempty-clause branch retains the source variable set and
pads each clause with repeated literals. -/
def exactifyNoEmpty (formula : ThreeCNF)
    (h : [] ∉ formula.clauses) : ExactThreeCNF where
  formula :=
    { varCount := formula.varCount
      clauses := formula.clauses.map padClause
      width := by
        intro clause hclause
        obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hclause
        exact (padClause_length_eq_three_of_nonempty source
          (fun he => h (he ▸ hsource))).le }
  exactWidth := by
    intro clause hclause
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hclause
    exact padClause_length_eq_three_of_nonempty source
      (fun he => h (he ▸ hsource))

/-- Total parsimonious normalization. A source empty clause is
contradictory regardless of its other clauses, so the fixed
contradiction has the same count even when the source has zero
variables. -/
def exactify (formula : ThreeCNF) : ExactThreeCNF :=
  if h : [] ∈ formula.clauses then
    exactContradiction
  else
    exactifyNoEmpty formula h

/-- Exactifying a formula without empty clauses keeps the satisfying assignments. -/
theorem exactifyNoEmpty_satisfies_iff
    (formula : ThreeCNF) (h : [] ∉ formula.clauses)
    (bits : Fin formula.varCount → Bool) :
    (exactifyNoEmpty formula h).formula.Satisfies bits ↔
      formula.Satisfies bits := by
  simp only [exactifyNoEmpty, Satisfies]
  constructor
  · intro hs clause hclause
    obtain ⟨literal, hliteral, hvalue⟩ :=
      hs (padClause clause)
        (List.mem_map.mpr ⟨clause, hclause, rfl⟩)
    exact (padClause_satisfies_iff clause
      (formula.width clause hclause)
      (fun he => h (he ▸ hclause)) bits).mp
        ⟨literal, hliteral, hvalue⟩
  · intro hs clause hclause
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hclause
    exact (padClause_satisfies_iff source
      (formula.width source hsource)
      (fun he => h (he ▸ hsource)) bits).mpr
        (hs source hsource)

/-- Exact-width normalization is parsimonious, including empty
clauses and the zero-variable case. -/
theorem count_exactify (formula : ThreeCNF) :
    formula.exactify.count = formula.count := by
  classical
  by_cases h : [] ∈ formula.clauses
  · rw [formula.count_zero_of_empty_clause h]
    simp only [exactify, dite_eq_left h, ExactThreeCNF.count]
    exact contradiction_count_zero
  · simp only [exactify, dite_eq_right h, ExactThreeCNF.count]
    unfold count
    apply Finset.sum_congr rfl
    intro bits _
    have hiff := exactifyNoEmpty_satisfies_iff formula h bits
    by_cases hs : formula.Satisfies bits
    · have ht := hiff.mpr hs
      simp [hs, ht]
    · have ht := mt hiff.mp hs
      simp [hs, ht]

end ThreeCNF

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- The complete circuit-to-exact-three-CNF semantic reduction is
parsimonious. -/
theorem count_toExactThreeCNF
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.toThreeCNF.exactify.count =
      Fintype.card circuit.AcceptingInputs := by
  rw [ThreeCNF.count_exactify, circuit.count_toThreeCNF]

end SequentialBooleanCircuit

end SymPlGH.Problem
