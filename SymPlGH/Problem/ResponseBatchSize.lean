module

public import SymPlGH.Problem.OracleAnswerSize
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Complexity.PolynomialBound

/-!
# Encoded response size for batches of planar GH queries

A polynomial bound on one exact GH answer extends to an explicitly
serialized finite query list. The separators pay for the number of
queries, including empty query words.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

private theorem element_length_le_list_length
    {α : Type} (word : α → List PlanarCounting.Statement.Alphabet)
    {xs : List α} {x : α} (hx : x ∈ xs) :
    (word x).length ≤ (encodeList word xs).length := by
  induction xs with
  | nil => simp at hx
  | cons head tail ih =>
      change (word x).length ≤
        (SymPlGH.Statement.encodeList word (head :: tail)).length
      rw [SymPlGH.Statement.encodeList_length_cons]
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · have h := ih htail
        change (word x).length ≤
          (SymPlGH.Statement.encodeList word tail).length at h
        omega

/-- A fixed per-query polynomial answer bound yields a polynomial bound
on the whole bracketed response list in the bracketed query-list length. -/
theorem responseBatch_length_le
    {Query Answer : Type}
    (queryWord : Query → List Alphabet)
    (answerWord : Answer → List Alphabet)
    (oracle : Query → Answer)
    (perQuery : Polynomial ℕ)
    (hperQuery : ∀ query,
      (answerWord (oracle query)).length ≤
        perQuery.eval (queryWord query).length)
    (queries : List Query) :
    (encodeList answerWord (queries.map oracle)).length ≤
      (Polynomial.C 2 + Polynomial.X * (1 + perQuery)).eval
        (encodeList queryWord queries).length := by
  let total := (encodeList queryWord queries).length
  have hentry (query : Query) (hquery : query ∈ queries) :
      1 + (answerWord (oracle query)).length ≤
        1 + perQuery.eval total := by
    have hsize := element_length_le_list_length queryWord hquery
    exact Nat.add_le_add_left
      ((hperQuery query).trans
        ((SymPlGH.Complexity.polynomial_eval_mono perQuery) hsize)) 1
  have hsum (items : List Query)
      (hsubset : ∀ query ∈ items, query ∈ queries) :
      (items.map (fun query =>
        1 + (answerWord (oracle query)).length)).sum ≤
        items.length * (1 + perQuery.eval total) := by
    induction items with
    | nil => simp
    | cons query rest ih =>
        have hhead := hentry query (hsubset query (by simp))
        have hrest : ∀ x ∈ rest, x ∈ queries := by
          intro x hx
          exact hsubset x (by simp [hx])
        have htail := ih hrest
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        calc
          1 + (answerWord (oracle query)).length +
              (rest.map (fun query =>
                1 + (answerWord (oracle query)).length)).sum ≤
              (1 + perQuery.eval total) +
                rest.length * (1 + perQuery.eval total) :=
            Nat.add_le_add hhead htail
          _ = (rest.length + 1) *
                (1 + perQuery.eval total) := by ring
  have htotal : queries.length ≤ total := by
    change queries.length ≤
      (SymPlGH.Statement.encodeList queryWord queries).length
    exact SymPlGH.Statement.list_length_le_encodeList_length
      queryWord queries
  have hresponses := hsum queries (by intro _ hx; exact hx)
  change (SymPlGH.Statement.encodeList answerWord
    (queries.map oracle)).length ≤ _
  rw [SymPlGH.Statement.encodeList_length]
  simp only [List.map_map, Function.comp_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  change 2 + (queries.map (fun query =>
      1 + (answerWord (oracle query)).length)).sum ≤
    2 + total * (1 + perQuery.eval total)
  have hmul := Nat.mul_le_mul_right
    (1 + perQuery.eval total) htotal
  omega

/-- Every fixed GH presentation has a polynomial response-transcript
bound whenever the encoded query batch has one. -/
theorem responseLengthBound_of_queryLengthBound
    {q : ℕ} (P : Presentation q)
    (queries : List Bool → List PlaneGraphInput)
    (hqueries : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList encodePlaneGraphInput (queries input)).length ≤
        bound.eval (encodeBits input).length) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodeValue P.field)
        ((queries input).map (value P))).length ≤
        bound.eval (encodeBits input).length := by
  obtain ⟨answerBound, hanswerBound⟩ :=
    exists_polynomial_answer_length_bound P
  obtain ⟨queryBound, hqueryBound⟩ := hqueries
  let batchBound : Polynomial ℕ :=
    Polynomial.C 2 + Polynomial.X * (1 + answerBound)
  refine ⟨batchBound.comp queryBound, ?_⟩
  intro input
  have hbatch := responseBatch_length_le
    encodePlaneGraphInput (encodeValue P.field) (value P)
    answerBound hanswerBound (queries input)
  simpa only [batchBound, Polynomial.eval_comp] using
    hbatch.trans
      ((SymPlGH.Complexity.polynomial_eval_mono batchBound)
        (hqueryBound input))

end SymPlGH.GHStatement
