module

public import SymPlGH.Problem.ReplayQueryCost
public import SymPlGH.Statement.EncodingSize

/-!
# Source-only size of public GH adaptive answer histories

The public exact answer code is a fixed three-bit expansion of its
statement-alphabet coordinates. The charged source transcript pays for
all answer bits and all query rounds, including when a value is zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

private theorem publicEncodeList_length_cons
    {α : Type} (encode : α → List Alphabet)
    (value : α) (rest : List α) :
    (encodeList encode (value :: rest)).length =
      1 + (encode value).length +
        (encodeList encode rest).length := by
  simp [encodeList]
  omega

private theorem public_batch_length
    (F : ExactFieldPresentation)
    (batch : List F.K) :
    (encodeList (encodeValue F) batch).length =
      2 + batch.length +
        (batch.map (fun value => (encodeValue F value).length)).sum := by
  induction batch with
  | nil => rfl
  | cons value rest ih =>
      rw [publicEncodeList_length_cons]
      simp only [List.length_cons, List.map_cons,
        List.sum_cons]
      omega

private theorem public_history_length
    (F : ExactFieldPresentation)
    (batches : List (List F.K)) :
    (encodeList (encodeList (encodeValue F)) batches).length =
      2 + 3 * batches.length + batches.flatten.length +
        (batches.flatten.map
          (fun value => (encodeValue F value).length)).sum := by
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
      rw [publicEncodeList_length_cons]
      rw [public_batch_length F batch, ih]
      simp only [List.length_cons, List.flatten_cons,
        List.length_append, List.map_append,
        List.sum_append]
      omega

private theorem publicAnswerLength_le_raw
    {q : ℕ} (P : Presentation q) (value : P.field.K) :
    (encodeValue P.field value).length ≤
      ((publicAnswerBits P).encode value).length := by
  have h := SymPlGH.Bridge.encodeAlphabetWord_length
    (encodeValue P.field value)
  change ((publicAnswerBits P).encode value).length =
      3 * (encodeValue P.field value).length at h
  omega

private theorem publicAnswerLengthSum_le_raw
    {q : ℕ} (P : Presentation q)
    (values : List P.field.K) :
    (values.map (fun value =>
      (encodeValue P.field value).length)).sum ≤
    ((values.map (publicAnswerBits P).encode).map
      List.length).sum := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hvalue := publicAnswerLength_le_raw P value
      omega

private theorem transcriptAnswerBits_le
    (transcript : OracleTM2.Transcript) :
    (transcript.map (fun pair => pair.2.length)).sum ≤
      OracleTM2.transcriptBits transcript := by
  induction transcript with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.map_cons, List.sum_cons,
        OracleTM2.transcriptBits] at ih ⊢
      omega

/-- Public nested response words are controlled by the number of
batches, the number of raw answers, and their charged bit length. -/
theorem ghReplayPublicResponse_length_le
    {q : ℕ} (P : Presentation q)
    (batches : List (List P.field.K))
    (round cost : ℕ)
    (hround : batches.length ≤ round)
    (hcount : ((ghFieldHistoryToRawFlat P.field).run
      batches).length ≤ cost)
    (hbits : (((ghFieldHistoryToRawFlat P.field).run
      batches).map List.length).sum ≤ cost) :
    (encodeList (encodeList (encodeValue P.field)) batches).length ≤
      2 + 3 * round + 2 * cost := by
  have hraw := ghFieldHistoryToRawFlat_run_public P batches
  have hnumber : batches.flatten.length =
      ((ghFieldHistoryToRawFlat P.field).run batches).length := by
    rw [hraw]
    simp only [List.length_map]
  have hsum := publicAnswerLengthSum_le_raw
    P batches.flatten
  have hsum' :
      (batches.flatten.map
        (fun value => (encodeValue P.field value).length)).sum ≤
      (((ghFieldHistoryToRawFlat P.field).run
        batches).map List.length).sum := by
    rw [hraw]
    exact hsum
  rw [public_history_length]
  omega

/-- A charged oracle run pays for the total length of its exact answer
words, not just each answer separately. -/
theorem ghRunAnswerBits_le_cost
    {m : OracleTM2} {oracle : Bits → Bits}
    {start finish : m.Cfg} {steps cost : ℕ}
    {transcript : OracleTM2.Transcript}
    (h : m.Run oracle start finish steps cost transcript) :
    (transcript.map (fun pair => pair.2.length)).sum ≤ cost :=
  (transcriptAnswerBits_le transcript).trans h.transcriptBits_le

/-- Every adaptive answer trace contains at most one new batch per
round, even if the next-round function may stop early. -/
theorem adaptiveTrace_length_le
    {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer)
    (input : List Bool) (round : ℕ) :
    (adaptiveAnswerTrace next oracle input round).length ≤ round := by
  induction round with
  | zero => rfl
  | succ prior ih =>
      simp only [adaptiveAnswerTrace]
      cases next (input,
        adaptiveAnswerTrace next oracle input prior) with
      | none =>
          simpa using Nat.le_succ_of_le ih
      | some queries =>
          simpa using Nat.succ_le_succ ih

end SymPlGH.GHStatement
