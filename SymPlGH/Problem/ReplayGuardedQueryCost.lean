module

public import SymPlGH.Problem.ReplayGuardedTraceFinal

/-!
# Source-only size bound for guarded public GH replay queries

Every live adaptive round corresponds to one valid request in the charged
source transcript. That request's raw bit length is at most the charged
time. After the transcript ends, the next-round program returns `none`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH

private theorem singletonQuery_bit_size
    (query : PlaneGraphInput) :
    (optionBitEncoding
      (listBitEncoding publicInputBits.toFinEncoding)).size
        (some [query]) =
      2 * (publicInputBits.encode query).length + 5 := by
  rw [optionBitEncoding_size_some,
    listBitEncoding_size]
  simp only [listEncodingTokenCount]
  rw [SymPlGH.BitEncoding.size]
  change 2 * ((publicInputBits.encode query).length +
    1 + 1) + 1 = _
  omega

/-- Actual adaptive next-round output is bounded by twice the source
charged-time budget plus five fixed framing bits, at every round. -/
theorem ghGuardedReplayNext_queryBitBound_of_chargedRun
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (oracle : Bits → Bits)
    (ho : ∀ raw, (publicBitProblem P).valid raw →
      oracle raw = (publicBitProblem P).value raw)
    (input output : Bits)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input)
      (m.final output) steps cost transcript)
    (hbudget : cost ≤ p.eval input.length)
    (hvalid : ∀ raw answer,
      (raw, answer) ∈ transcript →
      (publicBitProblem P).valid raw)
    (round : ℕ) :
    (optionBitEncoding
      (listBitEncoding publicInputBits.toFinEncoding)).size
        ((ghGuardedReplayNextProgram P m p guard fallback).run
          (input, adaptiveAnswerTrace
            (ghGuardedReplayNextProgram P m p guard fallback).run
            (value P) input round)) ≤
      2 * p.eval input.length + 5 := by
  by_cases hround : round < transcript.length
  · let seen := transcript.take round
    have hseenLength : seen.length = round := by
      simp [seen, Nat.min_eq_left (Nat.le_of_lt hround)]
    have hdrop : transcript.drop round ≠ [] := by
      intro hempty
      have hlen : (transcript.drop round).length =
          transcript.length - round := by simp
      rw [hempty] at hlen
      simp at hlen
      omega
    obtain ⟨entry, tail, hentry⟩ :=
      List.exists_cons_of_ne_nil hdrop
    obtain ⟨raw, answer⟩ := entry
    have hsplit : transcript =
        seen ++ (raw, answer) :: tail := by
      have htake := List.take_append_drop round transcript
      rw [hentry] at htake
      simpa [seen] using htake.symm
    have hrun : m.Run oracle (m.initial input)
        (m.final output) steps cost
          (seen ++ (raw, answer) :: tail) := by
      simpa only [← hsplit] using h
    have hvalidSplit : ∀ q a,
        (q, a) ∈ seen ++ (raw, answer) :: tail →
        (publicBitProblem P).valid q := by
      intro q a hmem
      exact hvalid q a (by simpa only [hsplit] using hmem)
    have hhistory := ghGuardedReplayTrace_prefix_answers
      P m p guard fallback oracle ho input
      (m.final output) steps cost seen
      ((raw, answer) :: tail) hrun hbudget hvalidSplit
    rw [hseenLength] at hhistory
    have hrawvalid : (publicBitProblem P).valid raw :=
      hvalidSplit raw answer (by simp)
    obtain ⟨query, hnext, hcode, _⟩ :=
      ghGuardedReplayNextProgram_singleton_of_transcript_prefix
        P m p guard fallback oracle input (m.final output)
        steps cost seen tail raw answer
        (adaptiveAnswerTrace
          (ghGuardedReplayNextProgram P m p guard fallback).run
          (value P) input round)
        hrun hbudget hhistory hrawvalid
    have hrawBound : raw.length ≤ cost := by
      have hqa := OracleTM2.Run.next_query_answer_length_le_cost
        seen tail raw answer hrun
      omega
    rw [hnext, singletonQuery_bit_size, hcode]
    omega
  · have hlength : transcript.length ≤ round := by omega
    have hfull : m.Run oracle (m.initial input)
        (m.final output) steps cost (transcript ++ []) := by
      simpa only [List.append_nil] using h
    have hhistory := ghGuardedReplayTrace_prefix_answers
      P m p guard fallback oracle ho input
      (m.final output) steps cost transcript [] hfull hbudget
      (by simpa only [List.append_nil] using hvalid)
    have hnone := ghGuardedReplayNextProgram_none_of_charged_final
      P m p guard fallback oracle input output steps cost
      transcript
      (adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input transcript.length)
      h hbudget hhistory
    have hroundEq : round = transcript.length +
        (round - transcript.length) := by omega
    rw [hroundEq,
      adaptiveAnswerTrace_add_of_none
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input transcript.length
        (round - transcript.length) hnone,
      hnone]
    simp

end SymPlGH.GHStatement
