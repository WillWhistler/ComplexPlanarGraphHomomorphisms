module

public import SymPlGH.Problem.ReplayResponseCost
public import SymPlGH.Problem.ReplayGuardedQueryCost

/-!
# Source-only response-size bound for guarded GH replay

The actual charged transcript pays for all answer bits. The guarded
public next program follows precisely that transcript and then stops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

/-- For a charged oracle run within the polynomial budget whose queries are all valid, the encoded
    answer trace of the guarded replay at any round up to the budget has length at most five times
    the budget plus 2. -/
theorem ghGuardedReplayResponse_lengthBound_of_chargedRun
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
    (round : ℕ)
    (hround : round ≤ p.eval input.length) :
    (encodeList (encodeList (encodeValue P.field))
      (adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input round)).length ≤
      5 * p.eval input.length + 2 := by
  let batches := adaptiveAnswerTrace
    (ghGuardedReplayNextProgram P m p guard fallback).run
    (value P) input round
  have hbatch : batches.length ≤ round :=
    adaptiveTrace_length_le _ _ input round
  by_cases hshort : round ≤ transcript.length
  · let seen := transcript.take round
    let tail := transcript.drop round
    have hsplit : transcript = seen ++ tail := by
      exact (List.take_append_drop round transcript).symm
    have hrun : m.Run oracle (m.initial input)
        (m.final output) steps cost (seen ++ tail) := by
      simpa only [← hsplit] using h
    have hseenLength : seen.length = round := by
      simp [seen, Nat.min_eq_left hshort]
    have hhistory := ghGuardedReplayTrace_prefix_answers
      P m p guard fallback oracle ho input
      (m.final output) steps cost seen tail hrun hbudget
      (by
        intro raw answer hmem
        exact hvalid raw answer (by
          simpa only [hsplit] using hmem))
    rw [hseenLength] at hhistory
    change (ghFieldHistoryToRawFlat P.field).run
      batches = seen.map Prod.snd at hhistory
    obtain ⟨middle, prefixSteps, prefixCost,
      suffixSteps, suffixCost, _, hprefix,
      _, hprefixCost, _⟩ :=
      hrun.replayAnswers_prefix_run seen tail hbudget
    have hcount :
        ((ghFieldHistoryToRawFlat P.field).run batches).length ≤
          cost := by
      rw [hhistory, List.length_map]
      exact hprefix.query_count_le.trans hprefixCost
    have hbits :
        (((ghFieldHistoryToRawFlat P.field).run
          batches).map List.length).sum ≤ cost := by
      rw [hhistory]
      simpa only [List.map_map, Function.comp_def] using
        (ghRunAnswerBits_le_cost hprefix).trans
          hprefixCost
    have hlength := ghReplayPublicResponse_length_le
      P batches round cost hbatch hcount hbits
    change (encodeList (encodeList (encodeValue P.field))
      batches).length ≤ _
    omega
  · have hlong : transcript.length ≤ round := by omega
    have hfull : m.Run oracle (m.initial input)
        (m.final output) steps cost (transcript ++ []) := by
      simpa only [List.append_nil] using h
    have hhistory := ghGuardedReplayTrace_prefix_answers
      P m p guard fallback oracle ho input
      (m.final output) steps cost transcript []
      hfull hbudget
      (by simpa only [List.append_nil] using hvalid)
    have hstop := ghGuardedReplayNextProgram_none_of_charged_final
      P m p guard fallback oracle input output steps cost
      transcript
      (adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input transcript.length)
      h hbudget hhistory
    have hroundEq : round = transcript.length +
        (round - transcript.length) := by omega
    have hstable : batches =
        adaptiveAnswerTrace
          (ghGuardedReplayNextProgram P m p guard fallback).run
          (value P) input transcript.length := by
      rw [show batches = adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input round from rfl,
        hroundEq,
        adaptiveAnswerTrace_add_of_none
          (ghGuardedReplayNextProgram P m p guard fallback).run
          (value P) input transcript.length
          (round - transcript.length) hstop]
    have hraw : (ghFieldHistoryToRawFlat P.field).run
        batches = transcript.map Prod.snd := by
      rw [hstable]
      exact hhistory
    have hcount :
        ((ghFieldHistoryToRawFlat P.field).run batches).length ≤
          cost := by
      rw [hraw, List.length_map]
      exact h.query_count_le
    have hbits :
        (((ghFieldHistoryToRawFlat P.field).run
          batches).map List.length).sum ≤ cost := by
      rw [hraw]
      simpa only [List.map_map, Function.comp_def] using
        ghRunAnswerBits_le_cost h
    have hlength := ghReplayPublicResponse_length_le
      P batches round cost hbatch hcount hbits
    change (encodeList (encodeList (encodeValue P.field))
      batches).length ≤ _
    omega

end SymPlGH.GHStatement
