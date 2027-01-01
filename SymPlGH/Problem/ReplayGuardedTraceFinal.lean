module

public import SymPlGH.Problem.ReplayGuardedTrace
public import SymPlGH.Problem.ReplayTraceFinal

/-!
# Final recovery after guarded GH replay

The guarded public strategy follows one promised charged source run,
stops when that run halts, and recovers the same natural count at the
source-time round budget. Its validity premise concerns only the
queries recorded in that actual run.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

/-- For a charged oracle run within the polynomial budget whose queries are all valid, the replay
    recovery program applied to the guarded answer trace returns the machine's output count. -/
theorem ghGuardedReplayRecovery_correct_of_chargedRun
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (oracle : Bits → Bits)
    (ho : ∀ raw, (publicBitProblem P).valid raw →
      oracle raw = (publicBitProblem P).value raw)
    (input : Bits) (count : ℕ)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input)
      (m.final (BitEncoding.nat.encode count))
      steps cost transcript)
    (hbudget : cost ≤ p.eval input.length)
    (hvalid : ∀ raw answer,
      (raw, answer) ∈ transcript →
      (publicBitProblem P).valid raw) :
    (ghReplayRecoveryProgram P.field m p).run
      (input, adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input (p.eval input.length)) = count := by
  have hfull : m.Run oracle (m.initial input)
      (m.final (BitEncoding.nat.encode count))
      steps cost (transcript ++ []) := by
    simpa only [List.append_nil] using h
  have hanswers := ghGuardedReplayTrace_prefix_answers
    P m p guard fallback oracle ho input
    (m.final (BitEncoding.nat.encode count))
    steps cost transcript [] hfull hbudget
    (by simpa only [List.append_nil] using hvalid)
  have hstop := ghGuardedReplayNextProgram_none_of_charged_final
    P m p guard fallback oracle input
    (BitEncoding.nat.encode count) steps cost transcript
    (adaptiveAnswerTrace
      (ghGuardedReplayNextProgram P m p guard fallback).run
      (value P) input transcript.length)
    h hbudget hanswers
  have hlength : transcript.length ≤ p.eval input.length :=
    h.query_count_le.trans hbudget
  have hround : p.eval input.length =
      transcript.length +
        (p.eval input.length - transcript.length) := by
    omega
  rw [hround,
    adaptiveAnswerTrace_add_of_none
      (ghGuardedReplayNextProgram P m p guard fallback).run
      (value P) input transcript.length
      (p.eval input.length - transcript.length) hstop]
  exact ghReplayRecoveryProgram_run_of_chargedRun
    P m p oracle input count steps cost transcript
    (adaptiveAnswerTrace
      (ghGuardedReplayNextProgram P m p guard fallback).run
      (value P) input transcript.length)
    h hbudget hanswers

end SymPlGH.GHStatement
