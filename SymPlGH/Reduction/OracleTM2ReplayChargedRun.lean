module

public import SymPlGH.Reduction.OracleTM2ReplaySourceCap

/-!
# Exact capped replay on a genuine charged oracle transcript

The cap is computed from the original input length and the charged fuel.
Every physical fold prefix matches an actual run prefix, so the reset
branch of the capped standard-TM2 machine is never taken.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- Any cap above the charged-run bound preserves every genuine replay
prefix in the physical fold. -/
theorem replayCappedFoldProgram_run_of_chargedRun_cap
    {m : OracleTM2} {oracle : Bits → Bits}
    (input : Bits) (finish : m.Cfg)
    (steps cost fuel : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish
      steps cost transcript)
    (hbudget : cost ≤ fuel)
    (cap : ℕ)
    (hcap : m.replaySourceCap input.length fuel ≤ cap) :
    m.replayCappedFoldProgram.run
        ((cap,
          some (fuel, m.initial input)),
          transcript.map Prod.snd) =
      (cap,
        (m.replayAnswers fuel (m.initial input)
          (transcript.map Prod.snd)).map
            (fun next => (fuel, next))) := by
  apply m.replayCappedFoldProgram_run_of_prefixBound
  intro consumed remaining heq
  let seen := transcript.take consumed.length
  let unseen := transcript.drop consumed.length
  have hsplit : transcript = seen ++ unseen := by
    exact (List.take_append_drop consumed.length transcript).symm
  have hmap : seen.map Prod.snd = consumed := by
    dsimp only [seen]
    rw [List.map_take, heq]
    simp
  have hrun : m.Run oracle (m.initial input) finish
      steps cost (seen ++ unseen) := by
    simpa only [← hsplit] using h
  obtain ⟨middle, prefixSteps, prefixCost,
    suffixSteps, suffixCost, hreplay,
    hprefixRun, _, hprefixCost, _⟩ :=
    replayAnswers_prefix_run seen unseen hrun hbudget
  rw [← hmap, hreplay]
  exact (m.replayStateBitEncoding_size_le_sourceCap
    oracle input middle prefixSteps prefixCost fuel
    seen hprefixRun (hprefixCost.trans hbudget)).trans hcap

end PlanarHom.Complexity.OracleTM2.Run
