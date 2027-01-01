module

public import SymPlGH.Reduction.OracleTM2ReplayPrefixRun
public import SymPlGH.Reduction.OracleTM2UniformQueryPromise

/-!
# The next charged oracle request after a transcript prefix

Replaying the answers in a prefix of a charged run and scanning with
fuel at least the total charged cost exposes the next recorded request.
The query and answer words are both paid for by that cost.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- The next raw request after an actual transcript prefix is exactly
the next request recorded by the original oracle execution. -/
theorem rawNextQuery_of_charged_prefix
    {m : OracleTM2} {oracle : Bits → Bits}
    (input : Bits) (finish : m.Cfg)
    (steps cost fuel : ℕ)
    (seen tail : OracleTM2.Transcript)
    (q a : Bits)
    (h : m.Run oracle (m.initial input) finish
      steps cost (seen ++ (q, a) :: tail))
    (hbudget : cost ≤ fuel) :
    m.rawNextQuery (fun _ => fuel) input
      (seen.map Prod.snd) = some q := by
  obtain ⟨middle, prefixSteps, prefixCost,
    suffixSteps, suffixCost, hreplay,
    _, hsuffix, _, hsuffixCost⟩ :=
    h.replayAnswers_prefix_run seen ((q, a) :: tail)
      hbudget
  obtain ⟨before, next, hadvance, hcontinuation,
    hqueryWord, _⟩ :=
    hsuffix.firstQuery_visible_at_budget rfl fuel
      (hsuffixCost.trans hbudget)
  have hquery : m.queryAtFuel fuel middle =
      some (q, before, next) := by
    rw [m.queryAtFuel_of_query fuel middle before next
      hadvance hcontinuation, hqueryWord]
  simp [OracleTM2.rawNextQuery, hreplay, hquery]

/-- The next query and its answer fit in the original source-paid
charged cost, even after any displayed transcript prefix. -/
theorem next_query_answer_length_le_cost
    {m : OracleTM2} {oracle : Bits → Bits}
    {input : Bits} {finish : m.Cfg}
    {steps cost : ℕ}
    (seen tail : OracleTM2.Transcript)
    (q a : Bits)
    (h : m.Run oracle (m.initial input) finish
      steps cost (seen ++ (q, a) :: tail)) :
    q.length + a.length ≤ cost := by
  obtain ⟨middle, prefixSteps, prefixCost,
    suffixSteps, suffixCost, _, _,
    hsuffix, _, hsuffixCost⟩ :=
    h.replayAnswers_prefix_run seen ((q, a) :: tail)
      (Nat.le_refl cost)
  exact (hsuffix.query_answer_length_le
    (by simp)).trans hsuffixCost

end PlanarHom.Complexity.OracleTM2.Run
