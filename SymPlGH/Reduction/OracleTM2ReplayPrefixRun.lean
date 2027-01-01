module

public import SymPlGH.Reduction.OracleTM2ReplayCappedFold

/-!
# Charged runs for every answer-replay prefix

Each prefix of a genuine oracle transcript is replayed to the actual
configuration immediately after its last answer. The prefix itself is a
charged run, and the remaining run starts at that same configuration.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

private theorem answerCfg_constant
    {m : OracleTM2} {oracle : Bits → Bits}
    (before : m.Cfg) (next : m.core.tm.Λ)
    (q answer : Bits)
    (hquery : m.queryWord before = q)
    (hanswer : oracle q = answer) :
    m.answerCfg (fun _ => answer) before next =
      m.answerCfg oracle before next := by
  cases before
  simp [OracleTM2.answerCfg, hquery, hanswer]
  rfl

/-- Every displayed prefix of a genuine charged transcript has a real
run prefix and a real run suffix at the replayed configuration. -/
theorem replayAnswers_prefix_run
    {m : OracleTM2} {oracle : Bits → Bits}
    {start finish : m.Cfg}
    {steps cost fuel : ℕ}
    (consumed remaining : OracleTM2.Transcript)
    (h : m.Run oracle start finish steps cost
      (consumed ++ remaining))
    (hbudget : cost ≤ fuel) :
    ∃ (middle : m.Cfg)
      (prefixSteps prefixCost suffixSteps suffixCost : ℕ),
      m.replayAnswers fuel start (consumed.map Prod.snd) =
        some middle ∧
      m.Run oracle start middle prefixSteps prefixCost consumed ∧
      m.Run oracle middle finish suffixSteps suffixCost remaining ∧
      prefixCost ≤ cost ∧ suffixCost ≤ cost := by
  induction consumed generalizing start steps cost with
  | nil =>
      exact ⟨start, 0, 0, steps, cost,
        rfl, .refl start, by simpa using h,
        Nat.zero_le _, Nat.le_refl _⟩
  | cons first tail ih =>
      obtain ⟨q, answer⟩ := first
      obtain ⟨before, next, ordinarySteps, ordinaryCost,
        afterSteps, afterCost, hordinary, hnext,
        hquery, hanswer, hafter, _, hcost⟩ :=
        h.firstQuery_decompose rfl
      have hscanBudget : ordinarySteps ≤ fuel := by
        have hsteps := hordinary.steps_le
        omega
      have hscan : m.queryAtFuel fuel start =
          some (q, before, next) := by
        rw [m.queryAtFuel_of_query fuel start before next
          (hordinary.ordinaryAdvance_of_empty_query
            hnext fuel hscanBudget) hnext, hquery]
      have hfirst : m.replayOne fuel start answer =
          some (m.answerCfg oracle before next) := by
        simp only [OracleTM2.replayOne, hscan, Option.map_some]
        rw [answerCfg_constant before next q answer hquery hanswer]
      have hafterBudget : afterCost ≤ fuel := by omega
      obtain ⟨middle, prefixSteps, prefixCost,
        suffixSteps, suffixCost, hreplay,
        hprefix, hsuffix, hprefixCost,
        hsuffixCost⟩ :=
        ih hafter hafterBudget
      have hqueryRun :
          m.Run oracle before middle
            (prefixSteps + 1)
            (prefixCost + 1 + q.length + answer.length)
            ((q, answer) :: tail) := by
        simpa [hquery, hanswer] using
          (OracleTM2.Run.query next hnext hprefix)
      have hjoined :
          m.Run oracle start middle
            (ordinarySteps + 1 + prefixSteps)
            (ordinaryCost + 1 + q.length +
              answer.length + prefixCost)
            ((q, answer) :: tail) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hordinary.trans hqueryRun
      refine ⟨middle, ordinarySteps + 1 + prefixSteps,
        ordinaryCost + 1 + q.length + answer.length +
          prefixCost, suffixSteps, suffixCost, ?_, hjoined,
        hsuffix, ?_, ?_⟩
      · simp only [List.map_cons]
        rw [m.replayAnswers_cons_replayOne, hfirst]
        exact hreplay
      · omega
      · omega

end PlanarHom.Complexity.OracleTM2.Run
