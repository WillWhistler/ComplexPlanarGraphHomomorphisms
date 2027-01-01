module

public import SymPlGH.Reduction.OracleTM2FirstQuery

/-!
# Sequential replay of charged oracle answers

The semantic scanner advances a fixed oracle TM2 machine to its next
request and installs one supplied answer. Replaying the actual answer
transcript reaches a configuration from which the original run has no
remaining oracle requests. A separate costed configuration codec is
needed to turn this replay into the public adaptive program.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open PlanarHom.Complexity

/-- Replay one answer per query using a fixed ordinary-step budget for
each scan. A missing query makes the replay fail. -/
def replayAnswers (m : OracleTM2) (fuel : ℕ)
    (start : m.Cfg) : List Bits → Option m.Cfg
  | [] => some start
  | answer :: answers => do
      let (_, before, next) ← m.queryAtFuel fuel start
      m.replayAnswers fuel
        (m.answerCfg (fun _ => answer) before next) answers

/-- Replaying no answers returns the start configuration. -/
@[simp] theorem replayAnswers_nil (m : OracleTM2) (fuel : ℕ)
    (start : m.Cfg) :
    m.replayAnswers fuel start [] = some start := rfl

/-- Replaying an answer runs to the next query, answers it, and continues. -/
@[simp] theorem replayAnswers_cons (m : OracleTM2) (fuel : ℕ)
    (start : m.Cfg) (answer : Bits) (answers : List Bits) :
    m.replayAnswers fuel start (answer :: answers) =
      (m.queryAtFuel fuel start).bind
        (fun entry => m.replayAnswers fuel
          (m.answerCfg (fun _ => answer) entry.2.1 entry.2.2)
          answers) := rfl

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

variable {m : OracleTM2} {oracle : Bits → Bits}
variable {c d : m.Cfg} {steps cost fuel : ℕ}

private theorem answerCfg_const_eq
    (before : m.Cfg) (next : m.core.tm.Λ)
    (q answer : Bits)
    (hquery : m.queryWord before = q)
    (hanswer : oracle q = answer) :
    m.answerCfg (fun _ => answer) before next =
      m.answerCfg oracle before next := by
  cases before
  simp [OracleTM2.answerCfg, hquery, hanswer]
  rfl

/-- Replaying the exact answers of a charged run consumes all its query
instructions. The retained suffix is a query-free run ending at the
original final configuration, with no larger charged cost. -/
theorem replayAnswers_run
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle c d steps cost transcript)
    (hbudget : cost ≤ fuel) :
    ∃ (remaining : m.Cfg) (suffixSteps suffixCost : ℕ),
      m.replayAnswers fuel c (transcript.map Prod.snd) =
        some remaining ∧
      m.Run oracle remaining d suffixSteps suffixCost [] ∧
      suffixCost ≤ cost := by
  induction transcript generalizing c d steps cost with
  | nil =>
      exact ⟨c, steps, cost, rfl, h, Nat.le_refl _⟩
  | cons first tail ih =>
      obtain ⟨q, answer⟩ := first
      obtain ⟨before, next, prefixSteps, prefixCost,
        remainingSteps, remainingCost,
        hprefix, hnext, hquery, hanswer, hremaining,
        _, hcost⟩ := h.firstQuery_decompose rfl
      have hscanBudget : prefixSteps ≤ fuel := by
        have hprefixCost := hprefix.steps_le
        omega
      have hscan := hprefix.ordinaryAdvance_of_empty_query
        hnext fuel hscanBudget
      have hfirst : m.queryAtFuel fuel c =
          some (q, before, next) := by
        rw [m.queryAtFuel_of_query fuel c before next hscan hnext,
          hquery]
      have hremainingBudget : remainingCost ≤ fuel := by omega
      obtain ⟨last, suffixSteps, suffixCost,
        hreplay, hlast, hlastCost⟩ :=
        ih hremaining hremainingBudget
      refine ⟨last, suffixSteps, suffixCost, ?_, hlast, ?_⟩
      · simp only [List.map_cons, OracleTM2.replayAnswers]
        rw [hfirst]
        change m.replayAnswers fuel
          (m.answerCfg (fun _ => answer) before next)
          (tail.map Prod.snd) = some last
        rw [answerCfg_const_eq before next q answer hquery hanswer]
        exact hreplay
      · omega

/-- If the original run halts after its last answer, replay plus one
bounded ordinary scan also recognizes that there are no further queries. -/
theorem replayAnswers_final_halt
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle c d steps cost transcript)
    (hbudget : cost ≤ fuel)
    (hordinary : m.continuation d = none)
    (hhalt : m.core.tm.step d = none) :
    ∃ remaining : m.Cfg,
      m.replayAnswers fuel c (transcript.map Prod.snd) =
        some remaining ∧
      m.queryAtFuel fuel remaining = none := by
  obtain ⟨remaining, suffixSteps, suffixCost,
    hreplay, hremaining, hcost⟩ :=
      h.replayAnswers_run transcript hbudget
  refine ⟨remaining, hreplay, ?_⟩
  exact hremaining.queryAtFuel_none_of_empty_halt
    hordinary hhalt fuel (hcost.trans hbudget)

end PlanarHom.Complexity.OracleTM2.Run
