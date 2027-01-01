module

public import PlanarHom.OracleRunExtensionality

/-!
# First-query decomposition of a charged oracle execution

A run with a nonempty transcript has a query-free TM2 prefix, followed
by its first oracle instruction and the remaining run. The exact query,
answer, step count, and charged cost are preserved. This is the run-side
decomposition used when compiling a sequential oracle machine into
rounds of public queries.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open PlanarHom.Complexity

/-- One ordinary TM2 transition, with query and halt configurations held
fixed. Its iteration can inspect a bounded execution without consulting
an oracle. -/
def ordinaryTransition (m : OracleTM2) (cfg : m.Cfg) : m.Cfg :=
  match m.continuation cfg with
  | some _ => cfg
  | none => (m.core.tm.step cfg).getD cfg

/-- Deterministic ordinary execution for a fixed number of steps. -/
def ordinaryAdvance (m : OracleTM2) (fuel : ℕ)
    (cfg : m.Cfg) : m.Cfg :=
  m.ordinaryTransition^[fuel] cfg

/-- At a query, the ordinary transition stays put. -/
theorem ordinaryTransition_query {m : OracleTM2}
    (cfg : m.Cfg) {next : m.core.tm.Λ}
    (hquery : m.continuation cfg = some next) :
    m.ordinaryTransition cfg = cfg := by
  simp [ordinaryTransition, hquery]

/-- Off a query, the ordinary transition takes the machine step. -/
theorem ordinaryTransition_step {m : OracleTM2}
    (cfg nextCfg : m.Cfg)
    (hordinary : m.continuation cfg = none)
    (hstep : m.core.tm.step cfg = some nextCfg) :
    m.ordinaryTransition cfg = nextCfg := by
  simp only [ordinaryTransition, hordinary]
  change (m.core.tm.step cfg).getD cfg = nextCfg
  rw [hstep]
  rfl

/-- At a halt, the ordinary transition stays put. -/
theorem ordinaryTransition_halt {m : OracleTM2}
    (cfg : m.Cfg)
    (hordinary : m.continuation cfg = none)
    (hhalt : m.core.tm.step cfg = none) :
    m.ordinaryTransition cfg = cfg := by
  simp only [ordinaryTransition, hordinary]
  change (m.core.tm.step cfg).getD cfg = cfg
  rw [hhalt]
  rfl

/-- The first query exposed by a bounded ordinary scan. The retained
configuration and continuation label determine where its answer resumes. -/
def queryAtFuel (m : OracleTM2) (fuel : ℕ)
    (cfg : m.Cfg) : Option (Bits × m.Cfg × m.core.tm.Λ) :=
  let before := m.ordinaryAdvance fuel cfg
  match m.continuation before with
  | none => none
  | some next => some (m.queryWord before, before, next)

/-- If an oracle machine reaches a query state at a fuel, the first query is found at that fuel. -/
theorem queryAtFuel_of_query {m : OracleTM2}
    (fuel : ℕ) (cfg before : m.Cfg) (next : m.core.tm.Λ)
    (hadvance : m.ordinaryAdvance fuel cfg = before)
    (hquery : m.continuation before = some next) :
    m.queryAtFuel fuel cfg =
      some (m.queryWord before, before, next) := by
  simp [queryAtFuel, hadvance, hquery]

/-- A run that halts before a query has no query. -/
theorem queryAtFuel_of_halt {m : OracleTM2}
    (fuel : ℕ) (cfg before : m.Cfg)
    (hadvance : m.ordinaryAdvance fuel cfg = before)
    (hhalt : m.continuation before = none) :
    m.queryAtFuel fuel cfg = none := by
  simp [queryAtFuel, hadvance, hhalt]

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

variable {m : OracleTM2} {oracle : Bits → Bits}
variable {c d : m.Cfg} {steps cost : ℕ}
variable {transcript : OracleTM2.Transcript}

/-- On a run with no oracle calls, the deterministic scan reaches the
same configuration after precisely the recorded ordinary transitions. -/
theorem ordinaryAdvance_of_empty
    (h : m.Run oracle c d steps cost transcript)
    (hempty : transcript = []) :
    m.ordinaryAdvance steps c = d := by
  induction h with
  | refl => rfl
  | @ordinary c middle d restSteps restCost qs hn ht hr ih =>
      change m.ordinaryTransition^[restSteps + 1] c = d
      rw [Function.iterate_succ_apply]
      rw [m.ordinaryTransition_step c middle hn ht]
      exact ih hempty
  | @query c d restSteps restCost qs next hq hr ih =>
      cases hempty

/-- Once the scan reaches a query, additional ordinary fuel leaves it at
that same query configuration. -/
theorem ordinaryAdvance_of_empty_query
    (h : m.Run oracle c d steps cost [])
    {next : m.core.tm.Λ} (hquery : m.continuation d = some next)
    (fuel : ℕ) (hsteps : steps ≤ fuel) :
    m.ordinaryAdvance fuel c = d := by
  have hfuel : fuel = (fuel - steps) + steps :=
    (Nat.sub_add_cancel hsteps).symm
  rw [hfuel]
  unfold OracleTM2.ordinaryAdvance
  rw [Function.iterate_add_apply]
  change m.ordinaryAdvance (fuel - steps)
    (m.ordinaryAdvance steps c) = d
  rw [h.ordinaryAdvance_of_empty rfl]
  exact Function.iterate_fixed
    (m.ordinaryTransition_query d hquery) _

/-- A query-free run that stops at an ordinary halt remains there when
the bounded scan has more fuel than the run used. -/
theorem ordinaryAdvance_of_empty_halt
    (h : m.Run oracle c d steps cost [])
    (hordinary : m.continuation d = none)
    (hhalt : m.core.tm.step d = none)
    (fuel : ℕ) (hsteps : steps ≤ fuel) :
    m.ordinaryAdvance fuel c = d := by
  have hfuel : fuel = (fuel - steps) + steps :=
    (Nat.sub_add_cancel hsteps).symm
  rw [hfuel]
  unfold OracleTM2.ordinaryAdvance
  rw [Function.iterate_add_apply]
  change m.ordinaryAdvance (fuel - steps)
    (m.ordinaryAdvance steps c) = d
  rw [h.ordinaryAdvance_of_empty rfl]
  exact Function.iterate_fixed
    (m.ordinaryTransition_halt d hordinary hhalt) _

/-- Split a charged run at the first actual oracle instruction. The
query-free prefix is a run of the original finite-control TM2 machine;
the answer and its length are charged at the split instruction. -/
theorem firstQuery_decompose
    (h : m.Run oracle c d steps cost transcript)
    {q a : Bits} {tail : OracleTM2.Transcript}
    (hcons : transcript = (q, a) :: tail) :
    ∃ (before : m.Cfg) (next : m.core.tm.Λ)
      (prefixSteps prefixCost suffixSteps suffixCost : ℕ),
      m.Run oracle c before prefixSteps prefixCost [] ∧
      m.continuation before = some next ∧
      m.queryWord before = q ∧ oracle q = a ∧
      m.Run oracle (m.answerCfg oracle before next) d
        suffixSteps suffixCost tail ∧
      steps = prefixSteps + 1 + suffixSteps ∧
      cost = prefixCost + 1 + q.length + a.length + suffixCost := by
  induction h generalizing q a tail with
  | refl c =>
      cases hcons
  | @ordinary c middle d restSteps restCost qs hn ht hr ih =>
      obtain ⟨before, next, prefixSteps, prefixCost,
        suffixSteps, suffixCost, hprefix, hnext, hquery,
        hanswer, hsuffix, hsteps, hcost⟩ := ih hcons
      refine ⟨before, next, prefixSteps + 1, prefixCost + 1,
        suffixSteps, suffixCost, ?_, hnext, hquery,
        hanswer, hsuffix, ?_, ?_⟩
      · exact .ordinary hn ht hprefix
      · omega
      · omega
  | @query c d restSteps restCost qs next hnext hr ih =>
      cases hcons
      refine ⟨c, next, 0, 0, restSteps, restCost,
        .refl c, hnext, rfl, rfl, hr, ?_, ?_⟩
      · omega
      · omega

/-- Any budget at least the charged run cost exposes the first query by
ordinary TM2 scanning, with its exact public word. -/
theorem firstQuery_visible_at_budget
    (h : m.Run oracle c d steps cost transcript)
    {q a : Bits} {tail : OracleTM2.Transcript}
    (hcons : transcript = (q, a) :: tail)
    (fuel : ℕ) (hbudget : cost ≤ fuel) :
    ∃ (before : m.Cfg) (next : m.core.tm.Λ),
      m.ordinaryAdvance fuel c = before ∧
      m.continuation before = some next ∧
      m.queryWord before = q ∧ oracle q = a := by
  obtain ⟨before, next, prefixSteps, prefixCost,
    suffixSteps, suffixCost, hprefix, hnext, hquery,
    hanswer, _, _, hcost⟩ := h.firstQuery_decompose hcons
  have hsteps : prefixSteps ≤ fuel := by
    have hprefixBound := hprefix.steps_le
    omega
  exact ⟨before, next,
    hprefix.ordinaryAdvance_of_empty_query hnext fuel hsteps,
    hnext, hquery, hanswer⟩

/-- When the complete run makes no queries and ends at an ordinary halt,
the same bounded scanner reports no query. -/
theorem queryAtFuel_none_of_empty_halt
    (h : m.Run oracle c d steps cost [])
    (hordinary : m.continuation d = none)
    (hhalt : m.core.tm.step d = none)
    (fuel : ℕ) (hbudget : cost ≤ fuel) :
    m.queryAtFuel fuel c = none := by
  have hsteps := h.steps_le.trans hbudget
  exact m.queryAtFuel_of_halt fuel c d
    (h.ordinaryAdvance_of_empty_halt hordinary hhalt fuel hsteps)
    hordinary

end PlanarHom.Complexity.OracleTM2.Run
