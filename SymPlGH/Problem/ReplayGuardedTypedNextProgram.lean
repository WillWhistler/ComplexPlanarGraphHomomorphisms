module

public import SymPlGH.Problem.ReplayTypedNextProgram
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Reduction.OracleTM2ReplayNextChargedQuery

/-!
# Guarded public GH query replay

A total costed raw-word guard can return a plane graph for a promised
query and any optional plane graph on other words. Bounded oracle replay
first prints an optional raw word. Mapping the guard over that option
and flattening the result gives a physical typed next-query program.
The code equation needs validity only for the displayed query, so it
can be used on a charged source transcript without an all-history
query-safety premise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH
open SymPlGH.Complexity.Structured

/-- A total costed parser or sanitizer for public GH oracle words. On
promised words it must recover the exact public graph code. -/
structure PublicQueryGuard {q : ℕ} (P : Presentation q) where
  program : Program (List Bool) (Option PlaneGraphInput)
    bitstringEncoding
    (optionBitEncoding publicInputBits.toFinEncoding)
  correct : ∀ raw, (publicBitProblem P).valid raw →
    ∃ query, program.run raw = some query ∧
      publicInputBits.encode query = raw

/-- Capped raw replay followed by the physical word guard. -/
noncomputable def guardedReplayTypedNextProgram {q : ℕ}
    (P : Presentation q) (m : OracleTM2)
    (p : Polynomial ℕ) (guard : PublicQueryGuard P) :
    Program (List Bool × List (List Bool))
      (Option PlaneGraphInput)
      replayRawAdaptiveInputEncoding
      (optionBitEncoding publicInputBits.toFinEncoding) :=
  (optionGetD
    (optionBitEncoding publicInputBits.toFinEncoding) none).comp
    ((mapOptionProgram guard.program []).comp
      (m.replayNextRawQueryWithFuelProgram p))

/-- The guarded next query program applies the guard to the next raw query of the replay. -/
@[simp] theorem guardedReplayTypedNextProgram_run {q : ℕ}
    (P : Presentation q) (m : OracleTM2)
    (p : Polynomial ℕ) (guard : PublicQueryGuard P)
    (input : List Bool × List (List Bool)) :
    (guardedReplayTypedNextProgram P m p guard).run input =
      ((m.replayNextRawQueryWithFuelProgram p).run input).bind
        guard.program.run := by
  simp only [guardedReplayTypedNextProgram, Program.comp_run,
    mapOptionProgram_run, optionGetD_run]
  cases (m.replayNextRawQueryWithFuelProgram p).run input <;> rfl

/-- The actual prefix yields one typed public query, whose code is the
recorded raw request. -/
theorem guardedReplayTypedNextProgram_some_of_chargedPrefix
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (oracle : Bits → Bits)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ)
    (seen tail : OracleTM2.Transcript)
    (raw answer : Bits)
    (h : m.Run oracle (m.initial input) finish
      steps cost (seen ++ (raw, answer) :: tail))
    (hbudget : cost ≤ p.eval input.length)
    (hvalid : (publicBitProblem P).valid raw) :
    ∃ query : PlaneGraphInput,
      (guardedReplayTypedNextProgram P m p guard).run
        (input, seen.map Prod.snd) = some query ∧
      publicInputBits.encode query = raw := by
  obtain ⟨middle, prefixSteps, prefixCost, _, _, _,
    hprefix, _, hprefixCost, _⟩ :=
    h.replayAnswers_prefix_run seen ((raw, answer) :: tail)
      hbudget
  have hraw : (m.replayNextRawQueryWithFuelProgram p).run
      (input, seen.map Prod.snd) = some raw := by
    rw [OracleTM2.Run.replayNextRawQueryWithFuelProgram_run_of_chargedRun
      p input middle prefixSteps prefixCost seen hprefix
      (hprefixCost.trans hbudget)]
    exact OracleTM2.Run.rawNextQuery_of_charged_prefix
      input finish steps cost (p.eval input.length)
      seen tail raw answer h hbudget
  obtain ⟨query, hquery, hcode⟩ := guard.correct raw hvalid
  refine ⟨query, ?_, hcode⟩
  rw [guardedReplayTypedNextProgram_run, hraw]
  exact hquery

end SymPlGH.GHStatement
