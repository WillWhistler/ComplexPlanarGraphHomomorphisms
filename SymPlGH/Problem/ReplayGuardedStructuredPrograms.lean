module

public import SymPlGH.Problem.ReplayGuardedTypedNextProgram
public import SymPlGH.Problem.ReplayStructuredPrograms

/-!
# Public next-round program with a costed raw-query guard

The fixed-field answer history is serialized for the source oracle
machine, then bounded replay and the raw-word guard print at most one
typed public graph. On a genuine charged prefix, the source reduction's
validity certificate for that one query gives exact code agreement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH
open SymPlGH.Complexity.Structured

/-- The physical public next-round program with a total raw-word guard. -/
noncomputable def ghGuardedReplayNextProgram
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput) :
    Program (List Bool × List (List P.field.K))
      (Option (List PlaneGraphInput))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)))
      (optionBitEncoding
        (listBitEncoding publicInputBits.toFinEncoding)) :=
  (mapOptionProgram
    (singletonFramedList publicInputBits.toFinEncoding)
    fallback).comp
      ((guardedReplayTypedNextProgram P m p guard).comp
        (ghReplayRawHistoryPairProgram P.field))

/-- The guarded next-round program runs the raw guarded replay on the recoded history. -/
@[simp] theorem ghGuardedReplayNextProgram_run
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (input : List Bool) (batches : List (List P.field.K)) :
    (ghGuardedReplayNextProgram P m p guard fallback).run
      (input, batches) =
      ((guardedReplayTypedNextProgram P m p guard).run
        (input, (ghFieldHistoryToRawFlat P.field).run batches)).map
        (fun query => [query]) := by
  simp only [ghGuardedReplayNextProgram, Program.comp_run,
    ghReplayRawHistoryPairProgram_run, mapOptionProgram_run]
  congr 1

/-- A genuine charged prefix prints exactly one official plane graph
with the same public query bits as the recorded source query. -/
theorem ghGuardedReplayNextProgram_singleton_of_chargedPrefix
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (oracle : Bits → Bits)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ)
    (seen tail : OracleTM2.Transcript)
    (raw answer : Bits)
    (batches : List (List P.field.K))
    (h : m.Run oracle (m.initial input) finish
      steps cost (seen ++ (raw, answer) :: tail))
    (hbudget : cost ≤ p.eval input.length)
    (hanswers : (ghFieldHistoryToRawFlat P.field).run batches =
      seen.map Prod.snd)
    (hvalid : (publicBitProblem P).valid raw) :
    ∃ query : PlaneGraphInput,
      (ghGuardedReplayNextProgram P m p guard fallback).run
        (input, batches) = some [query] ∧
      publicInputBits.encode query = raw := by
  obtain ⟨query, hquery, hcode⟩ :=
    guardedReplayTypedNextProgram_some_of_chargedPrefix
      P m p guard oracle input finish steps cost
      seen tail raw answer h hbudget hvalid
  refine ⟨query, ?_, hcode⟩
  rw [ghGuardedReplayNextProgram_run, hanswers, hquery]
  rfl

/-- A completed charged source run has no further guarded public query. -/
theorem ghGuardedReplayNextProgram_none_of_charged_final
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (oracle : Bits → Bits)
    (input output : Bits)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (batches : List (List P.field.K))
    (h : m.Run oracle (m.initial input)
      (m.final output) steps cost transcript)
    (hbudget : cost ≤ p.eval input.length)
    (hanswers : (ghFieldHistoryToRawFlat P.field).run batches =
      transcript.map Prod.snd) :
    (ghGuardedReplayNextProgram P m p guard fallback).run
      (input, batches) = none := by
  have hordinary : m.continuation (m.final output) = none := by
    simp [OracleTM2.continuation, OracleTM2.final,
      Turing.haltList]
  have hhalt : m.core.tm.step (m.final output) = none := by
    simp [OracleTM2.final, Turing.haltList,
      Turing.FinTM2.step, Turing.TM2.step]
    rfl
  obtain ⟨_, hreplay, hquery⟩ :=
    h.replayAnswers_final_halt transcript hbudget
      hordinary hhalt
  have hraw : m.rawNextQuery
      (fun word => p.eval word.length)
      input (transcript.map Prod.snd) = none := by
    simp [OracleTM2.rawNextQuery, hreplay, hquery]
  rw [ghGuardedReplayNextProgram_run, hanswers,
    guardedReplayTypedNextProgram_run,
    OracleTM2.Run.replayNextRawQueryWithFuelProgram_run_of_chargedRun
      p input (m.final output) steps cost transcript h hbudget,
    hraw]
  rfl

end SymPlGH.GHStatement
