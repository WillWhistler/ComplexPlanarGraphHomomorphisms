module

public import SymPlGH.Problem.ReplayGuardedStructuredPrograms
public import SymPlGH.Problem.ReplayStructuredPrograms
/-!
# Charged GH replay trace through a total query guard

The source reduction certifies its queries on the actual charged run.
The guard maps each such raw word to an official plane graph. Induction
on transcript prefixes then identifies the public adaptive answer
history with the source machine's raw answer history, without assuming
that arbitrary answer histories produce promised source queries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

/-- The guarded public next program prints the recorded source query
and its answer is the recorded raw oracle answer. -/
theorem ghGuardedReplayNextProgram_singleton_of_transcript_prefix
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
      publicInputBits.encode query = raw ∧
      oracle raw = answer := by
  obtain ⟨query, hnext, hcode⟩ :=
    ghGuardedReplayNextProgram_singleton_of_chargedPrefix
      P m p guard fallback oracle input finish steps cost
      seen tail raw answer batches h hbudget hanswers hvalid
  obtain ⟨_, _, _, _, _, _, _, hsuffix, _, _⟩ :=
    h.replayAnswers_prefix_run seen ((raw, answer) :: tail)
      hbudget
  obtain ⟨_, _, _, _, _, _, _, _, _,
    hanswer, _, _, _⟩ :=
    hsuffix.firstQuery_decompose rfl
  exact ⟨query, hnext, hcode, hanswer⟩

/-- On every prefix of an actual promised charged run, the encoded
public answer batches equal the recorded raw answer words. -/
theorem ghGuardedReplayTrace_prefix_answers
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput)
    (oracle : Bits → Bits)
    (ho : ∀ raw, (publicBitProblem P).valid raw →
      oracle raw = (publicBitProblem P).value raw)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ)
    (seen tail : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish
      steps cost (seen ++ tail))
    (hbudget : cost ≤ p.eval input.length)
    (hvalid : ∀ raw answer,
      (raw, answer) ∈ seen ++ tail →
      (publicBitProblem P).valid raw) :
    (ghFieldHistoryToRawFlat P.field).run
      (adaptiveAnswerTrace
        (ghGuardedReplayNextProgram P m p guard fallback).run
        (value P) input seen.length) =
      seen.map Prod.snd := by
  induction seen using List.reverseRecOn generalizing tail with
  | nil =>
      rfl
  | append_singleton before entry ih =>
      obtain ⟨raw, answer⟩ := entry
      have hbefore : m.Run oracle (m.initial input) finish
          steps cost (before ++ (raw, answer) :: tail) := by
        simpa only [List.append_assoc, List.singleton_append] using h
      have hvalidBefore : ∀ q a,
          (q, a) ∈ before ++ (raw, answer) :: tail →
          (publicBitProblem P).valid q := by
        intro q a hmem
        exact hvalid q a (by
          simpa only [List.append_assoc,
            List.singleton_append] using hmem)
      have hhistory := ih ((raw, answer) :: tail)
        hbefore hvalidBefore
      have hrawvalid : (publicBitProblem P).valid raw :=
        hvalidBefore raw answer (by simp)
      obtain ⟨query, hnext, hcode, horacle⟩ :=
        ghGuardedReplayNextProgram_singleton_of_transcript_prefix
          P m p guard fallback oracle input finish
          steps cost before tail raw answer
          (adaptiveAnswerTrace
            (ghGuardedReplayNextProgram P m p guard fallback).run
            (value P) input before.length)
          hbefore hbudget hhistory hrawvalid
      have hanswer :
          (publicAnswerBits P).encode (value P query) = answer := by
        rw [← publicBitProblem_value_encode P query,
          hcode, ← ho raw hrawvalid]
        exact horacle
      have htrace :
          adaptiveAnswerTrace
            (ghGuardedReplayNextProgram P m p guard fallback).run
            (value P) input (before ++ [(raw, answer)]).length =
          adaptiveAnswerTrace
            (ghGuardedReplayNextProgram P m p guard fallback).run
            (value P) input before.length ++
              [[value P query]] := by
        simp only [List.length_append, List.length_singleton,
          adaptiveAnswerTrace, hnext,
          List.map_singleton]
      rw [htrace,
        ghFieldHistoryToRawFlat_append_singleton,
        hhistory,
        ghFieldAnswerToRaw_run_public,
        hanswer]
      simp only [List.map_append, List.map_singleton]

end SymPlGH.GHStatement
