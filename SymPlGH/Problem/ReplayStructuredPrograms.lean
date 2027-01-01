module

public import SymPlGH.Problem.RawAnswerHistoryWriter
public import SymPlGH.Problem.ReplayTypedNextProgram
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Reduction.OracleTM2ReplayNextChargedQuery

/-!
# Physical GH next-round and recovery programs from a raw oracle machine

The source machine consumes one raw answer word per oracle call. The
public adaptive interface groups field answers into batches. These
programs serialize and flatten that history, run the source-paid replay,
and return one public plane-graph query per live round and a natural
number at recovery.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

/-- Convert a typed fixed-field answer transcript into the raw answer
history accepted by the source oracle machine. -/
noncomputable def ghReplayRawHistoryPairProgram
    (F : ExactFieldPresentation) :
    Program (List Bool × List (List F.K))
      (List Bool × List (List Bool))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      replayRawAdaptiveInputEncoding :=
  (ghFieldHistoryToRawFlat F).mapSecond bitstringEncoding

/-- The history pair program pairs the input with the flattened raw encoding of the answer batches. -/
@[simp] theorem ghReplayRawHistoryPairProgram_run
    (F : ExactFieldPresentation)
    (input : List Bool) (batches : List (List F.K)) :
    (ghReplayRawHistoryPairProgram F).run (input, batches) =
      (input, (ghFieldHistoryToRawFlat F).run batches) := by
  simp [ghReplayRawHistoryPairProgram]

/-- A physical one-query adaptive next-round program. The fallback graph
is a fixed code used only by the optional-map implementation; `none`
requires no graph output. -/
noncomputable def ghReplayNextProgram
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length))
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
      ((replayTypedNextProgram P m p safe).comp
        (ghReplayRawHistoryPairProgram P.field))

/-- The next-round program runs the raw replay on the recoded history. -/
@[simp] theorem ghReplayNextProgram_run
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length))
    (fallback : PlaneGraphInput)
    (input : List Bool) (batches : List (List P.field.K)) :
    (ghReplayNextProgram P m p safe fallback).run
      (input, batches) =
      ((replayTypedNextProgram P m p safe).run
        (input, (ghFieldHistoryToRawFlat P.field).run batches)).map
        (fun query => [query]) := by
  rw [ghReplayNextProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [mapOptionProgram_run,
    ghReplayRawHistoryPairProgram_run]
  congr 1

/-- A physical natural-number recovery program from the same typed
fixed-field answer transcript. -/
noncomputable def ghReplayRecoveryProgram
    (F : ExactFieldPresentation)
    (m : OracleTM2) (p : Polynomial ℕ) :
    Program (List Bool × List (List F.K)) ℕ
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      natBitEncoding :=
  (m.replayRecoverNaturalProgram p).comp
    (ghReplayRawHistoryPairProgram F)

/-- Running `ghReplayRecoveryProgram` on `(input, batches)` returns `(m.replayRecoverNaturalProgram
    p).run (input, (ghFieldHistoryToRawFlat F).run batches)`. -/
@[simp] theorem ghReplayRecoveryProgram_run
    (F : ExactFieldPresentation)
    (m : OracleTM2) (p : Polynomial ℕ)
    (input : List Bool) (batches : List (List F.K)) :
    (ghReplayRecoveryProgram F m p).run
      (input, batches) =
      (m.replayRecoverNaturalProgram p).run
        (input, (ghFieldHistoryToRawFlat F).run batches) := by
  rw [ghReplayRecoveryProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [ghReplayRawHistoryPairProgram_run]

/-- Complete charged runs give the exact source count whenever the typed
answer history serializes to their actual oracle-answer list. -/
theorem ghReplayRecoveryProgram_run_of_chargedRun
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (oracle : Bits → Bits)
    (input : Bits) (count : ℕ)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (batches : List (List P.field.K))
    (h : m.Run oracle (m.initial input)
      (m.final (BitEncoding.nat.encode count))
      steps cost transcript)
    (hbudget : cost ≤ p.eval input.length)
    (hanswers : (ghFieldHistoryToRawFlat P.field).run batches =
      transcript.map Prod.snd) :
    (ghReplayRecoveryProgram P.field m p).run
      (input, batches) = count := by
  rw [ghReplayRecoveryProgram_run, hanswers]
  exact OracleTM2.Run.replayRecoverNaturalProgram_run_of_chargedRun
    p input count steps cost transcript h hbudget

end SymPlGH.GHStatement
