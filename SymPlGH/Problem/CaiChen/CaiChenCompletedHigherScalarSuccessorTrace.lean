module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherScalarSuccessorProgram
public import SymPlGH.Encoding.Table
/-!
# Costed intermediate words of a stateful scalar successor

The trace exposes the normalized packet, its zero-or-one pivot
requests, the returned scalar answers, and the final field value.
Each component is computed from the same encoded completed higher
state and query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The encoded words handled by the successor at one completed
higher split. -/
abbrev CompletedHigherScalarSuccessorTrace
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  Option (Fin d × List P.K) ×
    (List (CompletedHigherRowContext P L scalar × Fin d) ×
      (List P.K × P.K))

/-- Bit encoding of the packet, request list, answer list, and
returned field value. -/
noncomputable def completedHigherScalarSuccessorTraceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    BitEncoding (CompletedHigherScalarSuccessorTrace P L scalar) :=
  prodBitEncoding
    (optionBitEncoding
      (prodBitEncoding (finBitEncoding d)
        (listBitEncoding P.bitEncoding)))
    (prodBitEncoding
      (listBitEncoding
        (prodBitEncoding
          (completedHigherRowContextEncoding P L scalar)
          (finBitEncoding d)))
      (prodBitEncoding
        (listBitEncoding P.bitEncoding) P.bitEncoding))

/-- Compute and expose all intermediate words of the one-query
successor from its encoded higher state. -/
noncomputable def completedHigherScalarSuccessorTraceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (SplitLocalClassRetained P L scalar ×
        (List (Fin d) × Fin d))
      (CompletedHigherScalarSuccessorTrace P L scalar)
      (prodBitEncoding
        (splitLocalClassRetainedEncoding P L scalar)
        (prodBitEncoding
          (listBitEncoding (finBitEncoding d))
          (finBitEncoding d)))
      (completedHigherScalarSuccessorTraceEncoding P L scalar) := by
  let higher := completedHigherSuccessorRowContextProgram P L scalar
  let packet := higherClassPacketFromCompletedSourceProgram
    P L scalar fallback operation reset
  let packetAt := packet.comp higher
  let queries := completedHigherPivotQueriesProgram
    P L scalar fallback packet
  let queriesAt := queries.comp higher
  let answers := mapFramedList
    (completedHigherPivotScalarProgram P L scalar)
  let answersAt := answers.comp queriesAt
  let result := completedHigherScalarSuccessorProgram
    P L scalar fallback operation reset
  exact packetAt.fanout
    (queriesAt.fanout (answersAt.fanout result))

/-- The successor trace program returns, for the context extended by `colour`, its class packet,
    its pivot queries, their scalar answers and the successor result. -/
@[simp] theorem completedHigherScalarSuccessorTraceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar)
    (pre : List (Fin d)) (colour : Fin d) :
    (completedHigherScalarSuccessorTraceProgram P L scalar
      fallback operation reset).run
        (retained, (pre, colour)) =
      let context : CompletedHigherRowContext P L scalar :=
        (retained, pre ++ [colour])
      let packet :=
        (higherClassPacketFromCompletedSourceProgram
          P L scalar fallback operation reset).run context
      let queries :=
        (completedHigherPivotQueriesProgram P L scalar fallback
          (higherClassPacketFromCompletedSourceProgram
            P L scalar fallback operation reset)).run context
      let answers := queries.map
        (completedHigherPivotScalarProgram P L scalar).run
      let result :=
        (completedHigherScalarSuccessorProgram P L scalar
          fallback operation reset).run
            (retained, (pre, colour))
      (packet, (queries, (answers, result))) := by
  rfl

end SymPlGH.Problem.CaiChen
