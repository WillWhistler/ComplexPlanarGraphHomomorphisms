module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherPivotQueries
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Scalar successor with an encoded completed higher split

The machine extends the query prefix by one colour, obtains the
already completed higher row packet, answers zero or one pivot
request at that higher split, and multiplies by the normalized row
sum. The completed source, frame, and cache remain in its input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Move a successor-coordinate query to its higher row prefix while
retaining the full encoded completed source. -/
noncomputable def completedHigherSuccessorRowContextProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      (SplitLocalClassRetained P L scalar ×
        (List (Fin d) × Fin d))
      (CompletedHigherRowContext P L scalar)
      (prodBitEncoding
        (splitLocalClassRetainedEncoding P L scalar)
        (prodBitEncoding
          (listBitEncoding (finBitEncoding d))
          (finBitEncoding d)))
      (completedHigherRowContextEncoding P L scalar) := by
  let R := splitLocalClassRetainedEncoding P L scalar
  let D := finBitEncoding d
  let A := listBitEncoding D
  let Tail := prodBitEncoding A D
  let In := prodBitEncoding R Tail
  let retained : Program _ _ In R := projectFirst R Tail
  let query : Program _ _ In Tail := projectSecond R Tail
  let pre : Program _ _ In A :=
    (projectFirst A D).comp query
  let colour : Program _ _ In D :=
    (projectSecond A D).comp query
  let last : Program _ _ In A :=
    (singletonFramedList D).comp colour
  let extended : Program _ _ In A :=
    (appendFramedList D).comp (pre.fanout last)
  exact retained.fanout extended

/-- The successor row context program pairs the retained data with the prefix extended by `colour`. -/
@[simp] theorem completedHigherSuccessorRowContextProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (retained : SplitLocalClassRetained P L scalar)
    (pre : List (Fin d)) (colour : Fin d) :
    (completedHigherSuccessorRowContextProgram P L scalar).run
      (retained, (pre, colour)) =
        (retained, pre ++ [colour]) := by
  rfl

/-- Evaluate one successor coordinate from the completed higher
split. An absent packet makes no scalar request; a present packet
makes exactly one. -/
noncomputable def completedHigherScalarSuccessorProgram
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
        (List (Fin d) × Fin d)) P.K
      (prodBitEncoding
        (splitLocalClassRetainedEncoding P L scalar)
        (prodBitEncoding
          (listBitEncoding (finBitEncoding d))
          (finBitEncoding d))) P.bitEncoding := by
  let higher :=
    completedHigherSuccessorRowContextProgram P L scalar
  let packet := higherClassPacketFromCompletedSourceProgram
    P L scalar fallback operation reset
  let queries := completedHigherPivotQueriesProgram
    P L scalar fallback packet
  let answers := mapFramedList
    (completedHigherPivotScalarProgram P L scalar)
  let recovery := completedHigherPivotRecoveryProgram
    P L scalar fallback packet
  exact recovery.comp
    (higher.fanout ((answers.comp queries).comp higher))

/-- The higher scalar successor program computes the successor. -/
@[simp] theorem completedHigherScalarSuccessorProgram_run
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
    (completedHigherScalarSuccessorProgram P L scalar
      fallback operation reset).run
        (retained, (pre, colour)) =
      let context : CompletedHigherRowContext P L scalar :=
        (retained, pre ++ [colour])
      (completedHigherPivotRecoveryProgram P L scalar
        fallback (higherClassPacketFromCompletedSourceProgram
          P L scalar fallback operation reset)).run
        (context,
          ((completedHigherPivotQueriesProgram P L scalar
            fallback (higherClassPacketFromCompletedSourceProgram
              P L scalar fallback operation reset)).run
                context).map
                  (completedHigherPivotScalarProgram
                    P L scalar).run) := by
  rfl

end SymPlGH.Problem.CaiChen
