module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherPivotScalarProgram
public import SymPlGH.Problem.CaiChen.CaiChenPositiveMarginalOracleStep

/-!
# Zero-or-one pivot requests on completed higher state

A normalized packet prints no scalar request for a zero row and one
request for a present row. The recovery program multiplies the
selected answer by the packet vector sum. Both programs retain the
complete higher physical state in their encoded context.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable abbrev CompletedPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  optionBitEncoding
    (prodBitEncoding (finBitEncoding d)
      (listBitEncoding P.bitEncoding))

/-- Print the pivot request only when the completed higher row has
a present normalized packet. -/
noncomputable def completedHigherPivotQueriesProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (packet : Program (CompletedHigherRowContext P L scalar)
      (Option (Fin d × List P.K))
      (completedHigherRowContextEncoding P L scalar)
      (CompletedPacketEncoding P)) :
    Program (CompletedHigherRowContext P L scalar)
      (List (CompletedHigherRowContext P L scalar × Fin d))
      (completedHigherRowContextEncoding P L scalar)
      (listBitEncoding
        (prodBitEncoding
          (completedHigherRowContextEncoding P L scalar)
          (finBitEncoding d))) := by
  let E := completedHigherRowContextEncoding P L scalar
  let D := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding D V
  let Query := prodBitEncoding E D
  let Queries := listBitEncoding Query
  let filled := (optionGetD Pair (default, [])).comp packet
  let pivot := (projectFirst D V).comp filled
  let query := (Program.identity E).fanout pivot
  let present := (singletonFramedList Query).comp query
  let absent : Program _ (List _) E Queries :=
    constant E Queries []
  exact (selectByBool Queries).comp
    (((optionIsSome Pair).comp packet).fanout
      (present.fanout absent))

/-- The higher pivot queries program writes the pivot queries. -/
@[simp] theorem completedHigherPivotQueriesProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (packet : Program (CompletedHigherRowContext P L scalar)
      (Option (Fin d × List P.K))
      (completedHigherRowContextEncoding P L scalar)
      (CompletedPacketEncoding P))
    (context : CompletedHigherRowContext P L scalar) :
    (completedHigherPivotQueriesProgram P L scalar
      default packet).run context =
      match packet.run context with
      | none => []
      | some (pivot, _) => [(context, pivot)] := by
  cases h : packet.run context with
  | none => simp [completedHigherPivotQueriesProgram, h]
  | some value =>
      rcases value with ⟨pivot, vector⟩
      simp [completedHigherPivotQueriesProgram, h]

/-- Recover the successor scalar from the optional higher pivot
answer. -/
noncomputable def completedHigherPivotRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (packet : Program (CompletedHigherRowContext P L scalar)
      (Option (Fin d × List P.K))
      (completedHigherRowContextEncoding P L scalar)
      (CompletedPacketEncoding P)) :
    Program (CompletedHigherRowContext P L scalar × List P.K)
      P.K
      (prodBitEncoding
        (completedHigherRowContextEncoding P L scalar)
        (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let E := completedHigherRowContextEncoding P L scalar
  let V := listBitEncoding P.bitEncoding
  let D := finBitEncoding d
  let Pair := prodBitEncoding D V
  let Input := prodBitEncoding E V
  let context := projectFirst E V
  let answers := projectSecond E V
  let row := ((optionGetD Pair (default, [])).comp packet).comp
    context
  let vector := (projectSecond D V).comp row
  let vectorSum := P.fieldListSum.comp vector
  let zeroIndex : Program _ ℕ Input natBitEncoding :=
    constant Input natBitEncoding 0
  let firstAnswer :=
    (selectFramedListGetD P.bitEncoding 0).comp
      (zeroIndex.fanout answers)
  exact P.multiplicationProgram.comp
    (firstAnswer.fanout vectorSum)

/-- The higher pivot recovery program multiplies the first answer, or zero if there is none, by the
    sum of the vector of the packet. -/
@[simp] theorem completedHigherPivotRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (packet : Program (CompletedHigherRowContext P L scalar)
      (Option (Fin d × List P.K))
      (completedHigherRowContextEncoding P L scalar)
      (CompletedPacketEncoding P))
    (context : CompletedHigherRowContext P L scalar)
    (answers : List P.K) :
    (completedHigherPivotRecoveryProgram P L scalar
      default packet).run (context, answers) =
      answers[0]?.getD 0 *
        ((packet.run context).getD (default, [])).2.sum := by
  rfl

end SymPlGH.Problem.CaiChen
