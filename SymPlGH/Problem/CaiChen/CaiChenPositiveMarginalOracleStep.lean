module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPositiveMarginalStep
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# One-query form of a positive Cai–Chen marginal step

A costed normalized-row packet determines either an empty query list
or one pivot-coordinate query. A separate costed recovery map combines
that answer with the normalized row sum. Exactness uses the supplied
`ExactRows` row equations. The packet program is an explicit input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped BigOperators

noncomputable abbrev RowPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  optionBitEncoding
    (prodBitEncoding (finBitEncoding d)
      (listBitEncoding P.bitEncoding))

/-- Print zero lower scalar queries for an absent row packet and one
pivot query for a present packet. The entire source context is retained
in the latter query. -/
noncomputable def positiveMarginalPivotQueriesProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P)) :
    Program (OriginalMarginalRowContext P L)
      (List (OriginalMarginalRowContext P L × Fin d))
      (originalMarginalRowContextEncoding P L)
      (listBitEncoding
        (prodBitEncoding
          (originalMarginalRowContextEncoding P L)
          (finBitEncoding d))) := by
  let E := originalMarginalRowContextEncoding P L
  let D := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding D V
  let Query := prodBitEncoding E D
  let Queries := listBitEncoding Query
  let filled := (optionGetD Pair (default, [])).comp packet
  let pivot := (projectFirst D V).comp filled
  let query := (Program.identity E).fanout pivot
  let present := (singletonFramedList Query).comp query
  let absent : Program _ (List _ ) E Queries := constant E Queries []
  exact (selectByBool Queries).comp
    (((optionIsSome Pair).comp packet).fanout
      (present.fanout absent))

/-- The pivot queries program lists the pivot query of the packet. -/
@[simp] theorem positiveMarginalPivotQueriesProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P))
    (context : OriginalMarginalRowContext P L) :
    (positiveMarginalPivotQueriesProgram P L default packet).run
      context =
        match packet.run context with
        | none => []
        | some (pivot, _) => [(context, pivot)] := by
  cases h : packet.run context with
  | none => simp [positiveMarginalPivotQueriesProgram, h]
  | some value =>
      rcases value with ⟨pivot, vector⟩
      simp [positiveMarginalPivotQueriesProgram, h]

/-- Recover the upper marginal from the optional lower answer. The
empty packet has an empty vector and hence recovers zero for every
answer transcript. -/
noncomputable def positiveMarginalPivotRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P)) :
    Program (OriginalMarginalRowContext P L × List P.K) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let E := originalMarginalRowContextEncoding P L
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

/-- The pivot recovery program multiplies the first answer, or zero if there is none, by the sum of
    the vector of the packet. -/
@[simp] theorem positiveMarginalPivotRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P))
    (context : OriginalMarginalRowContext P L)
    (answers : List P.K) :
    (positiveMarginalPivotRecoveryProgram P L default packet).run
      (context, answers) =
        answers[0]?.getD 0 *
          ((packet.run context).getD (default, [])).2.sum := by
  rfl

/-- Translate a current-marginal suffix count into the suffix count
of a row coordinate. For an upper marginal with `k+1` variables
remaining, each child row coordinate has `k` variables remaining. -/
noncomputable def positiveMarginalRowContextPredProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (OriginalMarginalRowContext P L)
      (OriginalMarginalRowContext P L)
      (originalMarginalRowContextEncoding P L)
      (originalMarginalRowContextEncoding P L) := by
  let N := natBitEncoding
  let C := checkedRawCSPBitEncoding L
  let V := listBitEncoding (finBitEncoding d)
  let predecessor : Program ℕ ℕ N N :=
    subtractSucc.comp
      ((Program.identity N).fanout (constant N N 0))
  let base := predecessor.mapSecond C
  exact base.mapFirst V

/-- The predecessor context lowers the level by one. -/
@[simp] theorem positiveMarginalRowContextPredProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (context : OriginalMarginalRowContext P L) :
    (positiveMarginalRowContextPredProgram P L).run context =
      ((context.1.1, context.1.2 - 1), context.2) := by
  rcases context with ⟨⟨input, suffix⟩, pre⟩
  simp [positiveMarginalRowContextPredProgram]

/-- A packet whose suffix field counts variables after the row
coordinate can be used by the one-step interface whose suffix field
counts all variables after the current prefix. -/
noncomputable def positiveMarginalShiftedPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P)) :
    Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P) :=
  packet.comp (positiveMarginalRowContextPredProgram P L)

/-- The shifted packet runs the packet one level lower. -/
@[simp] theorem positiveMarginalShiftedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (RowPacketEncoding P))
    (input : CheckedRawCSP L)
    (k : ℕ) (pre : List (Fin d)) :
    (positiveMarginalShiftedPacketProgram P L packet).run
      ((input, k + 1), pre) =
        packet.run ((input, k), pre) := by
  simp [positiveMarginalShiftedPacketProgram]

end SymPlGH.Problem.CaiChen
