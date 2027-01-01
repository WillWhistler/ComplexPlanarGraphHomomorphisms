module

public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedPacket
public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherPivotQueries

/-!
# Zero-or-one pivot request from an indexed completed packet

The query carries the complete encoded packet stack and selected
index. An absent packet generates no scalar request. A present packet
generates exactly one request and records its normalized vector for
the recovery multiplication.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print at most one higher-coordinate request from the selected
physical packet. -/
noncomputable def stackIndexedPivotQueriesProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (packet : Program (StackIndexedPacketRowContext P L)
      (Option (Fin d × List P.K))
      (stackIndexedPacketRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding)))) :
    Program (StackIndexedPacketRowContext P L)
      (List (StackIndexedPacketRowContext P L × Fin d))
      (stackIndexedPacketRowContextEncoding P L)
      (listBitEncoding
        (prodBitEncoding
          (stackIndexedPacketRowContextEncoding P L)
          (finBitEncoding d))) := by
  let E := stackIndexedPacketRowContextEncoding P L
  let D := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding D V
  let Query := prodBitEncoding E D
  let Queries := listBitEncoding Query
  let filled := (optionGetD Pair (fallback, [])).comp packet
  let pivot := (projectFirst D V).comp filled
  let query := (Program.identity E).fanout pivot
  let present := (singletonFramedList Query).comp query
  let absent : Program _ (List _) E Queries :=
    constant E Queries []
  exact (selectByBool Queries).comp
    (((optionIsSome Pair).comp packet).fanout
      (present.fanout absent))

/-- The stack-indexed pivot queries program writes the pivot queries. -/
@[simp] theorem stackIndexedPivotQueriesProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (packet : Program (StackIndexedPacketRowContext P L)
      (Option (Fin d × List P.K))
      (stackIndexedPacketRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))))
    (context : StackIndexedPacketRowContext P L) :
    (stackIndexedPivotQueriesProgram P L fallback packet).run
      context =
        match packet.run context with
        | none => []
        | some (pivot, _) => [(context, pivot)] := by
  cases h : packet.run context with
  | none => simp [stackIndexedPivotQueriesProgram, h]
  | some value =>
      rcases value with ⟨pivot, vector⟩
      simp [stackIndexedPivotQueriesProgram, h]

/-- Multiply the first higher-coordinate answer by the sum of the
normalized row vector. The empty packet has zero vector sum. -/
noncomputable def stackIndexedPivotRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (packet : Program (StackIndexedPacketRowContext P L)
      (Option (Fin d × List P.K))
      (stackIndexedPacketRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding)))) :
    Program (StackIndexedPacketRowContext P L × List P.K)
      P.K
      (prodBitEncoding
        (stackIndexedPacketRowContextEncoding P L)
        (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let E := stackIndexedPacketRowContextEncoding P L
  let V := listBitEncoding P.bitEncoding
  let D := finBitEncoding d
  let Pair := prodBitEncoding D V
  let Input := prodBitEncoding E V
  let context := projectFirst E V
  let answers := projectSecond E V
  let row := ((optionGetD Pair (fallback, [])).comp packet).comp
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

/-- The stack-indexed recovery program recovers the values from the answers. -/
@[simp] theorem stackIndexedPivotRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (packet : Program (StackIndexedPacketRowContext P L)
      (Option (Fin d × List P.K))
      (stackIndexedPacketRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))))
    (context : StackIndexedPacketRowContext P L)
    (answers : List P.K) :
    (stackIndexedPivotRecoveryProgram P L fallback packet).run
      (context, answers) =
        answers[0]?.getD 0 *
          ((packet.run context).getD (fallback, [])).2.sum := by
  rfl

end SymPlGH.Problem.CaiChen
