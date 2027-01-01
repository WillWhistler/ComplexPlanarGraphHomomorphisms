module

public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Repeating a framed list with an input-paid count

Every output copy consumes one physical unit marker. The retained-word
row host reads the source list once, returns one copy for each marker,
and the costed flatten host concatenates the copies. This gives a
standard polynomial-time bit machine for list repetition when the
repetition count is represented in unary.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Repeat a framed list once per supplied unit marker. -/
noncomputable def repeatFramedListByMarkers
    {α : Type} (encoding : BitEncoding α) :
    Program (List α × List Unit) (List α)
      (prodBitEncoding
        (listBitEncoding encoding) (listBitEncoding unitBitEncoding))
      (listBitEncoding encoding) :=
  (flattenFramedList encoding).comp
    (retainedWordRow
      (projectFirst (listBitEncoding encoding) unitBitEncoding))

/-- The program concatenates one copy of the list for each marker. -/
@[simp] theorem repeatFramedListByMarkers_run
    {α : Type} (encoding : BitEncoding α)
    (values : List α) (markers : List Unit) :
    (repeatFramedListByMarkers encoding).run (values, markers) =
      (List.replicate markers.length values).flatten := by
  simp [repeatFramedListByMarkers]

/-- The unary representation of the count is literally a framed list
of unit markers, so it feeds the marker-driven repetition program. -/
noncomputable def repeatFramedListByUnary
    {α : Type} (encoding : BitEncoding α) :
    Program (List α × ℕ) (List α)
      (prodBitEncoding (listBitEncoding encoding) unaryNatBitEncoding)
      (listBitEncoding encoding) :=
  (repeatFramedListByMarkers encoding).comp
    ((Program.identity (listBitEncoding encoding)).parallel unaryMarkers)

/-- The program concatenates `k` copies of the list. -/
@[simp] theorem repeatFramedListByUnary_run
    {α : Type} (encoding : BitEncoding α)
    (values : List α) (k : ℕ) :
    (repeatFramedListByUnary encoding).run (values, k) =
      (List.replicate k values).flatten := by
  simp [repeatFramedListByUnary, unaryMarkers]

/-- Emit `min count bound` copies of one value. The binary count is
capped by a separate unary bound that physically pays for the output. -/
noncomputable def boundedReplicateValue
    {α : Type} (encoding : BitEncoding α) :
    Program (α × (ℕ × ℕ)) (List α)
      (prodBitEncoding encoding
        (prodBitEncoding natBitEncoding unaryNatBitEncoding))
      (listBitEncoding encoding) := by
  let N := prodBitEncoding natBitEncoding unaryNatBitEncoding
  let E := prodBitEncoding encoding N
  let value : Program (α × (ℕ × ℕ)) α E encoding :=
    projectFirst encoding N
  let count : Program (α × (ℕ × ℕ)) ℕ E unaryNatBitEncoding :=
    boundedBinaryToUnary.comp (projectSecond encoding N)
  let markers := unaryMarkers.comp count
  exact (retainedWordRow
    (projectFirst encoding unitBitEncoding)).comp
      (value.fanout markers)

/-- The program repeats the value as many times as the minimum of the count and the bound. -/
@[simp] theorem boundedReplicateValue_run
    {α : Type} (encoding : BitEncoding α)
    (value : α) (count bound : ℕ) :
    (boundedReplicateValue encoding).run
        (value, (count, bound)) =
      List.replicate (min count bound) value := by
  simp [boundedReplicateValue, unaryMarkers]

end SymPlGH.Complexity.Structured
