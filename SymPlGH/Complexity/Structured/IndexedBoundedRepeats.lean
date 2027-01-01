module

public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Indexed, input-paid repetitions

An input row stores binary counts. A separate unary bound pays for the
number of copies. The indexed row machine supplies each zero-based
position to a fixed lookup program, repeats that value by the capped
count, and flattens the rows. Every constituent is a proved standard
polynomial-time TM2 program.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Expand an indexed count row using a fixed lookup machine and an
input-paid unary cap. -/
noncomputable def indexedBoundedRepeats
    {α : Type} (encoding : BitEncoding α)
    (lookup : Program ℕ α natBitEncoding encoding) :
    Program (List ℕ × ℕ) (List α)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (listBitEncoding encoding) := by
  let N := natBitEncoding
  let U := unaryNatBitEncoding
  let pairN := prodBitEncoding N N
  let E := prodBitEncoding U pairN
  let bound : Program (ℕ × (ℕ × ℕ)) ℕ E U :=
    projectFirst U pairN
  let indexCount : Program (ℕ × (ℕ × ℕ))
      (ℕ × ℕ) E pairN := projectSecond U pairN
  let index : Program (ℕ × (ℕ × ℕ)) ℕ E N :=
    (projectFirst N N).comp indexCount
  let count : Program (ℕ × (ℕ × ℕ)) ℕ E N :=
    (projectSecond N N).comp indexCount
  let client := (boundedReplicateValue encoding).comp
    ((lookup.comp index).fanout (count.fanout bound))
  let indexed :=
    (enumerateFramedList N).mapFirst U
  let outerInput :=
    (swapProduct (listBitEncoding pairN) U).comp indexed
  exact (flattenFramedList encoding).comp
    ((retainedWordRow client).comp outerInput)

/-- The program repeats the lookup value of each position as many times as its count, capped by the
    bound, and concatenates. -/
@[simp] theorem indexedBoundedRepeats_run
    {α : Type} (encoding : BitEncoding α)
    (lookup : Program ℕ α natBitEncoding encoding)
    (counts : List ℕ) (bound : ℕ) :
    (indexedBoundedRepeats encoding lookup).run
        (counts, bound) =
      (counts.mapIdx fun index count =>
        List.replicate (min count bound) (lookup.run index)).flatten := by
  simp [indexedBoundedRepeats, List.mapIdx_eq_ofFn,
    Function.comp_def]

end SymPlGH.Complexity.Structured
