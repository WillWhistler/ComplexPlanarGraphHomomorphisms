module

public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid equality of framed list prefixes

The prefix length is an input natural. Both lists are physically scanned
and truncated before the generic canonical-encoding comparison. Thus the
machine's running time is polynomial in the complete source word, even if
the requested prefix length is much larger than either list.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Compare the first `count` entries of two encoded lists. -/
noncomputable def equalFramedPrefixes
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    Program (ℕ × (List α × List α)) Bool
      (prodBitEncoding natBitEncoding
        (prodBitEncoding (listBitEncoding encoding)
          (listBitEncoding encoding))) boolBitEncoding := by
  let L := listBitEncoding encoding
  let P := prodBitEncoding L L
  let I := prodBitEncoding natBitEncoding P
  let count : Program (ℕ × (List α × List α)) ℕ I
      natBitEncoding := projectFirst natBitEncoding P
  let rows : Program (ℕ × (List α × List α))
      (List α × List α) I P := projectSecond natBitEncoding P
  let first : Program (ℕ × (List α × List α)) (List α) I L :=
    (projectFirst L L).comp rows
  let second : Program (ℕ × (List α × List α)) (List α) I L :=
    (projectSecond L L).comp rows
  let left : Program (ℕ × (List α × List α)) (List α) I L :=
    (takeFramedList encoding).comp (count.fanout first)
  let right : Program (ℕ × (List α × List α)) (List α) I L :=
    (takeFramedList encoding).comp (count.fanout second)
  exact (equalFramedLists encoding).comp (left.fanout right)

/-- The program decides whether the two lists have equal prefixes of the given length. -/
@[simp] theorem equalFramedPrefixes_run
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (count : ℕ) (first second : List α) :
    (equalFramedPrefixes encoding).run
      (count, (first, second)) =
        (first.take count == second.take count) := by
  simp [equalFramedPrefixes]

/-- The prefix comparison returns true exactly when the two prefixes of the given length are equal. -/
theorem equalFramedPrefixes_true_iff
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (count : ℕ) (first second : List α) :
    (equalFramedPrefixes encoding).run
      (count, (first, second)) = true ↔
        first.take count = second.take count := by
  simp

/-- On two lists of the declared length, the machine checks exactly the
common-prefix condition used by a witness-table update. -/
theorem equalFramedPrefixes_fin_iff
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (n : ℕ) (first second : List α)
    (hfirst : first.length = n)
    (hsecond : second.length = n)
    (i : Fin n) :
    (equalFramedPrefixes encoding).run
      (i.val, (first, second)) = true ↔
        ∀ j : Fin n, j < i → first[j.val] = second[j.val] := by
  rw [equalFramedPrefixes_true_iff]
  constructor
  · intro h j hj
    have hget := congrArg (fun row : List α => row[j.val]?) h
    have hlt : j.val < i.val := Fin.lt_def.mp hj
    simpa [List.getElem?_take, hlt,
      show j.val < first.length by omega,
      show j.val < second.length by omega] using hget
  · intro h
    apply List.ext_getElem
    · simp [List.length_take, hfirst, hsecond]
    · intro j hjleft hjright
      have hji : j < i.val := by
        simpa [List.length_take, hfirst] using hjleft
      have hjn : j < n := by omega
      have heq := h ⟨j, hjn⟩ (Fin.lt_def.mpr hji)
      simpa [List.getElem_take] using heq

end SymPlGH.Complexity.Structured
