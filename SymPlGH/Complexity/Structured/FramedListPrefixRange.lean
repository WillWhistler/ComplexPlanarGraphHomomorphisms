module

public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# An input-paid prefix of consecutive indices

A binary natural alone cannot pay for a list of that many indices. Here the
requested prefix is taken from a physically framed list before indexing.
Consequently the output is bounded by the actual input frames, even when a
malformed count claims to be much larger than the list.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Emit `0, ..., min count values.length - 1`, scanning only physical
frames before the generic indexed host assigns positions. -/
noncomputable def framedPrefixRange {α : Type}
    (encoding : BitEncoding α) :
    Program (ℕ × List α) (List ℕ)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
      (projectFirst natBitEncoding encoding)).comp
    ((enumerateFramedList encoding).comp
      (takeFramedList encoding))

/-- The program returns the indices below the minimum of the count and the length of the list. -/
@[simp] theorem framedPrefixRange_run {α : Type}
    (encoding : BitEncoding α)
    (count : ℕ) (values : List α) :
    (framedPrefixRange encoding).run (count, values) =
      List.range (min count values.length) := by
  simp [framedPrefixRange, List.mapIdx_eq_ofFn,
    List.ofFn_eq_map, Function.comp_def,
    List.map_coe_finRange_eq_range]

/-- Append the claimed prefix length itself. For a certified dense input
with `count ≤ values.length`, the result is `List.range (count + 1)`. -/
noncomputable def framedPrefixRangeSucc {α : Type}
    (encoding : BitEncoding α) :
    Program (ℕ × List α) (List ℕ)
      (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding natBitEncoding) := by
  let prefixProgram := framedPrefixRange encoding
  let lastProgram := (singletonFramedList natBitEncoding).comp
    (projectFirst natBitEncoding (listBitEncoding encoding))
  exact (appendFramedList natBitEncoding).comp
    (prefixProgram.fanout lastProgram)

/-- The program returns the indices below the minimum of the count and the list length, followed by
    the count. -/
@[simp] theorem framedPrefixRangeSucc_run {α : Type}
    (encoding : BitEncoding α)
    (count : ℕ) (values : List α) :
    (framedPrefixRangeSucc encoding).run (count, values) =
      List.range (min count values.length) ++ [count] := by
  simp [framedPrefixRangeSucc]

/-- Enumerate every physical list entry and one final index. The length
comes from the frames themselves, with no binary-to-unary expansion. -/
noncomputable def framedRangeSucc {α : Type}
    (encoding : BitEncoding α) :
    Program (List α) (List ℕ)
      (listBitEncoding encoding)
      (listBitEncoding natBitEncoding) :=
  (framedPrefixRangeSucc encoding).comp
    ((lengthFramedList encoding).fanout
      (Program.identity (listBitEncoding encoding)))

/-- The program returns the indices `0, …, n` for a list of length `n`. -/
@[simp] theorem framedRangeSucc_run {α : Type}
    (encoding : BitEncoding α) (values : List α) :
    (framedRangeSucc encoding).run values =
      List.range (values.length + 1) := by
  simp [framedRangeSucc,
    List.range_succ]

end SymPlGH.Complexity.Structured
