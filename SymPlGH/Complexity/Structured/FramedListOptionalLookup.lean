module

public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant

/-!
# Optional first-occurrence lookup across parallel framed lists

The first-index program and optional list selector are composed without
choosing a default value. This is needed for total lookups into a
possibly empty fixed sort family.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Select the value at the first key index. For parallel lists of
equal length this is an optional first-occurrence lookup. If a malformed
value list is longer than its key list, an absent key can select the
extra value at index `keys.length`; use `firstOptionalValueForExistingKey`
when absent keys must always return `none`. -/
noncomputable def firstOptionalValueForKey
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value) :
    Program
      (Key × (List Key × List Value)) (Option Value)
      (prodBitEncoding keyEncoding
        (prodBitEncoding
          (listBitEncoding keyEncoding)
          (listBitEncoding valueEncoding)))
      (optionBitEncoding valueEncoding) := by
  let keysEncoding := listBitEncoding keyEncoding
  let valuesEncoding := listBitEncoding valueEncoding
  let rowsEncoding := prodBitEncoding keysEncoding valuesEncoding
  let inputEncoding := prodBitEncoding keyEncoding rowsEncoding
  let target :
      Program (Key × (List Key × List Value)) Key
        inputEncoding keyEncoding :=
    projectFirst keyEncoding rowsEncoding
  let keys :
      Program (Key × (List Key × List Value)) (List Key)
        inputEncoding keysEncoding :=
    (projectFirst keysEncoding valuesEncoding).comp
      (projectSecond keyEncoding rowsEncoding)
  let values :
      Program (Key × (List Key × List Value)) (List Value)
        inputEncoding valuesEncoding :=
    (projectSecond keysEncoding valuesEncoding).comp
      (projectSecond keyEncoding rowsEncoding)
  let index :
      Program (Key × (List Key × List Value)) ℕ
        inputEncoding natBitEncoding :=
    (firstIndexFramedList keyEncoding).comp
      (target.fanout keys)
  exact
    ((selectOptionalFramedList valueEncoding).comp
      (index.fanout values)).transport
        (fun input => input.2.2[input.2.1.idxOf input.1]?)
        (fun input => by
          rcases input with ⟨key, keys, values⟩
          rfl)

/-- The program returns the value, if any, at the position of the first occurrence of the key. -/
@[simp] theorem firstOptionalValueForKey_run
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (key : Key) (keys : List Key) (values : List Value) :
    (firstOptionalValueForKey keyEncoding valueEncoding).run
      (key, (keys, values)) =
        values[keys.idxOf key]? := rfl

/-- A total first-occurrence lookup, including malformed parallel lists:
an absent key always returns `none`. Both the index and key-list length
are computed from their physical frames. -/
noncomputable def firstOptionalValueForExistingKey
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value) :
    Program
      (Key × (List Key × List Value)) (Option Value)
      (prodBitEncoding keyEncoding
        (prodBitEncoding
          (listBitEncoding keyEncoding)
          (listBitEncoding valueEncoding)))
      (optionBitEncoding valueEncoding) := by
  let keysEncoding := listBitEncoding keyEncoding
  let valuesEncoding := listBitEncoding valueEncoding
  let rowsEncoding := prodBitEncoding keysEncoding valuesEncoding
  let inputEncoding := prodBitEncoding keyEncoding rowsEncoding
  let target : Program (Key × (List Key × List Value)) Key
      inputEncoding keyEncoding :=
    projectFirst keyEncoding rowsEncoding
  let rows : Program (Key × (List Key × List Value))
      (List Key × List Value) inputEncoding rowsEncoding :=
    projectSecond keyEncoding rowsEncoding
  let keys : Program (Key × (List Key × List Value)) (List Key)
      inputEncoding keysEncoding :=
    (projectFirst keysEncoding valuesEncoding).comp rows
  let index : Program (Key × (List Key × List Value)) ℕ
      inputEncoding natBitEncoding :=
    (firstIndexFramedList keyEncoding).comp (target.fanout keys)
  let keyLength : Program (Key × (List Key × List Value)) ℕ
      inputEncoding natBitEncoding :=
    (lengthFramedList keyEncoding).comp keys
  let present : Program (Key × (List Key × List Value)) Bool
      inputEncoding boolBitEncoding :=
    lessThan.comp (index.fanout keyLength)
  let value := firstOptionalValueForKey keyEncoding valueEncoding
  let absent : Program (Key × (List Key × List Value))
      (Option Value) inputEncoding (optionBitEncoding valueEncoding) :=
    constant inputEncoding (optionBitEncoding valueEncoding) none
  exact (selectByBool (optionBitEncoding valueEncoding)).comp
    (present.fanout (value.fanout absent))

/-- The program returns the value at the first occurrence of the key when the key occurs, and
    `none` otherwise. -/
@[simp] theorem firstOptionalValueForExistingKey_run
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (key : Key) (keys : List Key) (values : List Value) :
    (firstOptionalValueForExistingKey keyEncoding valueEncoding).run
      (key, (keys, values)) =
        if keys.idxOf key < keys.length then
          values[keys.idxOf key]?
        else none := by
  simp [firstOptionalValueForExistingKey]

/-- The existing-key lookup returns `none` for a key that does not occur. -/
theorem firstOptionalValueForExistingKey_none_of_not_mem
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (key : Key) (keys : List Key) (values : List Value)
    (hmissing : key ∉ keys) :
    (firstOptionalValueForExistingKey keyEncoding valueEncoding).run
      (key, (keys, values)) = none := by
  rw [firstOptionalValueForExistingKey_run,
    List.idxOf_eq_length_iff.mpr hmissing]
  simp

end SymPlGH.Complexity.Structured
