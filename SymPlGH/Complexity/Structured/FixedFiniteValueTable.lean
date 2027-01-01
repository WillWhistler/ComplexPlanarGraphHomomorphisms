module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed lookup in a fixed finite value table

The table and its field values are fixed when the program is constructed.
The input pays only for a key. The standard TM2 searches the canonical
encoded keys and selects the corresponding encoded value. A missing key
returns an explicit default.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Compile a fixed finite map as a first-index search followed by a
framed-list selection. Repeated keys are harmless because their values
are obtained from one function. -/
noncomputable def fixedFiniteValueTableProgram
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (keys : List Key) (value : Key → Value) (default : Value) :
    Program Key Value keyEncoding valueEncoding := by
  let index : Program Key ℕ keyEncoding natBitEncoding :=
    (firstIndexFramedList keyEncoding).comp
      ((Program.identity keyEncoding).fanout
        (constant keyEncoding (listBitEncoding keyEncoding) keys))
  let values : Program Key (List Value) keyEncoding
      (listBitEncoding valueEncoding) :=
    constant keyEncoding (listBitEncoding valueEncoding)
      (keys.map value)
  exact (selectFramedListGetD valueEncoding default).comp
    (index.fanout values)

/-- The table program returns the value of the first matching key, or the default if the key is
    absent. -/
@[simp] theorem fixedFiniteValueTableProgram_run
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (keys : List Key) (value : Key → Value) (default : Value)
    (key : Key) :
    (fixedFiniteValueTableProgram keyEncoding valueEncoding
      keys value default).run key =
      (keys.map value)[keys.idxOf key]?.getD default := by
  simp [fixedFiniteValueTableProgram]

/-- Every key represented in the fixed table returns its prescribed
value, even if it occurs more than once. -/
theorem fixedFiniteValueTableProgram_mem
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (keys : List Key) (value : Key → Value) (default : Value)
    (key : Key) (hmem : key ∈ keys) :
    (fixedFiniteValueTableProgram keyEncoding valueEncoding
      keys value default).run key = value key := by
  have hindex : keys.idxOf key < keys.length :=
    List.idxOf_lt_length_iff.mpr hmem
  rw [fixedFiniteValueTableProgram_run]
  simp [hindex, List.getElem_idxOf hindex]

end SymPlGH.Complexity.Structured
