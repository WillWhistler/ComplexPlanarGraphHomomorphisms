module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Exact lookup of a tag in a fixed field-value table

The values to compare and the possible output tags are fixed when this
program is constructed. The first-index machine compares their canonical
encoded words, and the framed selector reads the tag at that index. If
the value is absent, it returns the supplied default tag.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A standard polynomial-time program selecting the first tag whose
fixed value equals the encoded input. -/
noncomputable def exactFiniteTagLookupProgram
    {Value Tag : Type}
    [BEq Value] [LawfulBEq Value]
    (valueEncoding : BitEncoding Value)
    (tagEncoding : BitEncoding Tag)
    (tags : List Tag) (valueOf : Tag → Value)
    (default : Tag) :
    Program Value Tag valueEncoding tagEncoding := by
  let values : List Value := tags.map valueOf
  let index : Program Value ℕ valueEncoding natBitEncoding :=
    (firstIndexFramedList valueEncoding).comp
      ((Program.identity valueEncoding).fanout
        (constant valueEncoding
          (listBitEncoding valueEncoding) values))
  let listedTags : Program Value (List Tag) valueEncoding
      (listBitEncoding tagEncoding) :=
    constant valueEncoding (listBitEncoding tagEncoding) tags
  exact (selectFramedListGetD tagEncoding default).comp
    (index.fanout listedTags)

/-- The lookup program returns the first tag whose value equals the input, or the default tag if
    there is none. -/
@[simp] theorem exactFiniteTagLookupProgram_run
    {Value Tag : Type}
    [BEq Value] [LawfulBEq Value]
    (valueEncoding : BitEncoding Value)
    (tagEncoding : BitEncoding Tag)
    (tags : List Tag) (valueOf : Tag → Value)
    (default : Tag) (value : Value) :
    (exactFiniteTagLookupProgram valueEncoding tagEncoding
      tags valueOf default).run value =
      tags[(tags.map valueOf).idxOf value]?.getD default :=
  rfl

/-- Whenever the input occurs in the fixed value table, the selected
tag denotes exactly that value. Duplicate values are harmless. -/
theorem exactFiniteTagLookupProgram_value
    {Value Tag : Type}
    [BEq Value] [LawfulBEq Value]
    (valueEncoding : BitEncoding Value)
    (tagEncoding : BitEncoding Tag)
    (tags : List Tag) (valueOf : Tag → Value)
    (default : Tag) (value : Value)
    (hmem : value ∈ tags.map valueOf) :
    valueOf ((exactFiniteTagLookupProgram valueEncoding tagEncoding
      tags valueOf default).run value) = value := by
  let index := (tags.map valueOf).idxOf value
  have hindex : index < tags.length := by
    simpa [index] using (List.idxOf_lt_length_iff.mpr hmem)
  have hlookup : tags[index]?.getD default = tags[index] := by
    simp [hindex]
  have hindexMap : index < (tags.map valueOf).length := by
    simpa using hindex
  have hvalue : (tags.map valueOf)[index] = value := by
    exact List.getElem_idxOf hindexMap
  simpa only [exactFiniteTagLookupProgram_run, index,
    hlookup, List.getElem_map] using hvalue

end SymPlGH.Complexity.Structured
