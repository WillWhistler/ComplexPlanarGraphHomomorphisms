module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.FramedListLength

/-!
# Structured framed-list length

Proof-carrying registration of the generic physical framed-list length
scanner.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Return the physical number of entries in a canonically framed semantic
list. -/
noncomputable def lengthFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program (List α) ℕ
      (listBitEncoding encoding)
      natBitEncoding where
  run := TM2FramedListLength.lengthValues
  outputSize :=
    TM2FramedListLength.length_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedListLength.length_polytime encoding

/-- The program returns the length of a list. -/
@[simp]
theorem lengthFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    (lengthFramedList encoding).run values =
      values.length :=
  rfl

end SymPlGH.Complexity.Structured
