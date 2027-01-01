module

public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Complexity.EncodingTransport

/-!
# Physical transport along equality of dependent types

Changing an index along a proved equality changes the semantic type of a
value but not its encoded bits. The implementation is the identity TM2 on
the exact codeword.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Casting a value along an equality of indices does not change its code. -/
theorem dependentEncoding_cast_code
    {Index : Type} {α : Index → Type}
    (encoding : (index : Index) → BitEncoding (α index))
    {first second : Index} (h : first = second)
    (value : α first) :
    (encoding first).encode value =
      (encoding second).encode (h ▸ value) := by
  cases h
  rfl

/-- A dependent cast is physically the identity on its codeword. -/
noncomputable def dependentCastProgram
    {Index : Type} {α : Index → Type}
    (encoding : (index : Index) → BitEncoding (α index))
    {first second : Index} (h : first = second) :
    Program (α first) (α second)
      (encoding first) (encoding second) := by
  let raw := Program.identity bitstringEncoding
  exact Program.ofPolytime
    (encoding first) (encoding second)
    (fun value => h ▸ value)
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (encoding first).encode
      (fun value => h ▸ value)
      (by intro value; rfl)
      (by
        intro value
        change (encoding first).encode value =
          (encoding second).encode (h ▸ value)
        exact dependentEncoding_cast_code encoding h value)
      raw.polytime)

/-- The program casts its input along the equality of indices. -/
@[simp] theorem dependentCastProgram_run
    {Index : Type} {α : Index → Type}
    (encoding : (index : Index) → BitEncoding (α index))
    {first second : Index} (h : first = second)
    (value : α first) :
    (dependentCastProgram encoding h).run value = h ▸ value :=
  rfl

/-- Replacing a dependent-function value at an equal index preserves the
extensional update. -/
theorem dependentUpdate_cast
    {Index : Type} {α : Index → Type} [DecidableEq Index]
    (values : (index : Index) → α index)
    {first second : Index} (h : first = second)
    (value : α second) :
    Function.update values first (h.symm ▸ value) =
      Function.update values second value := by
  cases h
  rfl

end SymPlGH.Complexity.Structured
