module

public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.FinitePi

/-!
# Physical selection from a dependent finite table

The finite-Pi encoding is a framed list of opaque cell codewords.
A fixed-index framed-list selector prints the selected word literally;
representation transport interprets those same bits as the dependent
cell value. No decoder is executed at run time.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

universe u

/-- A fixed cell of a finite dependent table is physically selectable
under the canonical finite-Pi encoding. -/
noncomputable def finitePiGet
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (index : Fin n) :
    Program ((index : Fin n) → α index)
      (α index)
      (finitePiBitEncoding item)
      (item index) := by
  let payloads : ((index : Fin n) → α index) →
      List (List Bool) :=
    fun table => List.ofFn
      (fun i => (item i).encode (table i))
  let rawInput := listBitEncoding bitstringEncoding
  let fixedIndex :=
    constant rawInput natBitEncoding index.val
  let raw :
      Program (List (List Bool)) (List Bool)
        rawInput bitstringEncoding :=
    (selectFramedListGetD bitstringEncoding []).comp
      (fixedIndex.fanout (Program.identity rawInput))
  have input_encode (table : (index : Fin n) → α index) :
      rawInput.encode (payloads table) =
        (finitePiBitEncoding item).encode table := rfl
  have output_encode (table : (index : Fin n) → α index) :
      bitstringEncoding.encode (raw.run (payloads table)) =
        (item index).encode (table index) := by
    simp [raw, fixedIndex, payloads,
      selectFramedListGetD_run]
  exact Program.ofPolytime
    (finitePiBitEncoding item) (item index)
    (fun table => table index)
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      payloads (fun table => table index)
      input_encode output_encode raw.polytime)

/-- The selector at a fixed index returns that coordinate of a dependent finite table. -/
@[simp] theorem finitePiGet_run
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (index : Fin n)
    (table : (index : Fin n) → α index) :
    (finitePiGet item index).run table = table index :=
  rfl

end SymPlGH.Complexity.Structured
