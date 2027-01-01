module

public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Encoding.FinitePi

/-!
# Fixed finite-coordinate permutation under a finite-Pi encoding

For a fixed finite index set, the finite-Pi encoder has exactly the bytes of
the corresponding framed list. A retained-list program reads each requested
old coordinate by an index from a fixed table and emits it in new order.
This gives a standard polynomial-time TM2 for every fixed permutation,
uniform in the element encoding. A default value is supplied only to make
the list client total on arbitrary malformed list lengths; on encoded
finite-Pi inputs every index is in range.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity

/-- Canonical homogeneous finite-Pi encoding. -/
abbrev homogeneousFinitePiEncoding
    {α : Type} (encoding : BitEncoding α) (n : ℕ) :
    BitEncoding (Fin n → α) :=
  finitePiBitEncoding (fun _ : Fin n => encoding)

/-- The homogeneous finite-Pi word is exactly the framed-list word of its
ordered values. -/
theorem homogeneousFinitePi_encode_eq_list
    {α : Type} (encoding : BitEncoding α)
    {n : ℕ} (values : Fin n → α) :
    (homogeneousFinitePiEncoding encoding n).encode values =
      (listBitEncoding encoding).encode (List.ofFn values) := by
  change
    (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index => encoding.encode (values index)) = _
  rw [show
      (List.ofFn fun index => encoding.encode (values index)) =
        (List.ofFn values).map encoding.encode by
          simp only [List.map_ofFn]
          rfl]
  exact listBitEncoding_encode_map_of_encode_eq
    encoding bitstringEncoding encoding.encode
    (by intro value; rfl)
    (List.ofFn values)

/-- On a raw framed row, select the entries in a fixed permutation order.
Malformed short rows use the supplied default for an absent index. -/
noncomputable def permuteListProgram
    {α : Type} (encoding : BitEncoding α)
    (default : α) {n : ℕ}
    (permutation : Equiv.Perm (Fin n)) :
    Program (List α) (List α)
      (listBitEncoding encoding)
      (listBitEncoding encoding) := by
  let listEncoding := listBitEncoding encoding
  let indexListEncoding := listBitEncoding natBitEncoding
  let client :=
    (selectFramedListGetD encoding default).comp
      (swapProduct listEncoding natBitEncoding)
  let indices :=
    constant listEncoding indexListEncoding
      (List.ofFn fun index : Fin n =>
        (permutation index).val)
  exact (retainedWordRow client).comp
    ((Program.identity listEncoding).fanout indices)

theorem permuteListProgram_ofFn
    {α : Type} (encoding : BitEncoding α)
    (default : α) {n : ℕ}
    (permutation : Equiv.Perm (Fin n))
    (values : Fin n → α) :
    (permuteListProgram encoding default permutation).run
        (List.ofFn values) =
      List.ofFn (fun index => values (permutation index)) := by
  simp [permuteListProgram, List.map_ofFn]
  funext index
  simp

/-- Reindex a fixed homogeneous finite-Pi table by a fixed permutation.
The standard TM2 and encoded-output certificate are part of the program. -/
noncomputable def permuteFinitePiProgram
    {α : Type} (encoding : BitEncoding α)
    (default : α) {n : ℕ}
    (permutation : Equiv.Perm (Fin n)) :
    Program (Fin n → α) (Fin n → α)
      (homogeneousFinitePiEncoding encoding n)
      (homogeneousFinitePiEncoding encoding n) where
  run values index := values (permutation index)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := List.ofFn)
      (function := fun values index => values (permutation index))
      (raw := (permuteListProgram encoding default permutation).outputSize)
    · intro values
      exact (homogeneousFinitePi_encode_eq_list encoding values).symm
    · intro values
      rw [permuteListProgram_ofFn]
      exact (homogeneousFinitePi_encode_eq_list encoding
        (fun index => values (permutation index))).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := List.ofFn)
      (function := fun values index => values (permutation index))
      (raw := (permuteListProgram encoding default permutation).polytime)
    · intro values
      exact (homogeneousFinitePi_encode_eq_list encoding values).symm
    · intro values
      rw [permuteListProgram_ofFn]
      exact (homogeneousFinitePi_encode_eq_list encoding
        (fun index => values (permutation index))).symm

/-- The permutation program precomposes a finite table with the fixed permutation. -/
@[simp]
theorem permuteFinitePiProgram_run
    {α : Type} (encoding : BitEncoding α)
    (default : α) {n : ℕ}
    (permutation : Equiv.Perm (Fin n))
    (values : Fin n → α) (index : Fin n) :
    (permuteFinitePiProgram encoding default permutation).run values index =
      values (permutation index) :=
  rfl

end SymPlGH.Complexity.Structured
