module

public import SymPlGH.Complexity.TM2.BinaryVertexExcisionRecord.Fields
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ProductMap

/-!
# Finite reconstruction of a fixed row prefix

Every raw shape record serializes as eight fixed framed rows followed by a
port-table suffix.  This generic typed program prepends any fixed number of
opaque rows to an already framed suffix.  Its implementation uses only
finite singleton, product routing and append machines, so the later record
assembly does not hide a serializer as a free computation.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryVertexExcisionRecord

open SymPlGH.Complexity.Structured

/-- A fixed-length right-associated row prefix followed by a framed tail. -/
def RowPrefix : ℕ → Type
  | 0 => List (List (List Bool))
  | count + 1 => List (List Bool) × RowPrefix count

/-- Exact nested-product input encoding of a fixed row prefix. -/
def rowPrefixEncoding : (count : ℕ) → BitEncoding (RowPrefix count)
  | 0 => outerRowsEncoding
  | count + 1 =>
      prodBitEncoding portRowEncoding
        (rowPrefixEncoding count)

/-- Intended list represented by a fixed prefix and its tail. -/
def prefixRows : (count : ℕ) → RowPrefix count →
    List (List (List Bool))
  | 0, tail => tail
  | count + 1, (row, rest) =>
      row :: prefixRows count rest

/-- Prepending one framed row is a finite singleton machine followed by
framed-list append. -/
noncomputable def prependOuterRowProgram :
    Program
      (List (List Bool) × List (List (List Bool)))
      (List (List (List Bool)))
      (prodBitEncoding portRowEncoding outerRowsEncoding)
      outerRowsEncoding :=
  ((appendFramedList portRowEncoding).comp
    ((singletonFramedList portRowEncoding).mapFirst
      outerRowsEncoding)).transport
        (fun input => input.1 :: input.2)
        (fun input => by
          rcases input with ⟨row, tail⟩
          rfl)

/-- The program prepends a row to the tail. -/
@[simp]
theorem prependOuterRowProgram_run
    (row : List (List Bool))
    (tail : List (List (List Bool))) :
    prependOuterRowProgram.run (row, tail) = row :: tail :=
  rfl

/-- The finite recursively composed machine for any fixed row count. -/
noncomputable def assembleRowsProgram :
    (count : ℕ) →
      Program (RowPrefix count)
        (List (List (List Bool)))
        (rowPrefixEncoding count)
        outerRowsEncoding
  | 0 => Program.identity outerRowsEncoding
  | count + 1 =>
      prependOuterRowProgram.comp
        ((assembleRowsProgram count).mapSecond
          portRowEncoding)

/-- Exact semantic run of the finite assembler. -/
theorem assembleRowsProgram_run
    (count : ℕ) (input : RowPrefix count) :
    (assembleRowsProgram count).run input =
      prefixRows count input := by
  induction count with
  | zero => rfl
  | succ count induction =>
      rcases input with ⟨row, rest⟩
      change
        (prependOuterRowProgram.comp
            ((assembleRowsProgram count).mapSecond
              portRowEncoding)).run (row, rest) =
          row :: prefixRows count rest
      rw [Program.comp_run, Program.mapSecond_run,
        prependOuterRowProgram_run, induction rest]

end SymPlGH.Complexity.TM2BinaryVertexExcisionRecord
