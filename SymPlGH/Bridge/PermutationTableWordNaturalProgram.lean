module

public import SymPlGH.Bridge.PermutationTableWordProgramCorrect
public import SymPlGH.Complexity.EncodingTransport

/-!
# Zero-change natural-list view of the finite adjacent word

Each `Fin n` entry uses the same canonical binary-natural payload as its
underlying value. The dependent sigma output from the permutation-table
TM2 is therefore byte-for-byte a binary width followed by a framed
natural-index list. The standard TM2 witness is transported across this
exact representation equality.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

theorem adjacentWordNatural_encode_eq
    (n : ℕ) (word : List (Fin n)) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (n, word.map Fin.val) =
      adjacentTableWordBitEncoding.encode ⟨n, word⟩ := by
  change
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (n, word.map Fin.val) =
    (prodBitEncoding natBitEncoding bitstringEncoding).encode
      (n, (listBitEncoding (finBitEncoding n)).encode word)
  simp only [prodBitEncoding_encode, bitstringEncoding_encode]
  rw [listBitEncoding_encode_map_of_encode_eq
    (finBitEncoding n) natBitEncoding Fin.val
    (by intro value; rfl) word]

/-- A standard zero-change representation transport from dependent
finite indices to binary naturals, retaining the public width tag. -/
noncomputable def adjacentWordAsNaturalListProgram :
    Program (Σ n : ℕ, List (Fin n)) (ℕ × List ℕ)
      adjacentTableWordBitEncoding
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)) where
  run input := (input.1, input.2.map Fin.val)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : Σ n : ℕ, List (Fin n) =>
        (input.1, input.2.map Fin.val))
      (raw := (Program.identity
        adjacentTableWordBitEncoding).outputSize)
    · intro _; rfl
    · rintro ⟨n, word⟩
      exact (adjacentWordNatural_encode_eq n word).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : Σ n : ℕ, List (Fin n) =>
        (input.1, input.2.map Fin.val))
      (raw := (Program.identity
        adjacentTableWordBitEncoding).polytime)
    · intro _; rfl
    · rintro ⟨n, word⟩
      exact (adjacentWordNatural_encode_eq n word).symm

/-- The natural list program lists the letters of an adjacent word as numbers. -/
@[simp] theorem adjacentWordAsNaturalListProgram_run
    (n : ℕ) (word : List (Fin n)) :
    adjacentWordAsNaturalListProgram.run ⟨n, word⟩ =
      (n, word.map Fin.val) := rfl

end SymPlGH.Bridge
