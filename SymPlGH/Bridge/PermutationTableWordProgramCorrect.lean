module

public import SymPlGH.Complexity.Structured.PermutationTableWordProgram
public import SymPlGH.Bridge.PermutationTablePathCorrect
public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Complexity.Structured.ProductMap
public import SymPlGH.Complexity.EncodingTransport

/-!
# Exact semantics of the framed-table adjacent-word TM2

For a table with bounded finite entries, the raw framed-natural machine
emits the numerical indices of the executable finite-table word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The values of a permutation table as natural numbers. -/
def naturalTable {n : ℕ}
    (table : Fin n → Fin n) : List ℕ :=
  List.ofFn fun position => (table position).val

@[simp] theorem naturalTable_length {n : ℕ}
    (table : Fin n → Fin n) :
    (naturalTable table).length = n := by
  simp [naturalTable]

private theorem naturalTable_lookup
    {n : ℕ} (table : Fin n → Fin n) (position : Fin n) :
    (naturalTable table)[position.val]?.getD 0 =
      (table position).val := by
  simp [naturalTable, position.isLt]

private theorem naturalTable_swapValues
    {n : ℕ} (table : Fin n → Fin n)
    (first second : Fin n) :
    (naturalTable table).map (fun value =>
        if value = first.val then second.val
        else if value = second.val then first.val else value) =
      naturalTable (fun position =>
        Equiv.swap first second (table position)) := by
  simp only [naturalTable, List.map_ofFn]
  congr 1
  funext position
  by_cases hfirst : table position = first
  · simp [hfirst]
  · by_cases hsecond : table position = second
    · simp [hsecond]
    · have hfirstVal : (table position).val ≠ first.val := by
        intro h
        exact hfirst (Fin.ext h)
      have hsecondVal : (table position).val ≠ second.val := by
        intro h
        exact hsecond (Fin.ext h)
      rw [Equiv.swap_apply_def]
      simp [hfirstVal, hsecondVal, hfirst, hsecond]

private theorem eliminationState_word_eq_adjacentWordAux
    (n : ℕ) (positions : List (Fin (n + 1)))
    (table : Fin (n + 1) → Fin (n + 1))
    (accumulated : List ℕ) :
    (stateAfter permutationTableEliminationStep.run
      (naturalTable table, accumulated)
      (positions.map Fin.val)).2 =
      accumulated ++
        (adjacentWordAuxOfTable n positions table).map Fin.val := by
  induction positions generalizing table accumulated with
  | nil => simp [stateAfter, adjacentWordAuxOfTable]
  | cons position rest ih =>
      simp only [List.map_cons]
      rw [show
          stateAfter permutationTableEliminationStep.run
              (naturalTable table, accumulated)
              (position.val :: rest.map Fin.val) =
            stateAfter permutationTableEliminationStep.run
              (permutationTableEliminationStep.run
                ((naturalTable table, accumulated), position.val))
              (rest.map Fin.val) from rfl]
      rw [permutationTableEliminationStep_run]
      simp only [naturalTable_lookup]
      rw [tableTranspositionPath_eq_adjacentSwapWord
        n position (table position) (naturalTable table)
        (by simp)]
      rw [naturalTable_swapValues]
      by_cases hfixed : position = table position
      · have hfun :
            (fun index =>
                Equiv.swap position (table position) (table index)) =
              table := by
          funext index
          rw [← hfixed]
          simp
        have hswapempty :
            adjacentSwapWord n position (table position) = [] := by
          rw [← hfixed]
          simp [adjacentSwapWord]
        rw [hfun]
        rw [ih]
        rw [hswapempty]
        simp only [List.map_nil, List.append_nil,
          adjacentWordAuxOfTable, dite_eq_left hfixed]
      · rw [ih]
        simp only [adjacentWordAuxOfTable, dite_eq_right hfixed,
          List.map_append, List.append_assoc]

/-- The actual raw standard TM2 produces the natural-index image of the
finite-table word, for every finite function table. -/
theorem adjacentWordFromFramedTable_correct
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    adjacentWordFromFramedTable.run (naturalTable table) =
      (adjacentWordOfTable n table).map Fin.val := by
  rw [adjacentWordFromFramedTable_run]
  have hpositions :
      (List.finRange (n + 1)).map Fin.val =
        List.range (naturalTable table).length := by
    simp
  rw [← hpositions]
  simpa [adjacentWordOfTable] using
    eliminationState_word_eq_adjacentWordAux
      n (List.finRange (n + 1)) table []

private theorem finitePiTable_encode_eq_naturalTable
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    (finitePiBitEncoding
      (fun _ : Fin (n + 1) => finBitEncoding (n + 1))).encode table =
      (listBitEncoding natBitEncoding).encode (naturalTable table) := by
  calc
    (finitePiBitEncoding
        (fun _ : Fin (n + 1) => finBitEncoding (n + 1))).encode table =
        (listBitEncoding (finBitEncoding (n + 1))).encode
          (List.ofFn table) :=
      homogeneousFinitePi_encode_eq_list
        (finBitEncoding (n + 1)) table
    _ = (listBitEncoding natBitEncoding).encode
          (naturalTable table) := by
      symm
      simpa only [naturalTable, List.map_ofFn,
        Function.comp_def] using
        (listBitEncoding_encode_map_of_encode_eq
          (finBitEncoding (n + 1)) natBitEncoding Fin.val
          (by intro value; rfl) (List.ofFn table))

theorem tableInput_encode_eq_raw
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (n, naturalTable table) =
      finitePermutationTableBitEncoding.encode ⟨n, table⟩ := by
  change
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (n, naturalTable table) =
    (prodBitEncoding natBitEncoding bitstringEncoding).encode
      (n, (finitePiBitEncoding
        (fun _ : Fin (n + 1) => finBitEncoding (n + 1))).encode table)
  simp only [prodBitEncoding_encode, bitstringEncoding_encode]
  rw [finitePiTable_encode_eq_naturalTable]

theorem tableOutput_encode_eq_raw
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

/-- The variable-width, finite-table word producer with an exact
source-paid standard TM2 and polynomial encoded-output bound. Its run is
total on nonbijective tables; correctness of the adjacent permutation
product is conditional on a supplied bijective table. -/
noncomputable def adjacentTableWordProgram :
    Program (Σ n : ℕ, Fin (n + 1) → Fin (n + 1))
      (Σ n : ℕ, List (Fin n))
      finitePermutationTableBitEncoding
      adjacentTableWordBitEncoding where
  run := adjacentTableWordFunction
  outputSize := adjacentTableWordFunction_polynomialOutputSize
  polytime := by
    let raw := adjacentWordFromFramedTable.mapSecond natBitEncoding
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input =>
        (input.1, naturalTable input.2))
      (function := adjacentTableWordFunction)
      (raw := raw.polytime)
    · intro ⟨n, table⟩
      exact tableInput_encode_eq_raw n table
    · intro ⟨n, table⟩
      change
        (prodBitEncoding natBitEncoding
          (listBitEncoding natBitEncoding)).encode
            (raw.run (n, naturalTable table)) =
          adjacentTableWordBitEncoding.encode
            (adjacentTableWordFunction ⟨n, table⟩)
      rw [show raw.run (n, naturalTable table) =
          (n, adjacentWordFromFramedTable.run
            (naturalTable table)) from rfl]
      rw [adjacentWordFromFramedTable_correct]
      exact tableOutput_encode_eq_raw n (adjacentWordOfTable n table)

/-- The table word program computes the adjacent word of a permutation table. -/
@[simp] theorem adjacentTableWordProgram_run
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    adjacentTableWordProgram.run ⟨n, table⟩ =
      ⟨n, adjacentWordOfTable n table⟩ :=
  rfl

end SymPlGH.Bridge
