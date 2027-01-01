module

public import SymPlGH.Core.AdjacentTranspositionComputableWord
public import SymPlGH.Encoding.DependentPair
public import SymPlGH.Encoding.FinitePi
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic.Ring

/-!
# Variable-width permutation-table words

The input is a finite function table, with its width in the type. It need
not be bijective: the algorithm is total on every table, while the exact
permutation-product theorem assumes a supplied permutation. This is the
semantic representation intended for a variable-width bit machine.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A table of width `n+1`, including tables which are not permutations. -/
abbrev FinitePermutationTable :=
  Σ n : ℕ, Fin (n + 1) → Fin (n + 1)

/-- Eliminate coordinates directly from a finite function table. -/
def adjacentWordAuxOfTable (n : ℕ) :
    List (Fin (n + 1)) →
      (Fin (n + 1) → Fin (n + 1)) → List (Fin n)
  | [], _ => []
  | x :: rest, table =>
      if _hfixed : x = table x then
        adjacentWordAuxOfTable n rest table
      else
        adjacentSwapWord n x (table x) ++
          adjacentWordAuxOfTable n rest
            (fun position => Equiv.swap x (table x) (table position))

/-- The executable word producer from a supplied finite table. -/
def adjacentWordOfTable (n : ℕ)
    (table : Fin (n + 1) → Fin (n + 1)) : List (Fin n) :=
  adjacentWordAuxOfTable n (List.finRange (n + 1)) table

private theorem adjacentSwapWordLt_length_le (n : ℕ) :
    ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), (hi : i < j) →
      (adjacentSwapWordLt n j i hi).length ≤ 2 * j.val := by
  intro j
  induction j using Fin.induction with
  | zero =>
      intro i hi
      exact False.elim ((Fin.not_lt_zero i) hi)
  | succ j ih =>
      intro i hi
      by_cases heq : i = j.castSucc
      · subst i
        simp [adjacentSwapWordLt]
        omega
      · have hlt : i < j.castSucc :=
          lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hi) heq
        have hstep : adjacentSwapWordLt n j.succ i hi =
            j :: adjacentSwapWordLt n j.castSucc i hlt ++ [j] := by
          unfold adjacentSwapWordLt
          rw [Fin.induction_succ]
          simp [heq]
        rw [hstep]
        simp only [List.length_cons, List.length_append,
          List.length_nil, Fin.val_succ, Nat.zero_add]
        have hbound :
            (adjacentSwapWordLt n j.castSucc i hlt).length ≤
              2 * j.val := by
          simpa only [Fin.val_castSucc] using ih i hlt
        omega

/-- The adjacent swap word has length at most `2 n + 1`. -/
theorem adjacentSwapWord_length_le (n : ℕ)
    (i j : Fin (n + 1)) :
    (adjacentSwapWord n i j).length ≤ 2 * n + 1 := by
  rcases lt_trichotomy i j with hij | heq | hji
  · simp only [adjacentSwapWord, dite_eq_left hij]
    have h := adjacentSwapWordLt_length_le n j i hij
    omega
  · subst j
    simp [adjacentSwapWord]
  · simp only [adjacentSwapWord,
      dite_eq_right (not_lt_of_ge (le_of_lt hji)), dite_eq_left hji]
    have h := adjacentSwapWordLt_length_le n i j hji
    omega

/-- The adjacent word of a table has length at most `(2 n + 1)` times the number of letters. -/
theorem adjacentWordAuxOfTable_length_le (n : ℕ)
    (letters : List (Fin (n + 1)))
    (table : Fin (n + 1) → Fin (n + 1)) :
    (adjacentWordAuxOfTable n letters table).length ≤
      (2 * n + 1) * letters.length := by
  induction letters generalizing table with
  | nil => simp [adjacentWordAuxOfTable]
  | cons x rest ih =>
      by_cases hfixed : x = table x
      · simp only [adjacentWordAuxOfTable,
          dite_eq_left hfixed, List.length_cons]
        have h := ih table
        rw [Nat.mul_add]
        omega
      · simp only [adjacentWordAuxOfTable,
          dite_eq_right hfixed, List.length_append, List.length_cons]
        have hfront := adjacentSwapWord_length_le n x (table x)
        have hback := ih (fun position =>
          Equiv.swap x (table x) (table position))
        rw [Nat.mul_add]
        omega

/-- The adjacent-transposition word of a table on `n + 1` points has length at most `(n + 1)(2n +
    1)`. -/
theorem adjacentWordOfTable_length_le (n : ℕ)
    (table : Fin (n + 1) → Fin (n + 1)) :
    (adjacentWordOfTable n table).length ≤
      (n + 1) * (2 * n + 1) := by
  have h := adjacentWordAuxOfTable_length_le n
    (List.finRange (n + 1)) table
  simpa only [adjacentWordOfTable,
    List.length_finRange, Nat.mul_comm] using h

/-- The adjacent word of a permutation table is the adjacent word of the permutation. -/
theorem adjacentWordAuxOfTable_eq_perm (n : ℕ)
    (letters : List (Fin (n + 1)))
    (permutation : Equiv.Perm (Fin (n + 1))) :
    adjacentWordAuxOfTable n letters permutation =
      adjacentWordAux n letters permutation := by
  induction letters generalizing permutation with
  | nil => rfl
  | cons x rest ih =>
      by_cases hfixed : x = permutation x
      · simp only [adjacentWordAuxOfTable, adjacentWordAux,
          dite_eq_left hfixed]
        exact ih permutation
      · simp only [adjacentWordAuxOfTable, adjacentWordAux,
          dite_eq_right hfixed]
        have hfun :
            (fun position =>
                Equiv.swap x (permutation x) (permutation position)) =
              ⇑((Equiv.swap x (permutation x) * permutation) :
                Equiv.Perm (Fin (n + 1))) := by
          funext position
          rw [Equiv.Perm.mul_apply]
        rw [hfun, ih]

/-- The product of the adjacent transpositions of the word computed from a permutation table is the
    permutation. -/
theorem adjacentWordOfTable_correct (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1))) :
    ((adjacentWordOfTable n permutation).map fun i =>
        Equiv.swap i.castSucc i.succ).prod = permutation ∧
      (adjacentWordOfTable n permutation).length ≤
        (n + 1) * (2 * n + 1) := by
  change
    ((adjacentWordAuxOfTable n (List.finRange (n + 1)) permutation).map
      fun i => Equiv.swap i.castSucc i.succ).prod = permutation ∧
    (adjacentWordAuxOfTable n (List.finRange (n + 1))
      permutation).length ≤ (n + 1) * (2 * n + 1)
  rw [adjacentWordAuxOfTable_eq_perm]
  exact adjacentWordOfPerm_correct n permutation

/-- The self-delimiting variable-width table representation. -/
def finitePermutationTableBitEncoding :
    BitEncoding (Σ n : ℕ, Fin (n + 1) → Fin (n + 1)) :=
  sigmaBitEncoding natBitEncoding
    (fun n => finitePiBitEncoding
      (fun _ : Fin (n + 1) => finBitEncoding (n + 1)))

/-- The output repeats the width tag and frames each adjacent slot. -/
def adjacentTableWordBitEncoding :
    BitEncoding (Σ n : ℕ, List (Fin n)) :=
  sigmaBitEncoding natBitEncoding
    (fun n => listBitEncoding (finBitEncoding n))

/-- Total semantic function on all finite tables. -/
def adjacentTableWordFunction :
    (Σ n : ℕ, Fin (n + 1) → Fin (n + 1)) →
      (Σ n : ℕ, List (Fin n))
  | ⟨n, table⟩ => ⟨n, adjacentWordOfTable n table⟩

private theorem finIndex_encoded_size_le (n : ℕ) (index : Fin n) :
    (finBitEncoding n).size index ≤ n + 1 := by
  rw [finBitEncoding_size]
  have hsize :
      (Computability.encodeNat index.val).length =
        Nat.size index.val := by
    simpa only [natBitEncoding_size] using
      (natBitEncoding_size_eq_natSize index.val)
  rw [hsize]
  have h : index.val < 2 ^ (index.val + 1) := by
    calc
      index.val < 2 ^ index.val := Nat.lt_two_pow_self
      _ < 2 ^ (index.val + 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
  have hbound : Nat.size index.val ≤ index.val + 1 :=
    Nat.size_le.mpr h
  omega

/-- The encoded adjacent word is cubically bounded by the complete framed
table input, even for a malformed (nonbijective) table. This is only the
output-size half of a standard-TM2 theorem. -/
theorem adjacentTableWordFunction_polynomialOutputSize :
    SymPlGH.Complexity.PolynomialOutputSize
      finitePermutationTableBitEncoding
      adjacentTableWordBitEncoding
      adjacentTableWordFunction := by
  refine ⟨8, 3, ?_⟩
  intro ⟨n, table⟩
  let N := finitePermutationTableBitEncoding.size ⟨n, table⟩
  let word := adjacentWordOfTable n table
  have htable :
      n + 1 ≤
        (finitePiBitEncoding
          (fun _ : Fin (n + 1) => finBitEncoding (n + 1))).size table :=
    finitePiBitEncoding_indexCount_le_size _ _
  have hN : n + 1 ≤ N := by
    change n + 1 ≤
      (sigmaBitEncoding natBitEncoding
        (fun k => finitePiBitEncoding
          (fun _ : Fin (k + 1) => finBitEncoding (k + 1)))).size
            ⟨n, table⟩
    rw [sigmaBitEncoding_size]
    change n + 1 ≤ 2 * natBitEncoding.size n + 1 +
      (finitePiBitEncoding
        (fun _ : Fin (n + 1) => finBitEncoding (n + 1))).size table
    omega
  have hlength : word.length ≤ (n + 1) * (2 * n + 1) :=
    adjacentWordOfTable_length_le n table
  have hwordSize :
      (listBitEncoding (finBitEncoding n)).size word ≤
        2 * (word.length * (n + 2) + 1) := by
    apply listBitEncoding_size_le (finBitEncoding n) word (n + 1)
    intro index _
    exact finIndex_encoded_size_le n index
  have hnat : natBitEncoding.size n ≤ n + 1 := by
    rw [natBitEncoding_size_eq_natSize]
    have h : n < 2 ^ (n + 1) := by
      calc
        n < 2 ^ n := Nat.lt_two_pow_self
        _ < 2 ^ (n + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.size_le.mpr h
  have hL : word.length ≤ 2 * (N + 1) ^ 2 := by
    calc
      word.length ≤ (n + 1) * (2 * n + 1) := hlength
      _ ≤ (N + 1) * (2 * (N + 1)) := by
        apply Nat.mul_le_mul <;> omega
      _ = 2 * (N + 1) ^ 2 := by ring
  have hprod : word.length * (n + 2) ≤
      2 * (N + 1) ^ 3 := by
    calc
      word.length * (n + 2) ≤
          (2 * (N + 1) ^ 2) * (N + 1) := by
        apply Nat.mul_le_mul <;> omega
      _ = 2 * (N + 1) ^ 3 := by ring
  have hpow : N + 1 ≤ (N + 1) ^ 3 :=
    Nat.le_self_pow (by decide) (N + 1)
  change adjacentTableWordBitEncoding.size
      (adjacentTableWordFunction ⟨n, table⟩) ≤
    8 * (finitePermutationTableBitEncoding.size ⟨n, table⟩ + 1) ^ 3
  change (sigmaBitEncoding natBitEncoding
      (fun k => listBitEncoding (finBitEncoding k))).size
      ⟨n, word⟩ ≤ 8 * (N + 1) ^ 3
  rw [sigmaBitEncoding_size]
  change 2 * natBitEncoding.size n + 1 +
      (listBitEncoding (finBitEncoding n)).size word ≤
    8 * (N + 1) ^ 3
  omega

end SymPlGH.Core
