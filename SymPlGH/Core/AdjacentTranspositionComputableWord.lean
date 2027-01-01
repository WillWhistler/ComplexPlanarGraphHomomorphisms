module

public import SymPlGH.Core.AdjacentTranspositionQuadraticWord

/-!
# A computable quadratic adjacent-transposition word

This module constructs the word by eliminating one coordinate at a time.
When a coordinate is moved by the remaining permutation, its transposition
is expanded into adjacent swaps by walking along the ordered cable and back.
The function works with a supplied finite permutation table represented by
`Equiv.Perm (Fin (n+1))`; the cost of decoding such a table is not included.
-/

@[expose] public section

namespace SymPlGH.Core

/-- For `i < j`, move the transposition `(i j)` along adjacent positions.
The recursive definition is executable on the finite indices. -/
def adjacentSwapWordLt (n : ℕ) :
    ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), i < j → List (Fin n) :=
  Fin.induction
    (by
      intro i hi
      exact False.elim ((Fin.not_lt_zero i) hi))
    (fun j previous i hi =>
      if heq : i = j.castSucc then [j]
      else
        let hlt : i < j.castSucc :=
          lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hi) heq
        j :: previous i hlt ++ [j])

/-- A computable positive adjacent word for any transposition, including
the identity transposition. -/
def adjacentSwapWord (n : ℕ)
    (i j : Fin (n + 1)) : List (Fin n) :=
  if hij : i < j then adjacentSwapWordLt n j i hij
  else if hji : j < i then adjacentSwapWordLt n i j hji
  else []

private def adjacentGenerator (n : ℕ) (i : Fin n) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

private theorem adjacentSwapWordLt_correct (n : ℕ) :
    ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), (hi : i < j) →
      ((adjacentSwapWordLt n j i hi).map
        (adjacentGenerator n)).prod = Equiv.swap i j ∧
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
        constructor
        · simp [adjacentSwapWordLt, adjacentGenerator]
        · simp [adjacentSwapWordLt]
          omega
      · have hlt : i < j.castSucc :=
          lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hi) heq
        obtain ⟨hprod, hlength⟩ := ih i hlt
        have hstep : adjacentSwapWordLt n j.succ i hi =
            j :: adjacentSwapWordLt n j.castSucc i hlt ++ [j] := by
          unfold adjacentSwapWordLt
          rw [Fin.induction_succ]
          simp [heq]
        constructor
        · rw [hstep]
          simp only [List.map_cons, List.map_append,
            List.prod_cons, List.prod_append]
          rw [hprod]
          dsimp [adjacentGenerator]
          rw [Equiv.swap_comm i j.succ]
          simpa only [List.map_nil, List.prod_nil, mul_one, mul_assoc] using
            (Equiv.swap_mul_swap_mul_swap hlt.ne hi.ne)
        · rw [hstep]
          simp only [
            List.length_cons, List.length_append, List.length_nil,
            Fin.val_succ, Nat.zero_add]
          have hbound : (adjacentSwapWordLt n j.castSucc i hlt).length ≤
              2 * j.val := by
            simpa only [Fin.val_castSucc] using hlength
          omega

private theorem adjacentSwapWord_correct (n : ℕ)
    (i j : Fin (n + 1)) :
    ((adjacentSwapWord n i j).map (adjacentGenerator n)).prod =
        Equiv.swap i j ∧
      (adjacentSwapWord n i j).length ≤ 2 * n + 1 := by
  rcases lt_trichotomy i j with hij | heq | hji
  · obtain ⟨hprod, hlength⟩ := adjacentSwapWordLt_correct n j i hij
    constructor
    · simpa only [adjacentSwapWord, dite_eq_left hij] using hprod
    · simp only [adjacentSwapWord, dite_eq_left hij]
      omega
  · subst j
    simp [adjacentSwapWord, Equiv.swap_self]
    rfl
  · obtain ⟨hprod, hlength⟩ := adjacentSwapWordLt_correct n i j hji
    constructor
    · simp only [adjacentSwapWord, dite_eq_right (not_lt_of_ge (le_of_lt hji)),
        dite_eq_left hji]
      rw [Equiv.swap_comm]
      exact hprod
    · simp only [adjacentSwapWord,
        dite_eq_right (not_lt_of_ge (le_of_lt hji)), dite_eq_left hji]
      omega

/-- Eliminate coordinates from a permutation, appending the explicit
adjacent word for each transposition. -/
def adjacentWordAux (n : ℕ) :
    List (Fin (n + 1)) → Equiv.Perm (Fin (n + 1)) → List (Fin n)
  | [], _ => []
  | x :: rest, permutation =>
      if _hfixed : x = permutation x then
        adjacentWordAux n rest permutation
      else
        adjacentSwapWord n x (permutation x) ++
          adjacentWordAux n rest
            (Equiv.swap x (permutation x) * permutation)

/-- The word obtained by eliminating the positions in increasing order. -/
def adjacentWordOfPerm (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1))) : List (Fin n) :=
  adjacentWordAux n (List.finRange (n + 1)) permutation

private theorem adjacentWordAux_correct (n : ℕ)
    (letters : List (Fin (n + 1)))
    (permutation : Equiv.Perm (Fin (n + 1)))
    (support : ∀ {x}, permutation x ≠ x → x ∈ letters) :
    ((adjacentWordAux n letters permutation).map
        (adjacentGenerator n)).prod = permutation ∧
      (adjacentWordAux n letters permutation).length ≤
        (2 * n + 1) * letters.length := by
  induction letters generalizing permutation with
  | nil =>
      have hid : permutation = 1 := by
        ext x
        have hfix : permutation x = x := by
          by_contra hne
          have hmem : x ∈ ([] : List (Fin (n + 1))) := support hne
          simp at hmem
        simpa using congrArg Fin.val hfix
      simp [adjacentWordAux, hid]
  | cons x rest ih =>
      by_cases hfixed : x = permutation x
      · have hrecSupport : ∀ {y}, permutation y ≠ y → y ∈ rest := by
          intro y hy
          have hyx : y ≠ x := by
            intro heq
            subst y
            exact hy hfixed.symm
          exact List.mem_of_ne_of_mem hyx (support hy)
        obtain ⟨hprod, hlength⟩ := ih permutation hrecSupport
        constructor
        · simpa only [adjacentWordAux, dite_eq_left hfixed] using hprod
        · simp only [adjacentWordAux, dite_eq_left hfixed, List.length_cons]
          rw [Nat.mul_add]
          omega
      · let next := Equiv.swap x (permutation x) * permutation
        have hnextSupport : ∀ {y}, next y ≠ y → y ∈ rest := by
          intro y hy
          have hy' := Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hy
          exact List.mem_of_ne_of_mem hy'.2 (support hy'.1)
        obtain ⟨hrecprod, hreclength⟩ := ih next hnextSupport
        obtain ⟨hswapprod, hswaplength⟩ :=
          adjacentSwapWord_correct n x (permutation x)
        constructor
        · simp only [adjacentWordAux, dite_eq_right hfixed,
            List.map_append, List.prod_append]
          rw [hswapprod, hrecprod]
          exact Equiv.swap_mul_self_mul x (permutation x) permutation
        · simp only [adjacentWordAux, dite_eq_right hfixed,
            List.length_append, List.length_cons]
          rw [Nat.mul_add]
          have hrecLength' :
              (adjacentWordAux n rest
                  (Equiv.swap x (permutation x) * permutation)).length ≤
                (2 * n + 1) * rest.length := by
            simpa only [next] using hreclength
          omega

/-- The executable word has the exact permutation product and a quadratic
length bound. The product order agrees with chronological physical routing. -/
theorem adjacentWordOfPerm_correct (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1))) :
    ((adjacentWordOfPerm n permutation).map fun i =>
        Equiv.swap i.castSucc i.succ).prod = permutation ∧
      (adjacentWordOfPerm n permutation).length ≤
        (n + 1) * (2 * n + 1) := by
  have hsupport : ∀ {x : Fin (n + 1)},
      permutation x ≠ x → x ∈ List.finRange (n + 1) := by
    intro x _
    exact List.mem_finRange x
  obtain ⟨hprod, hlength⟩ :=
    adjacentWordAux_correct n (List.finRange (n + 1))
      permutation hsupport
  constructor
  · change ((adjacentWordOfPerm n permutation).map
      (adjacentGenerator n)).prod = permutation
    exact hprod
  · change (adjacentWordAux n (List.finRange (n + 1))
      permutation).length ≤ (n + 1) * (2 * n + 1)
    simpa only [List.length_finRange, Nat.mul_comm] using hlength

end SymPlGH.Core
