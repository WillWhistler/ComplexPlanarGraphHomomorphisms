module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Symmetry under physical Gram index deletion

The Schur arithmetic identities give a symmetric pre-deletion table.
This module transports that property through the same one- and
two-position list deletions used by the paid physical writers.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Encoding.FinRemoval

/-- A finite square table with symmetric entries has symmetric
physical list rows, including all out-of-range optional reads. -/
theorem symmetricGramWord_ofFn
    (width : ℕ) (entry : Fin width → Fin width → ℕ)
    (hsymmetric : ∀ i j, entry i j = entry j i) :
    PrimePowerSymmetricGramWord
      (List.ofFn fun i : Fin width =>
        List.ofFn fun j : Fin width => entry i j) := by
  intro row column
  by_cases hrow : row < width
  · by_cases hcolumn : column < width
    · simp only [List.getElem?_ofFn,
        dite_eq_left hrow, dite_eq_left hcolumn,
        Option.getD_some]
      exact hsymmetric ⟨row, hrow⟩
        ⟨column, hcolumn⟩
    · simp [hrow, hcolumn]
  · by_cases hcolumn : column < width
    · simp [hrow, hcolumn]
    · simp [hrow, hcolumn]

/-- Applying the same one-position deletion to rows and columns
preserves physical symmetry. -/
theorem symmetricGramWord_eraseOne_ofFn
    (width : ℕ) (entry : Fin width → Fin width → ℕ)
    (hsymmetric : ∀ i j, entry i j = entry j i)
    (pivot : Fin width) :
    PrimePowerSymmetricGramWord
      ((List.ofFn fun i : Fin width =>
        (List.ofFn fun j : Fin width =>
          entry i j).eraseIdx pivot.val).eraseIdx pivot.val) := by
  let survivor : Fin (width - 1) → Fin width :=
    fun i =>
      ((removeOneEquivOfIndex pivot).symm i).val
  have houter :
      (List.ofFn fun i : Fin width =>
        (List.ofFn fun j : Fin width =>
          entry i j).eraseIdx pivot.val).eraseIdx pivot.val =
      List.ofFn fun i : Fin (width - 1) =>
        (List.ofFn fun j : Fin width =>
          entry (survivor i) j).eraseIdx pivot.val := by
    simpa only [eraseOne, survivor] using
      (eraseOne_ofFn
        (fun i : Fin width =>
          (List.ofFn fun j : Fin width =>
            entry i j).eraseIdx pivot.val) pivot)
  rw [houter]
  have hinner (i : Fin (width - 1)) :
      (List.ofFn fun j : Fin width =>
        entry (survivor i) j).eraseIdx pivot.val =
      List.ofFn fun j : Fin (width - 1) =>
        entry (survivor i) (survivor j) := by
    simpa only [eraseOne, survivor] using
      (eraseOne_ofFn
        (fun j : Fin width => entry (survivor i) j)
        pivot)
  simp only [hinner]
  exact symmetricGramWord_ofFn (width - 1)
    (fun i j => entry (survivor i) (survivor j))
    (fun i j => hsymmetric (survivor i) (survivor j))

/-- Applying the same two-position deletion to rows and columns
preserves physical symmetry. -/
theorem symmetricGramWord_eraseTwo_ofFn
    (width : ℕ) (entry : Fin width → Fin width → ℕ)
    (hsymmetric : ∀ i j, entry i j = entry j i)
    (first second : Fin width)
    (hdistinct : first ≠ second) :
    PrimePowerSymmetricGramWord
      (eraseTwo
        (List.ofFn fun i : Fin width =>
          eraseTwo
            (List.ofFn fun j : Fin width =>
              entry i j)
            first.val second.val)
        first.val second.val) := by
  let survivor : Fin (width - 2) → Fin width :=
    fun i =>
      ((removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
  have houter :
      eraseTwo
          (List.ofFn fun i : Fin width =>
            eraseTwo
              (List.ofFn fun j : Fin width =>
                entry i j) first.val second.val)
          first.val second.val =
      List.ofFn fun i : Fin (width - 2) =>
        eraseTwo
          (List.ofFn fun j : Fin width =>
            entry (survivor i) j)
          first.val second.val := by
    simpa only [survivor] using
      (eraseTwo_ofFn
        (fun i : Fin width =>
          eraseTwo
            (List.ofFn fun j : Fin width =>
              entry i j)
            first.val second.val)
        first second hdistinct)
  rw [houter]
  have hinner (i : Fin (width - 2)) :
      eraseTwo
          (List.ofFn fun j : Fin width =>
            entry (survivor i) j)
          first.val second.val =
      List.ofFn fun j : Fin (width - 2) =>
        entry (survivor i) (survivor j) := by
    simpa only [survivor] using
      (eraseTwo_ofFn
        (fun j : Fin width => entry (survivor i) j)
        first second hdistinct)
  simp only [hinner]
  exact symmetricGramWord_ofFn (width - 2)
    (fun i j => entry (survivor i) (survivor j))
    (fun i j => hsymmetric (survivor i) (survivor j))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
