module

public import SymPlGH.Core.Finite.FinitePrimePowerGramUnitEntry
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurSymmetryMatrix

/-!
# Physical prime-power Schur entries and determinant transport

The fixed-residue lookup used by the cyclic Gram writer computes the
same entry as the abstract principal Schur complement. This is the
entrywise bridge needed to transfer nondegeneracy through a paid
physical pivot step.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core Matrix
open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Encoding.FinRemoval

/-- The ordered two pivot positions identify the principal block
with the two-element index type. -/
noncomputable def pairPivotIndexEquiv
    {width : ℕ} (first second : Fin width)
    (hdistinct : first ≠ second) :
    Fin 2 ≃ {i : Fin width // i = first ∨ i = second} where
  toFun k := if k = 0 then ⟨first, Or.inl rfl⟩
    else ⟨second, Or.inr rfl⟩
  invFun i := if i.val = first then 0 else 1
  left_inv k := by
    fin_cases k <;> simp [hdistinct.symm]
  right_inv i := by
    apply Subtype.ext
    by_cases hfirst : i.val = first
    · simp [hfirst]
    · have hsecond : i.val = second :=
        i.property.resolve_left hfirst
      simp [hsecond, hdistinct.symm]

/-- The ordered pivot pair followed by the canonical two-deletion
survivors is a permutation of all original coordinate positions. -/
noncomputable def pairPivotFullIndexEquiv
    {width : ℕ} (first second : Fin width)
    (hdistinct : first ≠ second) :
    (Fin 2 ⊕ Fin (width - 2)) ≃ Fin width :=
  (Equiv.sumCongr
    (pairPivotIndexEquiv first second hdistinct)
    ((removeTwoEquivOfDistinct first second hdistinct).symm.trans
      (Equiv.subtypeEquivRight
        (fun i : Fin width => by simp [not_or])))).trans
    (Equiv.sumCompl (fun i : Fin width =>
      i = first ∨ i = second))

/-- The pivot index equivalence sends `0` to the first pivot. -/
@[simp] theorem pairPivotFullIndexEquiv_inl_zero
    {width : ℕ} (first second : Fin width)
    (hdistinct : first ≠ second) :
    pairPivotFullIndexEquiv first second hdistinct
      (Sum.inl (0 : Fin 2)) = first := by
  simp [pairPivotFullIndexEquiv,
    pairPivotIndexEquiv]

/-- The pivot index equivalence sends `1` to the second pivot. -/
@[simp] theorem pairPivotFullIndexEquiv_inl_one
    {width : ℕ} (first second : Fin width)
    (hdistinct : first ≠ second) :
    pairPivotFullIndexEquiv first second hdistinct
      (Sum.inl (1 : Fin 2)) = second := by
  simp [pairPivotFullIndexEquiv,
    pairPivotIndexEquiv]

/-- The pivot index equivalence sends the other indices to the survivors. -/
@[simp] theorem pairPivotFullIndexEquiv_inr
    {width : ℕ} (first second : Fin width)
    (hdistinct : first ≠ second)
    (i : Fin (width - 2)) :
    pairPivotFullIndexEquiv first second hdistinct
      (Sum.inr i) =
        ((removeTwoEquivOfDistinct
          first second hdistinct).symm i).val := by
  simp [pairPivotFullIndexEquiv]

/-- Deleting one row and the same column from a canonical finite
table is exactly reindexing along the survivor equivalence. -/
theorem eraseOne_square_ofFn
    (width : ℕ) (entry : Fin width → Fin width → ℕ)
    (pivot : Fin width) :
    (List.ofFn fun i : Fin width =>
      (List.ofFn fun j : Fin width =>
        entry i j).eraseIdx pivot.val).eraseIdx pivot.val =
      List.ofFn fun i : Fin (width - 1) =>
        List.ofFn fun j : Fin (width - 1) =>
          entry
            ((removeOneEquivOfIndex pivot).symm i).val
            ((removeOneEquivOfIndex pivot).symm j).val := by
  let survivor : Fin (width - 1) → Fin width :=
    fun i => ((removeOneEquivOfIndex pivot).symm i).val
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
  simp only [hinner, survivor]

/-- The same two-index deletion of rows and columns is canonical
survivor reindexing of a finite square table. -/
theorem eraseTwo_square_ofFn
    (width : ℕ) (entry : Fin width → Fin width → ℕ)
    (first second : Fin width)
    (hdistinct : first ≠ second) :
    eraseTwo
      (List.ofFn fun i : Fin width =>
        eraseTwo
          (List.ofFn fun j : Fin width => entry i j)
          first.val second.val)
      first.val second.val =
      List.ofFn fun i : Fin (width - 2) =>
        List.ofFn fun j : Fin (width - 2) =>
          entry
            ((removeTwoEquivOfDistinct
              first second hdistinct).symm i).val
            ((removeTwoEquivOfDistinct
              first second hdistinct).symm j).val := by
  let survivor : Fin (width - 2) → Fin width :=
    fun i => ((removeTwoEquivOfDistinct
      first second hdistinct).symm i).val
  have houter :
      eraseTwo
        (List.ofFn fun i : Fin width =>
          eraseTwo
            (List.ofFn fun j : Fin width => entry i j)
            first.val second.val)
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
            (List.ofFn fun j : Fin width => entry i j)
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
  simp only [hinner, survivor]

/-- The paid cyclic matrix writer has the exact finite survivor
coordinates needed by the abstract determinant transport theorem. -/
theorem primePowerSchurMatrixProgram_survivorOfFn
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (pivot : Fin width) :
    (primePowerSchurMatrixProgram p a hp ha).run
        (pivot.val, rows) =
      List.ofFn fun i : Fin (width - 1) =>
        List.ofFn fun j : Fin (width - 1) =>
          let row := ((removeOneEquivOfIndex pivot).symm i).val
          let column := ((removeOneEquivOfIndex pivot).symm j).val
          primePowerSchurEntryValue p a hp ha
            (primePowerGramRead rows pivot.val pivot.val)
            (primePowerGramRead rows row pivot.val)
            (primePowerGramRead rows pivot.val column)
            (primePowerGramRead rows row column) := by
  rw [primePowerSchurMatrixProgram_ofFn
    p a width pivot.val hp ha rows hrows pivot.isLt]
  exact eraseOne_square_ofFn width
    (fun i j => primePowerSchurEntryValue p a hp ha
      (primePowerGramRead rows pivot.val pivot.val)
      (primePowerGramRead rows i.val pivot.val)
      (primePowerGramRead rows pivot.val j.val)
      (primePowerGramRead rows i.val j.val)) pivot

/-- The paid pair writer has exact two-deletion survivor coordinates. -/
theorem primePowerPairSchurMatrixProgram_survivorOfFn
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (first second : Fin width)
    (hdistinct : first ≠ second) :
    (primePowerPairSchurMatrixProgram p a hp ha).run
        ((first.val, second.val), rows) =
      List.ofFn fun i : Fin (width - 2) =>
        List.ofFn fun j : Fin (width - 2) =>
          let row := ((removeTwoEquivOfDistinct
            first second hdistinct).symm i).val
          let column := ((removeTwoEquivOfDistinct
            first second hdistinct).symm j).val
          primePowerPairSchurEntryValue p a hp ha
            (primePowerGramRead rows first.val first.val)
            (primePowerGramRead rows first.val second.val)
            (primePowerGramRead rows second.val second.val)
            (primePowerGramRead rows row first.val)
            (primePowerGramRead rows row second.val)
            (primePowerGramRead rows first.val column)
            (primePowerGramRead rows second.val column)
            (primePowerGramRead rows row column) := by
  rw [primePowerPairSchurMatrixProgram_ofFn
    p a width first.val second.val hp ha rows hrows
    first.isLt second.isLt]
  exact eraseTwo_square_ofFn width
    (fun i j => primePowerPairSchurEntryValue p a hp ha
      (primePowerGramRead rows first.val first.val)
      (primePowerGramRead rows first.val second.val)
      (primePowerGramRead rows second.val second.val)
      (primePowerGramRead rows i.val first.val)
      (primePowerGramRead rows i.val second.val)
      (primePowerGramRead rows first.val j.val)
      (primePowerGramRead rows second.val j.val)
      (primePowerGramRead rows i.val j.val))
    first second hdistinct

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
