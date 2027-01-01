module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireCoefficientPermutation

/-!
# Principal Pfaffians after selecting an initial run of cups

The coefficientwise first-cup deletion theorem iterates without a
reordering when the selected cups form an initial segment. The result
is the Pfaffian of the original local quadratic matrix on the
remaining, still increasingly ordered modes. This is a checked
multi-cup principal-minor case and an induction template for a
general mask.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The first `selected` canonical cup slots in a collection with
`remaining + selected` slots. -/
def initialCupMask (remaining selected : ℕ) :
    Finset (Fin (remaining + selected)) :=
  Finset.univ.filter (fun pair => pair.val < selected)

/-- The initial cup mask with no selected pairs is empty. -/
@[simp] theorem initialCupMask_zero (remaining : ℕ) :
    initialCupMask remaining 0 = ∅ := by
  simp [initialCupMask]

/-- The initial cup mask with one more selected pair is the first-cup mask of the previous one. -/
theorem initialCupMask_succ
    (remaining selected : ℕ) :
    initialCupMask remaining (selected + 1) =
      firstCupMask (initialCupMask remaining selected) := by
  ext pair
  cases pair using Fin.cases with
  | zero => simp [initialCupMask]
  | succ pair =>
      simp only [initialCupMask, Finset.mem_filter,
        Finset.mem_univ, true_and,
        succ_mem_firstCupMask_iff]
      simp [Fin.val_succ]

/-- The increasing inclusion of the final `2*remaining` modes after
deleting the first `2*selected` modes. -/
def dropInitialModes (remaining selected : ℕ)
    (mode : Fin (2 * remaining)) :
    Fin (2 * (remaining + selected)) :=
  ⟨mode.val + 2 * selected, by omega⟩

/-- Dropping no initial modes is the identity. -/
@[simp] theorem dropInitialModes_zero
    (remaining : ℕ) (mode : Fin (2 * remaining)) :
    dropInitialModes remaining 0 mode = mode := by
  apply Fin.ext
  simp [dropInitialModes]

/-- Every initial run of selected cups contributes exactly the
Pfaffian of the local principal tail in its original increasing order. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_initialCupMask
    {K : Type} [Field K] [CharZero K]
    (remaining selected : ℕ)
    (matrix : Matrix
      (Fin (2 * (remaining + selected)))
      (Fin (2 * (remaining + selected))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix)
        (initialCupMask remaining selected) =
      pfaffian (fun i j : Fin (2 * remaining) =>
        matrix
          (dropInitialModes remaining selected i)
          (dropInitialModes remaining selected j)) := by
  induction selected with
  | zero =>
      simp only [initialCupMask_zero]
      rw [canonicalLocalMatchingIntrinsicCoefficient_empty_eq_pfaffian
        matrix hskew]
      congr 1
  | succ selected ih =>
      let tailMatrix : Matrix
          (Fin (2 * (remaining + selected)))
          (Fin (2 * (remaining + selected))) K :=
        fun i j => matrix i.succ.succ j.succ.succ
      have htailSkew : ∀ i j,
          tailMatrix j i = -tailMatrix i j := by
        intro i j
        exact hskew _ _
      rw [initialCupMask_succ]
      have hfirst :=
        canonicalLocalMatchingIntrinsicCoefficient_firstCup
          matrix hskew (initialCupMask remaining selected)
      calc
        _ = canonicalLocalMatchingIntrinsicCoefficient
              (skewMatrixEdges tailMatrix)
              (initialCupMask remaining selected) := hfirst
        _ = pfaffian (fun i j : Fin (2 * remaining) =>
              tailMatrix
                (dropInitialModes remaining selected i)
                (dropInitialModes remaining selected j)) :=
            ih tailMatrix htailSkew
        _ = pfaffian (fun i j : Fin (2 * remaining) =>
              matrix
                (dropInitialModes remaining (selected + 1) i)
                (dropInitialModes remaining (selected + 1) j)) := by
            congr 1

end SymPlGH.Algorithm.Pfaffian.Gaussian
