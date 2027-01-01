module

public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeStructuralCertificate
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSwapCoPrefix

/-!
# Finite-type Type Partition after swapping row coordinates

The nonplanar realizable closure permits arbitrary reindexing. A swap
of two row coordinates, fixing the final column coordinate, therefore
preserves realizability. The finite-type structural certificate then
partitions the projective extension classes of the swapped function.
-/

@[expose] public section

namespace SymPlGH.Problem

open CaiChen

/-- Swap two row positions of an `(n+1)`-ary weighted function while
fixing its final column position. -/
def nonplanarRowSwapIndex {n : ℕ}
    (left right : Fin n) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.snoc
    (fun index => Fin.castSucc
      ((Equiv.swap left right) index))
    (Fin.last n)

/-- The weighted function obtained by the physical variable
permutation on its row coordinates. -/
def nonplanarRowSwappedFunction
    {K : Type*} {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (left right : Fin n) :
    (Fin (n + 1) → Fin d) → K :=
  fun assignment =>
    f (assignment ∘ nonplanarRowSwapIndex left right)

/-- Reindexing an extended row along the row swap index swaps the two chosen coordinates and keeps
    the last one. -/
theorem nonplanarRowSwapIndex_snoc
    {d n : ℕ} (left right : Fin n)
    (row : Fin n → Fin d) (colour : Fin d) :
    Fin.snoc row colour ∘
        nonplanarRowSwapIndex left right =
      Fin.snoc (swapTuple left right row) colour := by
  funext index
  cases index using Fin.lastCases with
  | last => simp [nonplanarRowSwapIndex]
  | cast index =>
      simp [nonplanarRowSwapIndex, swapTuple,
        Function.comp_def]

/-- The row-swapped function at an extended row is the original function at the extended swapped
    row. -/
@[simp] theorem nonplanarRowSwappedFunction_snoc
    {K : Type*} {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (left right : Fin n)
    (row : Fin n → Fin d) (colour : Fin d) :
    nonplanarRowSwappedFunction f left right
        (Fin.snoc row colour) =
      f (Fin.snoc (swapTuple left right row)
        colour) := by
  simp only [nonplanarRowSwappedFunction,
    nonplanarRowSwapIndex_snoc]

end SymPlGH.Problem
