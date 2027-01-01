module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot

/-!
# Symmetry of fixed prime-power Schur entry values

The physical cyclic and two-generator writers use canonical numeric
residues. Their individual Schur formulas are symmetric when the
source Gram is symmetric. These identities are the algebraic part of
preserving the separate physical symmetry invariant through an
automatic pivot step.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

def readGram
    (rows : List (List ℕ)) (row column : ℕ) : ℕ :=
  ((rows[row]?.getD [])[column]?.getD 0)

/-- The cyclic Schur correction is unchanged when its two survivor
pairings are swapped. -/
theorem primePowerSchurEntryValue_swap
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c e d : ℕ) :
    primePowerSchurEntryValue p a hp ha b c e d =
      primePowerSchurEntryValue p a hp ha b e c d := by
  unfold primePowerSchurEntryValue
  congr 1
  ring

/-- The symmetric pair-block inverse gives a symmetric correction
even when the pivot determinant is not a unit. The evaluator invokes
the formula only in the unit-determinant branch. -/
theorem primePowerPairSchurEntryValue_swap
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v w z e : ℕ) :
    primePowerPairSchurEntryValue p a hp ha
        b c d u v w z e =
      primePowerPairSchurEntryValue p a hp ha
        b c d w z u v e := by
  unfold primePowerPairSchurEntryValue
  ring_nf

/-- Before deleting the pivot row and column, the cyclic writer's
entry formula is symmetric for every pair of surviving positions. -/
theorem primePowerSchurEntryValue_symmetric
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hsymmetric : PrimePowerSymmetricGramWord rows)
    (pivot row column : ℕ) :
    primePowerSchurEntryValue p a hp ha
        (readGram rows pivot pivot)
        (readGram rows row pivot)
        (readGram rows pivot column)
        (readGram rows row column) =
      primePowerSchurEntryValue p a hp ha
        (readGram rows pivot pivot)
        (readGram rows column pivot)
        (readGram rows pivot row)
        (readGram rows column row) := by
  have hrowPivot := hsymmetric row pivot
  have hcolumnPivot := hsymmetric column pivot
  have hrowColumn := hsymmetric row column
  change readGram rows row pivot =
    readGram rows pivot row at hrowPivot
  change readGram rows column pivot =
    readGram rows pivot column at hcolumnPivot
  change readGram rows row column =
    readGram rows column row at hrowColumn
  rw [hrowPivot, ← hcolumnPivot, hrowColumn]
  exact primePowerSchurEntryValue_swap p a hp ha
    (readGram rows pivot pivot)
    (readGram rows pivot row)
    (readGram rows column pivot)
    (readGram rows column row)

/-- Before deleting the two pivot rows and columns, the pair
writer's eight-residue entry formula is symmetric. -/
theorem primePowerPairSchurEntryValue_symmetric
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hsymmetric : PrimePowerSymmetricGramWord rows)
    (first second row column : ℕ) :
    primePowerPairSchurEntryValue p a hp ha
        (readGram rows first first)
        (readGram rows first second)
        (readGram rows second second)
        (readGram rows row first)
        (readGram rows row second)
        (readGram rows first column)
        (readGram rows second column)
        (readGram rows row column) =
      primePowerPairSchurEntryValue p a hp ha
        (readGram rows first first)
        (readGram rows first second)
        (readGram rows second second)
        (readGram rows column first)
        (readGram rows column second)
        (readGram rows first row)
        (readGram rows second row)
        (readGram rows column row) := by
  have hrowFirst := hsymmetric row first
  have hrowSecond := hsymmetric row second
  have hcolumnFirst := hsymmetric column first
  have hcolumnSecond := hsymmetric column second
  have hrowColumn := hsymmetric row column
  change readGram rows row first =
    readGram rows first row at hrowFirst
  change readGram rows row second =
    readGram rows second row at hrowSecond
  change readGram rows column first =
    readGram rows first column at hcolumnFirst
  change readGram rows column second =
    readGram rows second column at hcolumnSecond
  change readGram rows row column =
    readGram rows column row at hrowColumn
  rw [hrowFirst, hrowSecond,
    ← hcolumnFirst, ← hcolumnSecond, hrowColumn]
  exact primePowerPairSchurEntryValue_swap
    p a hp ha
    (readGram rows first first)
    (readGram rows first second)
    (readGram rows second second)
    (readGram rows first row)
    (readGram rows second row)
    (readGram rows column first)
    (readGram rows column second)
    (readGram rows column row)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
