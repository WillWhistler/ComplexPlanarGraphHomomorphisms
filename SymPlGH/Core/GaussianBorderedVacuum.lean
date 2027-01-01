module

public import SymPlGH.Core.GaussianBorderedChart

/-!
# Vacuum vanishing for positive auxiliary rank

For a bordered pure-spinor chart, auxiliary modes have no pairings
with each other. If no physical mode is occupied, the selected
matrix is zero. Thus every positive auxiliary rank has zero vacuum
coefficient, regardless of parity and without inverting a matrix.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Statement

/-- The bordered quadratic on the empty occupation is zero. -/
theorem borderedOccupiedQuadratic_empty_eq_zero
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K) :
    borderedOccupiedQuadratic quadratic linear
      (∅ : Finset (Fin n)) = 0 := by
  funext i j
  cases i using Fin.addCases with
  | left i => exact i.elim0
  | right i =>
      cases j using Fin.addCases with
      | left j => exact j.elim0
      | right j =>
          change borderedQuadratic
            (occupiedQuadratic quadratic
              (∅ : Finset (Fin n)))
            (fun x a => linear
              ((∅ : Finset (Fin n)).orderEmbOfFin rfl x) a)
            (Fin.natAdd 0 i) (Fin.natAdd 0 j) = 0
          simp only [borderedQuadratic, Finset.card_empty,
            Fin.addCases_right]

end SymPlGH.Core.Gaussian
