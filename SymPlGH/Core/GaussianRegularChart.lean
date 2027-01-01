module

public import SymPlGH.Core.GaussianFockPresentation
public import SymPlGH.Algorithm.Pfaffian.Basic

/-! Occupied principal submatrices of the quadratic matrix of a Gaussian block. -/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Principal submatrix in increasing order of the occupied modes. -/
def occupiedQuadratic
    {K : Type} [Field K] {n : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (occupied : Finset (Fin n)) :
    Matrix (Fin occupied.card) (Fin occupied.card) K :=
  fun i j => quadratic
    (occupied.orderEmbOfFin rfl i)
    (occupied.orderEmbOfFin rfl j)

/-- The occupied principal submatrix of a skew-symmetric quadratic matrix is skew-symmetric. -/
theorem occupiedQuadratic_skew
    {K : Type} [Field K] {n : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (occupied : Finset (Fin n))
    (i j : Fin occupied.card) :
    occupiedQuadratic quadratic occupied j i =
      -occupiedQuadratic quadratic occupied i j :=
  hskew _ _

end SymPlGH.Core.Gaussian
