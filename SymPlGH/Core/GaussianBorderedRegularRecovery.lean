module

public import SymPlGH.Core.GaussianBorderedChart

/-!
# Regular Gaussian chart as the zero-auxiliary border

The bordered coefficient formula specializes to the
regular coefficient formula when no auxiliary linear forms are
supplied. This is a coordinate-level comparison only. It does not
change the regular palette's table equations or cup convention.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Statement

/-- Without auxiliary modes the bordered occupied quadratic is the occupied submatrix. -/
theorem borderedOccupiedQuadratic_zeroAux_eq
    {K : Type} [Field K] {n : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (occupied : Finset (Fin n)) :
    borderedOccupiedQuadratic quadratic
      (fun (_ : Fin n) (aux : Fin 0) => aux.elim0) occupied =
        occupiedQuadratic quadratic occupied := by
  funext i j
  cases i using Fin.addCases with
  | left i =>
      cases j using Fin.addCases with
      | left j =>
          change borderedQuadratic
            (occupiedQuadratic quadratic occupied)
            (fun (_ : Fin occupied.card) (aux : Fin 0) =>
              aux.elim0)
            (Fin.castAdd 0 i) (Fin.castAdd 0 j) =
              occupiedQuadratic quadratic occupied i j
          simp only [borderedQuadratic, Fin.addCases_left]
      | right j => exact j.elim0
  | right i => exact i.elim0

/-- With no auxiliary modes, the bordered Gaussian coefficient is the regular Gaussian coefficient. -/
theorem borderedGaussianCoefficient_zeroAux_eq_regular
    {K : Type} [Field K] {n : ℕ}
    (scalar : K)
    (quadratic : Matrix (Fin n) (Fin n) K)
    (occupied : Finset (Fin n)) :
    borderedGaussianCoefficient scalar quadratic
      (fun (_ : Fin n) (aux : Fin 0) => aux.elim0) occupied =
        if occupied.card % 2 = 1 then 0
        else scalar * pfaffian
          (occupiedQuadratic quadratic occupied) := by
  simp only [borderedGaussianCoefficient,
    Nat.add_zero, borderedOccupiedQuadratic_zeroAux_eq]

end SymPlGH.Core.Gaussian
