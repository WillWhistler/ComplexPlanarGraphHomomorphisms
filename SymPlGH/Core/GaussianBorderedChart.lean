module

public import SymPlGH.Core.GaussianRegularChart
public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct

/-!
# Supplied bordered Gaussian charts

A pure-spinor chart outside the vacuum patch can be written as a
quadratic exponential wedged with finitely many linear forms. The
occupied coefficient is a Pfaffian of the occupied quadratic block
bordered by those linear columns and a zero auxiliary block. Neither
the quadratic block nor this bordered matrix is assumed invertible.

The table equation below is a supplied exact-presentation resource.
It does not identify a presentation from a palette or assert a global
graded contraction formula. The `variance` and common Fock cups keep
their meaning; a right-shore dual reversal and the Koszul signs are not
accounted for here.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- A quadratic form bordered by linear columns. Physical occupied
indices precede the auxiliary indices. The auxiliary-auxiliary block
is zero, as in a wedge of supplied linear forms. -/
def borderedQuadratic
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K) :
    Matrix (Fin (n + r)) (Fin (n + r)) K :=
  fun i j =>
    Fin.addCases
      (fun x : Fin n =>
        Fin.addCases
          (fun y : Fin n => quadratic x y)
          (fun a : Fin r => linear x a) j)
      (fun a : Fin r =>
        Fin.addCases
          (fun y : Fin n => -linear y a)
          (fun _ : Fin r => 0) j) i

/-- The bordered quadratic matrix of a skew-symmetric quadratic part is skew-symmetric. -/
theorem borderedQuadratic_skew
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (i j : Fin (n + r)) :
    borderedQuadratic quadratic linear j i =
      -borderedQuadratic quadratic linear i j := by
  cases i using Fin.addCases with
  | left i =>
      cases j using Fin.addCases with
      | left j => simpa [borderedQuadratic] using hskew i j
      | right j => simp [borderedQuadratic]
  | right i =>
      cases j using Fin.addCases with
      | left j => simp [borderedQuadratic]
      | right j => simp [borderedQuadratic]

/-- First restrict the physical quadratic rows to the occupied modes,
then add the same fixed auxiliary linear columns. -/
def borderedOccupiedQuadratic
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (occupied : Finset (Fin n)) :
    Matrix (Fin (occupied.card + r))
      (Fin (occupied.card + r)) K :=
  borderedQuadratic (occupiedQuadratic quadratic occupied)
    (fun i a => linear (occupied.orderEmbOfFin rfl i) a)

/-- The occupied principal submatrix of the bordered quadratic matrix is skew-symmetric. -/
theorem borderedOccupiedQuadratic_skew
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (occupied : Finset (Fin n)) (i j : Fin (occupied.card + r)) :
    borderedOccupiedQuadratic quadratic linear occupied j i =
      -borderedOccupiedQuadratic quadratic linear occupied i j := by
  exact borderedQuadratic_skew _ _
    (occupiedQuadratic_skew quadratic hskew occupied) i j

/-- The zero-size convention for an odd bordered matrix is stated
explicitly because the generic normalized permutation formula in
`Pfaffian.Basic` is only intended as a Pfaffian at even size. -/
def borderedGaussianCoefficient
    {K : Type} [Field K] {n r : ℕ}
    (scalar : K)
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (occupied : Finset (Fin n)) : K :=
  if (occupied.card + r) % 2 = 1 then 0
  else scalar * pfaffian
    (borderedOccupiedQuadratic quadratic linear occupied)

/-- With one auxiliary mode the bordered coefficient of the empty set is zero. -/
@[simp] theorem borderedGaussianCoefficient_empty_oneAux
    {K : Type} [Field K] {n : ℕ}
    (scalar : K)
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin 1 → K) :
    borderedGaussianCoefficient scalar quadratic linear
      (∅ : Finset (Fin n)) = 0 := by
  simp [borderedGaussianCoefficient]

end SymPlGH.Core.Gaussian
