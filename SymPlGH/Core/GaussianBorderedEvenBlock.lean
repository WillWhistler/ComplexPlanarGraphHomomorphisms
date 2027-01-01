module

public import SymPlGH.Core.GaussianBorderedForcedAux
public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCupPhysicalMasks
public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilySigma
/-!
# An even occupied bordered chart as an exact Pfaffian block

The local augmented matrix has one row for each occupied physical
mode and every auxiliary mode. When that total is even it becomes an
`EvenSkewBlock` with no inverse, rank, or nonzero-coefficient
assumption. Its Pfaffian is exactly the scalar-free bordered chart
coefficient. This supplies the local blocks consumed by the global
entrywise placement criterion.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian

private theorem pfaffian_finCast
    {K : Type} [Field K]
    {n m : ℕ} (h : n = m)
    (matrix : Matrix (Fin m) (Fin m) K) :
    pfaffian (fun i j : Fin n =>
      matrix (Fin.cast h i) (Fin.cast h j)) =
      pfaffian matrix := by
  cases h
  rfl

/-- The bordered occupied size is twice its half when even. -/
theorem borderedOccupiedSize_twice_half
    {n r : ℕ} (occupied : Finset (Fin n))
    (heven : (occupied.card + r) % 2 = 0) :
    2 * ((occupied.card + r) / 2) =
      occupied.card + r := by
  omega

/-- The local occupied bordered matrix, including every forced
auxiliary index, transported to its certified even dimension. -/
noncomputable def borderedEvenOccupiedBlock
    {K : Type} [Field K]
    {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (occupied : Finset (Fin n))
    (heven : (occupied.card + r) % 2 = 0) :
    EvenSkewBlock K :=
  let hsize := borderedOccupiedSize_twice_half occupied heven
  { pairs := (occupied.card + r) / 2
    matrix := fun i j =>
      borderedOccupiedQuadratic quadratic linear occupied
        (Fin.cast hsize i) (Fin.cast hsize j)
    skew := by
      intro i j
      exact borderedOccupiedQuadratic_skew
        quadratic linear hskew occupied
        (Fin.cast hsize i) (Fin.cast hsize j) }

/-- The block's Pfaffian is the actual local bordered principal
Pfaffian, even in singular and zero cases. -/
theorem borderedEvenOccupiedBlock_pfaffian
    {K : Type} [Field K]
    {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (occupied : Finset (Fin n))
    (heven : (occupied.card + r) % 2 = 0) :
    pfaffian (borderedEvenOccupiedBlock quadratic linear
      hskew occupied heven).matrix =
      pfaffian (borderedOccupiedQuadratic
        quadratic linear occupied) := by
  exact pfaffian_finCast
    (borderedOccupiedSize_twice_half occupied heven)
    (borderedOccupiedQuadratic quadratic linear occupied)

/-- At even total occupied-plus-auxiliary size, the supplied local
coefficient is scalar times the Pfaffian of this exact even block. -/
theorem borderedGaussianCoefficient_eq_scalar_mul_evenBlock
    {K : Type} [Field K]
    {n r : ℕ}
    (scalar : K)
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (hskew : ∀ i j, quadratic j i = -quadratic i j)
    (occupied : Finset (Fin n))
    (heven : (occupied.card + r) % 2 = 0) :
    borderedGaussianCoefficient scalar quadratic linear occupied =
      scalar * pfaffian
        (borderedEvenOccupiedBlock quadratic linear
          hskew occupied heven).matrix := by
  have hnotodd : (occupied.card + r) % 2 ≠ 1 := by
    rw [heven]
    decide
  rw [borderedGaussianCoefficient, ite_eq_right hnotodd]
  rw [borderedEvenOccupiedBlock_pfaffian]

end SymPlGH.Core.Gaussian
