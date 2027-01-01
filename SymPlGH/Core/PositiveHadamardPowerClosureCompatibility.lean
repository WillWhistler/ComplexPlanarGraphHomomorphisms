module

public import SymPlGH.Core.AffinePolynomialClosure
public import PlanarHom.ProductCompatibility

/-!
# Product compatibility at a Hadamard-power closure point

A target in the affine polynomial closure of the positive coordinatewise
powers of a fixed table preserves its zeros and all collisions between
products of source entries. These are exactly the algebraic conditions
used by the costed parallel-edge interpolation compiler.
-/

@[expose] public section

noncomputable section
namespace SymPlGH

variable {I K : Type} [Field K]

/-- Positive coordinatewise powers of one fixed table. The zeroth
power is omitted so source zeros remain zero at every actual point. -/
def positiveHadamardPowers (A : I → K) : Set (I → K) :=
  Set.range (fun n : ℕ => fun i => A i ^ (n + 1))

/-- A coordinate zero in the source remains zero at every point of
the polynomial closure of its positive powers. -/
theorem positiveHadamardClosure_zero
    (A B : I → K)
    (hB : B ∈ polynomialClosure (positiveHadamardPowers A))
    (i : I) (hzero : A i = 0) : B i = 0 := by
  have hp : MvPolynomial.X i ∈
      vanishingPolynomials (positiveHadamardPowers A) := by
    intro x hx
    rcases hx with ⟨n, rfl⟩
    simp [hzero]
  simpa using hB (MvPolynomial.X i) hp

private theorem eval_listMonomial
    (x : I → K) (xs : List I) :
    MvPolynomial.eval x (xs.map MvPolynomial.X).prod =
      (xs.map x).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih]

private theorem list_prod_map_power
    (A : I → K) (xs : List I) (n : ℕ) :
    (xs.map (fun i => A i ^ n)).prod =
      (xs.map A).prod ^ n := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, mul_pow]

/-- Equal source products remain equal at a closure point. The
nonzero and equal-length premises of `Compatible` are stronger than
what this polynomial argument requires. -/
theorem positiveHadamardClosure_compatible
    (A B : I → K)
    (hB : B ∈ polynomialClosure (positiveHadamardPowers A)) :
    PlanarHom.ProductCompatibility.Compatible A B := by
  intro xs ys _ _ _ heq
  let p : MvPolynomial I K :=
    (xs.map MvPolynomial.X).prod -
      (ys.map MvPolynomial.X).prod
  have hp : p ∈ vanishingPolynomials
      (positiveHadamardPowers A) := by
    intro x hx
    rcases hx with ⟨n, rfl⟩
    simp only [p, MvPolynomial.eval_sub,
      eval_listMonomial]
    rw [list_prod_map_power, list_prod_map_power, heq, sub_self]
  have htarget := hB p hp
  simpa only [p, MvPolynomial.eval_sub,
    eval_listMonomial, sub_eq_zero] using htarget

/-- The closure point satisfies the exact product-map premise of the
public binary interpolation reduction. -/
theorem positiveHadamardClosure_hasProductMaps
    (A B : I → K)
    (hB : B ∈ polynomialClosure (positiveHadamardPowers A)) :
    PlanarHom.ProductCompatibility.HasProductMaps A B :=
  PlanarHom.ProductCompatibility.hasProductMaps_of_compatible A B
    (positiveHadamardClosure_compatible A B hB)

end SymPlGH
