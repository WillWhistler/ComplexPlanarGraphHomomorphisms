module

public import SymPlGH.Core.AffineTorusPowerRelations
public import SymPlGH.Core.PositivePowerPolynomialIrreducible
public import SymPlGH.Core.PositivePowerTopFace

/-!
# Torus relations of a positive spectral projection

The positive spectral powers, followed by a polynomial map, have
an irreducible affine image containing both the exponent-zero
table and its limit at the largest normalized eigenvalue. A
uniformly torsion character on the source closures has the same
value at both tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

/-- A torus relation from a positive power polynomial map. -/
theorem torusCharacter_div_eq_one_of_positivePowerPolynomialMap
    (a : J → K) (ρ : J → ℝ) (embed : K →+* ℂ)
    (read : ∀ j, embed (a j) = (ρ j : ℂ))
    (positive : ∀ j, 0 < ρ j) (bounded : ∀ j, ρ j ≤ 1)
    (coordinate : I → MvPolynomial J K) (source : Set (I → K))
    (samples : ∀ n : ℕ,
      polynomialTupleMap coordinate (fun j => a j ^ (n+1)) ∈ polynomialClosure source)
    (numerator denominator : I → Kˣ)
    (atZero : polynomialTupleMap coordinate (fun _ => 1) = fun i => (numerator i : K))
    (atTop : polynomialTupleMap coordinate (fun j => if a j = 1 then 1 else 0) =
      fun i => (denominator i : K))
    (e : I → ℤ) {n : ℕ} (nPositive : 0 < n)
    (uniform : ∀ x : I → Kˣ, (fun i => (x i : K)) ∈ source → torusCharacter e x ^ n = 1) :
    torusCharacter e (numerator / denominator) = 1 := by
  let : TopologicalSpace (J → K) := affinePolynomialTopology J K
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let powers := positiveHadamardPowers a
  let T := polynomialClosure powers
  let φ := polynomialTupleMap coordinate
  have irreducible : IsIrreducible (φ '' T) :=
    (positiveHadamardPowerClosure_isIrreducible a ρ embed read positive).image φ
      (polynomialTupleMap_continuous coordinate).continuousOn
  have inside : φ '' T ⊆ polynomialClosure source := by
    intro x hx
    have h := polynomialTupleMap_closure_image coordinate powers hx
    rw [← polynomialClosure_idempotent source]
    apply polynomialClosure_mono _ h
    rintro y ⟨_, ⟨n, rfl⟩, rfl⟩
    exact samples n
  have atZeroMem : (fun _ : J => (1 : K)) ∈ T := by
    change _ ∈ polynomialClosure (positiveHadamardPowers a)
    rw [positiveHadamardPowerClosure_eq_powerClosure a ρ embed read positive]
    exact subset_polynomialClosure _ ⟨0, funext fun j => pow_zero (a j)⟩
  have atTopMem : (fun j => if a j = 1 then (1 : K) else 0) ∈ T :=
    unitIndicator_mem_positiveHadamardPowerClosure a ρ embed read positive bounded
  have same := torusCharacter_eq_of_affineIrreducible (φ '' T) irreducible e nPositive
    (fun x hx => torusCharacter_pow_eq_one_of_mem_polynomialClosure source e n uniform x (inside hx))
    numerator denominator ⟨_, atZeroMem, atZero⟩ ⟨_, atTopMem, atTop⟩
  rw [map_div, same, div_self']

end SymPlGH
