module

public import SymPlGH.Problem.PrimeIsingAmplitudeBlock

/-!
# Uniform Laurent grids from one prime sample

Equal row and column cap values force the two amplitude vectors
of a positive Ising chart to be constant. Distinct rational primes
separate all integer exponent vectors. The chart of the prime
sample then determines the same grid coordinates at every unit tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom
open scoped Classical BigOperators

variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y] {d : ℕ}

omit [Fintype X] in
private theorem primeTensor_amplitude_constant
    (E : (X × Boolean.Cube d) → (Y × Boolean.Cube d) → J → Multiplicative ℤ)
    (x₀ : X) (y₀ : Y) (a : X → ℝ) (b : Y → ℝ) (rho : Fin d → ℝ)
    (positiveB : ∀ y, 0 < b y) (positiveRho : ∀ i, 0 < rho i)
    (read : ∀ x y s t, realPrimeCharacter J (E (x,s) (y,t)) = a x * b y * Boolean.tensor rho s t)
    (row : ∀ x : X,
      (∑ y : Y × Boolean.Cube d, realPrimeCharacter J (E (x,fun _ => false) y)) =
        (∑ y : Y × Boolean.Cube d, realPrimeCharacter J (E (x₀,fun _ => false) y))) :
    ∀ x : X, a x = a x₀ := by
  let moment := (∑ y, b y) * ∏ i, (1 + rho i)
  have live : moment ≠ 0 := ne_of_gt (mul_pos
    (Finset.sum_pos' (fun y _ => (positiveB y).le) ⟨y₀, Finset.mem_univ _, positiveB y₀⟩)
    (Finset.prod_pos (fun i _ => by linarith [positiveRho i])))
  have cap (x : X) :
      (∑ y : Y × Boolean.Cube d, realPrimeCharacter J (E (x,fun _ => false) y)) =
        a x * moment := by
    rw [Fintype.sum_prod_type]
    simp only [read, ← Finset.mul_sum, Boolean.tensor_row_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  intro x
  apply mul_right_cancel₀ live
  simpa only [cap] using row x

/-- In a positive classified sample, uniform caps remove both
outer weights. One sample at rational independent primes reads
all the exponents and hence fixes the grid on the entire torus. -/
theorem exists_pureLaurentGrid_of_constantPrimeSample
    (E : (X × Boolean.Cube d) → (Y × Boolean.Cube d) → J → Multiplicative ℤ)
    (x₀ : X) (y₀ : Y) (a : X → ℝ) (b : Y → ℝ) (rho : Fin d → ℝ)
    (positiveA : ∀ x, 0 < a x) (positiveB : ∀ y, 0 < b y)
    (positiveRho : ∀ i, 0 < rho i)
    (read : ∀ x y s t, realPrimeCharacter J (E (x,s) (y,t)) = a x * b y * Boolean.tensor rho s t)
    (row : ∀ x : X,
      (∑ y : Y × Boolean.Cube d, realPrimeCharacter J (E (x,fun _ => false) y)) =
        (∑ y : Y × Boolean.Cube d, realPrimeCharacter J (E (x₀,fun _ => false) y)))
    (column : ∀ y : Y,
      (∑ x : X × Boolean.Cube d, realPrimeCharacter J (E x (y,fun _ => false))) =
        (∑ x : X × Boolean.Cube d, realPrimeCharacter J (E x (y₀,fun _ => false)))) :
    ∃ (base : J → Multiplicative ℤ) (β : Fin d → J → Multiplicative ℤ),
      (∀ i, realPrimeCharacter J (β i) = rho i) ∧
      ∀ x y s t, E (x,s) (y,t) = base * ∏ j : Fin d, if s j = t j then 1 else β j := by
  have sameA := primeTensor_amplitude_constant E x₀ y₀ a b rho positiveB positiveRho read row
  have reverse (y : Y) (x : X) (s t : Boolean.Cube d) :
      realPrimeCharacter J (E (x,t) (y,s)) = b y * a x * Boolean.tensor rho s t := by
    rw [read, mul_comm (b y), Boolean.tensor_symm]
  have sameB := primeTensor_amplitude_constant (fun y x => E x y) y₀ x₀ b a rho
    positiveA positiveRho reverse column
  obtain ⟨_, _, rhoValue, factor⟩ := rectangularPrimeExponents_of_tensor
    E x₀ y₀ (fun _ => a x₀) (fun _ => b y₀) rho (positiveA x₀).ne' (positiveB y₀).ne'
    (fun x y s t => by rw [read, sameA x, sameB y])
  let zero : Boolean.Cube d := fun _ => false
  let base := E (x₀,zero) (y₀,zero)
  let β (j : Fin d) := E (x₀,zero) (y₀, Boolean.unitBit j) / base
  have left (x : X) : E (x,zero) (y₀,zero) = base := by
    apply realPrimeCharacter_injective J
    simp only [base, read, sameA x, Boolean.tensor_diag, mul_one]
  have right (y : Y) : E (x₀,zero) (y,zero) = base := by
    apply realPrimeCharacter_injective J
    simp only [base, read, sameB y, Boolean.tensor_diag, mul_one]
  refine ⟨base, β, rhoValue, fun x y s t => ?_⟩
  have entry := factor x y s t
  change E (x,s) (y,t) =
    E (x,zero) (y₀,zero) * (E (x₀,zero) (y,zero) / base) *
      ∏ j : Fin d, if s j = t j then 1 else β j at entry
  simpa only [left, right, div_self', mul_one] using entry

end SymPlGH.GHStatement
