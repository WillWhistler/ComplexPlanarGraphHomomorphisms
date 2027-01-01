module

public import SymPlGH.Core.Boolean.BooleanPhaseSum
public import SymPlGH.Problem.Ising.IsingFanFactorization

/-!
# Coordinate Fourier inversion for the fan test

The Boolean transform is a product transform across Ising
coordinates. Its square has the exact scalar given by the
number of assignments to the rectangular boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH SymPlGH.Core
open scoped BigOperators Classical

variable {K : Type*} [Field K] {e n : ℕ}

/-- Multiplying two characters adds their Boolean indices. -/
theorem booleanCharacter_mul (x y t : Fin n → Bool) :
    booleanCharacter (K := K) x t * booleanCharacter t y =
      booleanCharacter (fun i => (x i).xor (y i)) t := by
  rw [booleanCharacter,booleanCharacter,booleanCharacter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> cases t i <;> simp

/-- Orthogonality of the Boolean character matrix. -/
theorem sum_booleanCharacter_comp (x y : Fin n → Bool) :
    (∑ t, booleanCharacter (K := K) x t * booleanCharacter t y) =
      if x = y then (2 : K)^n else 0 := by
  have agree : (∀ i, (x i).xor (y i) = false) ↔ x = y := by
    constructor
    · intro pointwise
      funext i
      specialize pointwise i
      cases hx : x i <;> cases hy : y i <;> simp_all
    · rintro rfl i
      cases x i <;> rfl
  simp_rw [booleanCharacter_mul]
  have sum := sum_booleanCharacter (K := K) (fun i => (x i).xor (y i))
  rw [Fintype.card_fin] at sum
  convert sum using 1
  · congr 1
    ext t
    simp only [Finset.mem_univ]
  · simp only [agree]

end SymPlGH.IsingProbes
