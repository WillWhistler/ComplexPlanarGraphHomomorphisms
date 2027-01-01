module

public import SymPlGH.Core.TwoCurrentChartRestriction

/-!
# Restrict a cable along its transported projectors

The original cable intertwines the two occupied projections.
Its ordinary restriction is unitary between the selected charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open scoped Classical Matrix Kronecker

variable {D H G : Type} [Fintype D] [Fintype H] [Fintype G]
  [DecidableEq D] [DecidableEq H] [DecidableEq G]

local notation "Id" => (1 : Matrix D D ℂ)

/-- Transport of the occupied projection supplies the support
condition for restriction, with the same original inclusion
slides for the cable and its adjoint. -/
theorem restrictBetweenCurrentCharts_of_projection
    (J K : Matrix H G ℂ) (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (V : Matrix (H × D) (D × H) ℂ) (vIso : Vᴴ * V = 1)
    (transport : V * (Id ⊗ₖ (J * Jᴴ)) = ((K * Kᴴ) ⊗ₖ Id) * V) :
    let beta := restrictBetweenCurrentCharts J K V
    V * (Id ⊗ₖ J) = (K ⊗ₖ Id) * beta ∧ betaᴴ * beta = 1 ∧ beta * betaᴴ = 1 ∧
      Vᴴ * (K ⊗ₖ Id) = (Id ⊗ₖ J) * betaᴴ := by
  let L := Id ⊗ₖ J
  let W := K ⊗ₖ Id
  have keep : (Id ⊗ₖ (J * Jᴴ)) * L = L := by
    simp only [L,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,jIso,Matrix.mul_one]
  have rightRange : W * Wᴴ = (K * Kᴴ) ⊗ₖ Id := by
    simp only [W,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one]
  have through : V * L = (W * Wᴴ) * (V * L) := by
    calc
      _ = V * ((Id ⊗ₖ (J * Jᴴ)) * L) := by rw [keep]
      _ = _ := by rw [← Matrix.mul_assoc V,transport,← rightRange,Matrix.mul_assoc]
  apply restrictBetweenCurrentCharts_unitary J K jIso kIso V vIso
  intro x
  refine ⟨(Wᴴ * (V * L)) *ᵥ x,?_⟩
  simp only [Matrix.mulVec_mulVec]
  simpa only [Matrix.mul_assoc] using congrArg (fun T => T *ᵥ x) through

end SymPlGH.CopyPartition
