module

public import SymPlGH.Core.RestrictedProbePassageUnitary

/-!
# Restrict a whole passage between two occupied current charts

The current charts can differ at the two ends of a carrier.
The original cable and its adjoint recover the two charted maps
with their original orders and no change of normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {H G D : Type*} [Fintype H] [Fintype G] [Fintype D] [DecidableEq D]

/-- Compress a transport with its two possibly different current
charts. The carrier index always passes through as a whole. -/
def restrictBetweenCurrentCharts (J K : Matrix H G ℂ) (V : Matrix (H × D) (D × H) ℂ) :
    Matrix (G × D) (D × G) ℂ :=
  (K ⊗ₖ (1 : Matrix D D ℂ))ᴴ * (V * ((1 : Matrix D D ℂ) ⊗ₖ J))

variable [DecidableEq H] [DecidableEq G]

/-- The compression is a unitary when the original cable takes
every input in the source chart into the target chart. Its exposed
map and its inverse are restrictions of the actual two-rail cable. -/
theorem restrictBetweenCurrentCharts_unitary
    (J K : Matrix H G ℂ) (jIso : Jᴴ*J = 1) (kIso : Kᴴ*K = 1)
    (V : Matrix (H × D) (D × H) ℂ) (vIso : Vᴴ*V = 1)
    (support : ∀ v : D × G → ℂ, ∃ w : G × D → ℂ,
      V *ᵥ (((1 : Matrix D D ℂ) ⊗ₖ J) *ᵥ v) =
        (K ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ w) :
    let beta := restrictBetweenCurrentCharts J K V
    V * ((1 : Matrix D D ℂ) ⊗ₖ J) = (K ⊗ₖ (1 : Matrix D D ℂ)) * beta ∧
      betaᴴ * beta = 1 ∧ beta * betaᴴ = 1 ∧
      Vᴴ * (K ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ J) * betaᴴ := by
  let L := (1 : Matrix D D ℂ) ⊗ₖ J
  let R := K ⊗ₖ (1 : Matrix D D ℂ)
  let B := restrictBetweenCurrentCharts J K V
  have lIso : Lᴴ * L = 1 := by
    rw [show L = (1 : Matrix D D ℂ) ⊗ₖ J from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, jIso, Matrix.one_kronecker_one]
  have rIso : Rᴴ * R = 1 := by
    rw [show R = K ⊗ₖ (1 : Matrix D D ℂ) from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, kIso, Matrix.one_kronecker_one]
  have slide : V * L = R * B := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨w,form⟩ := support v
    change V *ᵥ (L *ᵥ v) = R *ᵥ w at form
    change (V * L) *ᵥ v = (R * (Rᴴ * (V * L))) *ᵥ v
    simp only [← Matrix.mulVec_mulVec, form]
    rw [Matrix.mulVec_mulVec w Rᴴ R, rIso, Matrix.one_mulVec]
  have bIso : Bᴴ * B = 1 := by
    calc
      _ = (R*B)ᴴ * (R*B) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ,
        ← Matrix.mul_assoc Rᴴ, rIso, Matrix.one_mul]
      _ = (V*L)ᴴ * (V*L) := by rw [slide]
      _ = 1 := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Lᴴ,
        ← Matrix.mul_assoc Vᴴ, vIso, Matrix.one_mul, lIso]
  have bCoiso : B * Bᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm D G)).mp bIso
  refine ⟨slide,bIso,bCoiso,?_⟩
  calc
    Vᴴ * R = Vᴴ * (R * B) * Bᴴ := by
      rw [Matrix.mul_assoc Vᴴ, Matrix.mul_assoc R, bCoiso, Matrix.mul_one]
    _ = L * Bᴴ := by rw [← slide, ← Matrix.mul_assoc Vᴴ, vIso, Matrix.one_mul]

end SymPlGH.CopyPartition
