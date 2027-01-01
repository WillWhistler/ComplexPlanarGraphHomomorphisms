module

public import SymPlGH.Core.KrausChannelSpatial

/-!
# Fix the phase on an invariant uniform line

A unitary preserving the outer product of the uniform
vector has a representative fixing that vector exactly.
The change of phase preserves unitary conjugation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local notation "η" => (1 : I → ℂ)
local notation "E" => Matrix.vecMulVec η (star η)

/-- A uniform-line phase can be absorbed into the implementing
unitary, with its action on every matrix unchanged. -/
theorem exists_unitary_fixing_uniform (W : Matrix I I ℂ) (iso : Wᴴ*W = 1)
    (coiso : W*Wᴴ = 1) (fixed : W*E*Wᴴ = E) :
    ∃ V : Matrix I I ℂ, Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧ V *ᵥ η = η ∧
      ∀ X : Matrix I I ℂ, V*X*Vᴴ = W*X*Wᴴ := by
  let v := W *ᵥ η
  have outer : Matrix.vecMulVec v (star v) = E := by
    calc
      _ = W * E * Wᴴ := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]
      _ = _ := fixed
  let k : I := Classical.choice ‹Nonempty I›
  have row (i : I) : v i * star (v k) = 1 := by
    have h := congrArg (fun X : Matrix I I ℂ => X i k) outer
    simpa only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.one_apply, star_one, mul_one] using h
  have unit : star (v k) * v k = 1 := by rw [mul_comm, row k]
  let V := star (v k) • W
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · simp only [V, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, iso, unit, one_smul]
  · simp only [V, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, coiso, row k, one_smul]
  · change (star (v k) • W) *ᵥ η = η
    rw [Matrix.smul_mulVec]
    funext i
    change star (v k) * v i = 1
    rw [mul_comm, row]
  · intro X
    simp only [V, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, row k, one_smul]

end SymPlGH.CopyPartition
