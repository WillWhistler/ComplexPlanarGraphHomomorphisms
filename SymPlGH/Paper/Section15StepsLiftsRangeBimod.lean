module

public import SymPlGH.Paper.Section15StepsListTrace

/-!
# Section 15.11: a bimodule on the range of a projection that commutes with two actions

For an isometry `i : L → Y` whose projection `i i^*` commutes with a left and a right action of the list
algebra on `Y` (commuting with each other and compatible with the adjoint), the compressions
`l(η) = i^* l_Y(η) i`, `r(η) = i^* r_Y(η) i` form a bimodule wire on `L` (`rangeBimod`).

* `IsLeftActionOf.add`, `IsLeftActionOf.smul`, `IsRightActionOf.add`, `IsRightActionOf.smul`;
* `rangeBimod`, `rangeBimod_l`, `rangeBimod_r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {Y : Type} [Fintype Y] [DecidableEq Y]

theorem IsLeftActionOf.add {lX : (F.Tup sort → ℂ) → Matrix Y Y ℂ} (h : IsLeftActionOf sort lX)
    (η η' : F.Tup sort → ℂ) : lX (η + η') = lX η + lX η' := by
  rw [h.expand (η + η'), h.expand η, h.expand η', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, add_smul]

theorem IsLeftActionOf.smul {lX : (F.Tup sort → ℂ) → Matrix Y Y ℂ} (h : IsLeftActionOf sort lX)
    (c : ℂ) (η : F.Tup sort → ℂ) : lX (c • η) = c • lX η := by
  rw [h.expand (c • η), h.expand η, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem IsRightActionOf.add {rX : (F.Tup sort → ℂ) → Matrix Y Y ℂ} (h : IsRightActionOf sort rX)
    (η η' : F.Tup sort → ℂ) : rX (η + η') = rX η + rX η' := by
  rw [h.expand (η + η'), h.expand η, h.expand η', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, add_smul]

theorem IsRightActionOf.smul {rX : (F.Tup sort → ℂ) → Matrix Y Y ℂ} (h : IsRightActionOf sort rX)
    (c : ℂ) (η : F.Tup sort → ℂ) : rX (c • η) = c • rX η := by
  rw [h.expand (c • η), h.expand η, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

variable {L : Type} [Fintype L] [DecidableEq L]

theorem range_slide {i : Matrix Y L ℂ} (hi : iᴴ * i = 1) {A : Matrix Y Y ℂ} (hA : i * iᴴ * A = A * (i * iᴴ)) :
    i * iᴴ * A * i = A * i := by
  rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one]

theorem range_compress_mul {i : Matrix Y L ℂ} (hi : iᴴ * i = 1) (A : Matrix Y Y ℂ) {B : Matrix Y Y ℂ}
    (hB : i * iᴴ * B = B * (i * iᴴ)) : iᴴ * A * i * (iᴴ * B * i) = iᴴ * (A * B) * i := by
  rw [show iᴴ * A * i * (iᴴ * B * i) = iᴴ * A * (i * iᴴ * B * i) by simp only [Matrix.mul_assoc],
    range_slide hi hB]
  simp only [Matrix.mul_assoc]

/-- **The bimodule on the range of a projection** that commutes with a left and a right action. -/
def rangeBimod (i : Matrix Y L ℂ) (hi : iᴴ * i = 1) (lX rX : (F.Tup sort → ℂ) → Matrix Y Y ℂ)
    (hl : IsLeftActionOf sort lX) (hr : IsRightActionOf sort rX) (hcomm : ∀ η η', lX η * rX η' = rX η' * lX η)
    (hla : ∀ η η', (listLeft F sort η)ᴴ = listLeft F sort η' → (lX η)ᴴ = lX η')
    (hra : ∀ η η', (listLeft F sort η)ᴴ = listLeft F sort η' → (rX η)ᴴ = rX η')
    (hPl : ∀ η, i * iᴴ * lX η = lX η * (i * iᴴ)) (hPr : ∀ η, i * iᴴ * rX η = rX η * (i * iᴴ)) :
    BimoduleWire (F.frameMul sort) (F.frameUnit sort) L where
  l η := iᴴ * lX η * i
  r η := iᴴ * rX η * i
  l_add η η' := by rw [hl.add, Matrix.mul_add, Matrix.add_mul]
  r_add η η' := by rw [hr.add, Matrix.mul_add, Matrix.add_mul]
  l_smul c η := by rw [hl.smul, Matrix.mul_smul, Matrix.smul_mul]
  r_smul c η := by rw [hr.smul, Matrix.mul_smul, Matrix.smul_mul]
  l_mul η η' := by
    change iᴴ * lX (F.frameProd sort η η') * i = iᴴ * lX η * i * (iᴴ * lX η' * i)
    rw [hl.mul, range_compress_mul hi _ (hPl η')]
  r_mul η η' := by
    change iᴴ * rX (F.frameProd sort η η') * i = iᴴ * rX η' * i * (iᴴ * rX η * i)
    rw [hr.mul, range_compress_mul hi _ (hPr η)]
  l_unit := by rw [hl.unit, Matrix.mul_one, hi]
  r_unit := by rw [hr.unit, Matrix.mul_one, hi]
  comm η η' := by
    rw [range_compress_mul hi _ (hPr η'), range_compress_mul hi _ (hPl η), hcomm]
  l_adj η η' hη := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hla η η' hη, Matrix.mul_assoc]
  r_adj η η' hη := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hra η η' hη, Matrix.mul_assoc]

section Wrap

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem kron_sum_smul_mid {Z : Type} [Fintype Z] [DecidableEq Z] (f : F.Tup sort → ℂ) (g : F.Tup sort → Matrix Z Z ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ ((∑ a, f a • g a) ⊗ₖ (1 : Matrix B B ℂ)) =
      ∑ a, f a • ((1 : Matrix A A ℂ) ⊗ₖ (g a ⊗ₖ (1 : Matrix B B ℂ))) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_sum_smul_right {Z : Type} [Fintype Z] [DecidableEq Z] (f : F.Tup sort → ℂ) (g : F.Tup sort → Matrix Z Z ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ (∑ a, f a • g a)) =
      ∑ a, f a • ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ g a)) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem IsLeftActionOf.wrap {Z : Type} [Fintype Z] [DecidableEq Z] {l : (F.Tup sort → ℂ) → Matrix Z Z ℂ}
    (h : IsLeftActionOf sort l) :
    IsLeftActionOf sort (fun η => (1 : Matrix A A ℂ) ⊗ₖ (l η ⊗ₖ (1 : Matrix B B ℂ))) where
  expand η := by
    rw [h.expand η, kron_sum_smul_mid]
  mul η η' := by
    rw [h.mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unit := by
    rw [h.unit, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem IsRightActionOf.wrap {Z : Type} [Fintype Z] [DecidableEq Z] {r : (F.Tup sort → ℂ) → Matrix Z Z ℂ}
    (h : IsRightActionOf sort r) :
    IsRightActionOf sort (fun η => (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ r η)) where
  expand η := by
    rw [h.expand η, kron_sum_smul_right]
  mul η η' := by
    rw [h.mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unit := by
    rw [h.unit, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

end Wrap

end SymPlGH.Paper.Section15Steps
