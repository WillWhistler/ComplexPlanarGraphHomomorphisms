module

public import Mathlib

/-!
# Lemma 15.31 with the numbering adjoined: maps of the numbered tail carried across a letter

For a passage `Pn : K ⊗ Z → Z ⊗ K` of the list wire through a letter `Z` with `Pn^* Pn = 1` and `Pn Pn^* = 1`,
a map `A` of `K ⊗ T` is carried across the letter to the map `Pn^* (1 ⊗ A) Pn` of `K ⊗ (Z ⊗ T)`
(`carryAcross`): the numbers of the tail `T` of a string are moved across its first letter `Z`. This is a
unital homomorphism (`carryAcross_mul`, `carryAcross_one`, additive and linear), it carries `1 ⊗ M` to
`1 ⊗ (1 ⊗ M)` (`carryAcross_one_kron`), and `W ⊗ Y` to the conjugate `Pn^* (1 ⊗ W) Pn` beside `Y`
(`carryAcross_kron_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- **A map of the numbered tail carried across a letter**: `Pn^* (1 ⊗ A) Pn` on `K ⊗ (Z ⊗ T)`. -/
def carryAcross (Pn : Matrix (Z × K) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    Matrix (K × (Z × T)) (K × (Z × T)) ℂ :=
  ((Pnᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
      (((1 : Matrix Z Z ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc Z K T) (Equiv.prodAssoc Z K T)) *
      (Pn ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.prodAssoc K Z T).symm (Equiv.prodAssoc K Z T).symm

variable (Pn : Matrix (Z × K) (K × Z) ℂ)

theorem carryAcross_apply (A : Matrix (K × T) (K × T) ℂ) (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    carryAcross Pn A (k₁, (z, u)) (k₂, (z', u')) =
      ∑ z₁, ∑ k₃, ∑ k₄, star (Pn (z₁, k₃) (k₁, z)) * A (k₃, u) (k₄, u') * Pn (z₁, k₄) (k₂, z') := by
  simp only [carryAcross, submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_comm]

variable {Pn}

theorem carryAcross_mul (hco : Pn * Pnᴴ = 1) (A B : Matrix (K × T) (K × T) ℂ) :
    carryAcross Pn (A * B) = carryAcross Pn A * carryAcross Pn B := by
  unfold carryAcross
  rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc K Z T).symm]
  congr 1
  have h1 : (Pn ⊗ₖ (1 : Matrix T T ℂ)) * (Pnᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix Z Z ℂ) ⊗ₖ (A * B)).submatrix (Equiv.prodAssoc Z K T) (Equiv.prodAssoc Z K T) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc Z K T) (Equiv.prodAssoc Z K T) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc Z K T) (Equiv.prodAssoc Z K T) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h2]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (Pn ⊗ₖ (1 : Matrix T T ℂ)), h1, Matrix.one_mul]

theorem carryAcross_one (hiso : Pnᴴ * Pn = 1) :
    carryAcross Pn (1 : Matrix (K × T) (K × T) ℂ) = 1 := by
  unfold carryAcross
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hiso,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem carryAcross_add (A B : Matrix (K × T) (K × T) ℂ) :
    carryAcross Pn (A + B) = carryAcross Pn A + carryAcross Pn B := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [Matrix.add_apply, carryAcross_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem carryAcross_smul (a : ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    carryAcross Pn (a • A) = a • carryAcross Pn A := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [Matrix.smul_apply, carryAcross_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem carryAcross_zero : carryAcross Pn (0 : Matrix (K × T) (K × T) ℂ) = 0 := by
  have h := carryAcross_smul (Pn := Pn) 0 (0 : Matrix (K × T) (K × T) ℂ)
  rwa [zero_smul, zero_smul] at h

theorem carryAcross_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (K × T) (K × T) ℂ) :
    carryAcross Pn (∑ i ∈ s, A i) = ∑ i ∈ s, carryAcross Pn (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [carryAcross_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, carryAcross_add, ih]

theorem carryAcross_one_kron (hiso : Pnᴴ * Pn = 1) (M : Matrix T T ℂ) :
    carryAcross Pn ((1 : Matrix K K ℂ) ⊗ₖ M) = (1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ M) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  rw [carryAcross_apply]
  have h : ∑ z₁, ∑ k₃, star (Pn (z₁, k₃) (k₁, z)) * Pn (z₁, k₃) (k₂, z') =
      (1 : Matrix (K × Z) (K × Z) ℂ) (k₁, z) (k₂, z') := by
    rw [← hiso, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul]
  have e : ∀ z₁, ∑ k₃, star (Pn (z₁, k₃) (k₁, z)) * M u u' * Pn (z₁, k₃) (k₂, z') =
      M u u' * ∑ k₃, star (Pn (z₁, k₃) (k₁, z)) * Pn (z₁, k₃) (k₂, z') := by
    intro z₁; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, ← Finset.mul_sum, h, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k₁ = k₂ <;> by_cases hz : z = z' <;> simp [hk, hz]

theorem conj_one_kron_apply (W : Matrix K K ℂ) (k₁ k₂ : K) (z z' : Z) :
    (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) (k₁, z) (k₂, z') =
      ∑ z₁, ∑ k₃, ∑ k₄, star (Pn (z₁, k₃) (k₁, z)) * W k₃ k₄ * Pn (z₁, k₄) (k₂, z') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, Finset.sum_mul]
  have e : ∀ x : K, ∑ x₁ : Z, ∑ i : K, star (Pn (x₁, i) (k₁, z)) * ((if x₁ = z₁ then 1 else 0) * W i x) *
      Pn (z₁, x) (k₂, z') = ∑ i, star (Pn (z₁, i) (k₁, z)) * W i x * Pn (z₁, x) (k₂, z') := by
    intro x
    rw [Finset.sum_eq_single z₁ (fun z₂ _ h => by simp [h]) (by simp)]
    simp
  simp only [e]
  exact Finset.sum_comm

theorem carryAcross_kron_apply (W : Matrix K K ℂ) (Y : Matrix T T ℂ) (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    carryAcross Pn (W ⊗ₖ Y) (k₁, (z, u)) (k₂, (z', u')) =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) (k₁, z) (k₂, z') * Y u u' := by
  rw [carryAcross_apply, conj_one_kron_apply]
  simp only [kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => ?_
  ring

end SymPlGH.Paper.Section15Steps
