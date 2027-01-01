module

public import SymPlGH.Algebra.SuperStar.StarCorner
public import SymPlGH.Core.FrobeniusPointAdjoint

/-!
# A special dagger Frobenius matrix algebra is a finite `*`-superalgebra (Lemmas 15.21 and 15.17)

See Lemmas 15.21 and 15.17.

Let `M : Matrix (Fin n) (Fin n × Fin n) ℂ` and `u` satisfy the special dagger Frobenius equations with
the identity as support (`SpecialDaggerFrobeniusMatrix M u 1`), let the parity `γ` be a self-adjoint
involution with `γ M = M (γ ⊗ γ)` and `γ u = u`, and let the counit `z ↦ ⟨u, z⟩` be an ordinary trace.
Then `ℂ^n` with the product `M`, the unit `u`, the parity `γ` and the star `x* = (L_x)ᴴ u` (the point
adjoint of `Core/FrobeniusPointAdjoint`) is a `FinSuperStarAlgebra` (`ofFrobenius`):
* `L_{x*} = (L_x)ᴴ` and `x** = x` are `frobeniusLeftAction_adjoint_point` and `frobeniusPointAdjoint_double`;
* `(x y)* = y* x*` since `L_{xy} = L_x L_y`;
* the form is automatic: `τ(x* y) = ⟨u, (L_x)ᴴ y⟩ = ⟨L_x u, y⟩ = ⟨x, y⟩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {n : ℕ}

/-- A vector as a one-column matrix. -/
def colOf (v : Fin n → ℂ) : Matrix (Fin n) Unit ℂ := Matrix.of fun i _ => v i

/-- Inserting `a` as a left tensor factor sends `y` to `a ⊗ y`. -/
theorem insertLeftUnit_mulVec (a y : Fin n → ℂ) :
    insertLeftUnit (colOf a) *ᵥ y = vecTensor a y := by
  funext ⟨p, q⟩
  simp [insertLeftUnit, colOf, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor]

/-- Inserting `a` as a right tensor factor sends `y` to `y ⊗ a`. -/
theorem insertRightUnit_mulVec (a y : Fin n → ℂ) :
    insertRightUnit (colOf a) *ᵥ y = vecTensor y a := by
  funext ⟨p, q⟩
  simp [insertRightUnit, colOf, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor,
    mul_comm]

/-- The Frobenius left action of `a` on `y` is the multiplication `M` applied to `a ⊗ y`. -/
theorem leftAction_mulVec (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (a y : Fin n → ℂ) :
    frobeniusLeftAction M (colOf a) *ᵥ y = M *ᵥ vecTensor a y := by
  rw [frobeniusLeftAction, ← mulVec_mulVec, insertLeftUnit_mulVec]

/-- Multiplying the first pair of a triple tensor applies the matrix to the first two factors. -/
theorem multiplyFirstPair_mulVec (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (x y z : Fin n → ℂ) :
    multiplyFirstPair M *ᵥ vecTensor x (vecTensor y z) = vecTensor (M *ᵥ vecTensor x y) z := by
  funext ⟨a, c⟩
  simp only [multiplyFirstPair, mulVec, dotProduct, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
    vecTensor, Fintype.sum_prod_type, id_eq, Equiv.prodAssoc_symm_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single c (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- Multiplying a column matrix by `A` gives the column of `A *ᵥ v`. -/
theorem mul_colOf {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    A * colOf v = colOf (A *ᵥ v) := by
  ext i j; simp [colOf, mulVec, dotProduct, Matrix.mul_apply]

/-- Forming the column matrix of a vector is injective. -/
theorem colOf_injective : Function.Injective (colOf (n := n)) := fun a b h => by
  funext i; exact congrFun (congrFun h i) ()

section Frobenius

variable (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ)
  (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1)

/-- The left multiplication by a vector. -/
abbrev leftOf (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := frobeniusLeftAction M (colOf x)

/-- The star `x* = (L_x)ᴴ u`. -/
def frobStar (x : Fin n → ℂ) : Fin n → ℂ := (leftOf M x)ᴴ *ᵥ u

include laws

/-- The Frobenius multiplication is associative. -/
theorem frob_assoc (x y z : Fin n → ℂ) :
    M *ᵥ vecTensor (M *ᵥ vecTensor x y) z = M *ᵥ vecTensor x (M *ᵥ vecTensor y z) := by
  have h := congrArg (· *ᵥ vecTensor x (vecTensor y z)) laws.assoc
  simp only [← mulVec_mulVec, multiplyFirstPair_mulVec, kron_mulVec_vecTensor, one_mulVec] at h
  exact h

/-- The Frobenius unit is a left unit. -/
theorem frob_unit_left (x : Fin n → ℂ) : M *ᵥ vecTensor u x = x := by
  have h := congrArg (· *ᵥ x) laws.leftUnit
  simpa only [← mulVec_mulVec, insertLeftUnit_mulVec, one_mulVec] using h

/-- The Frobenius unit is a right unit. -/
theorem frob_unit_right (x : Fin n → ℂ) : M *ᵥ vecTensor x u = x := by
  have h := congrArg (· *ᵥ x) laws.rightUnit
  simpa only [← mulVec_mulVec, insertRightUnit_mulVec, one_mulVec] using h

/-- The left regular representation of the Frobenius algebra is multiplicative. -/
theorem frob_left_mul (x y : Fin n → ℂ) :
    leftOf M (M *ᵥ vecTensor x y) = leftOf M x * leftOf M y :=
  FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [← mulVec_mulVec, leftAction_mulVec, leftAction_mulVec, leftAction_mulVec,
      frob_assoc M u laws]

/-- The left regular representation sends the Frobenius star to the conjugate transpose. -/
theorem frob_left_star (x : Fin n → ℂ) : leftOf M (frobStar M u x) = (leftOf M x)ᴴ := by
  have h := frobeniusLeftAction_adjoint_point (colOf x) laws conjTranspose_one (Matrix.one_mul M)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
  rw [frobeniusPointAdjoint, mul_colOf] at h
  exact h

/-- The Frobenius star is an involution. -/
theorem frob_star_star (x : Fin n → ℂ) : frobStar M u (frobStar M u x) = x := by
  have h := frobeniusPointAdjoint_double (colOf x) laws conjTranspose_one (Matrix.one_mul M)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
  simp only [frobeniusPointAdjoint, mul_colOf, Matrix.one_mul] at h
  exact colOf_injective h

omit laws in
/-- The tensor product is additive over finite sums in its left factor. -/
theorem vecTensor_finsum_left {m : ℕ} (f : Fin n → Fin n → ℂ) (w : Fin m → ℂ) :
    vecTensor (∑ i, f i) w = ∑ i, vecTensor (f i) w := by
  funext ij; simp [vecTensor, Finset.sum_apply, Finset.sum_mul]

omit laws in
/-- The left multiplication matrix of `x` is the linear combination of those of the basis vectors
    with the coordinates of `x`. -/
theorem frob_left_sum (x : Fin n → ℂ) :
    leftOf M x = ∑ i, x i • leftOf M (Pi.single i 1) :=
  FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [leftAction_mulVec, sum_mulVec]
    conv_lhs => rw [FinSuperStarAlgebra.vec_eq_sum_single x]
    rw [vecTensor_finsum_left, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, leftAction_mulVec, vecTensor_smul_left, mulVec_smul]

/-- The matrix of the star: `x* = st (conj x)`. -/
def frobSt : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => frobStar M u (Pi.single i 1) j

omit laws in
/-- The Frobenius star is a fixed matrix applied to the complex conjugate vector. -/
theorem frobStar_eq (x : Fin n → ℂ) : frobStar M u x = frobSt M u *ᵥ star x := by
  unfold frobStar
  rw [frob_left_sum M x, conjTranspose_sum, sum_mulVec]
  funext j
  simp only [Finset.sum_apply, conjTranspose_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, frobSt,
    mulVec, dotProduct, Matrix.of_apply, Pi.star_apply, frobStar]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Frobenius

section FrobeniusParity

variable (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ) (γ : Matrix (Fin n) (Fin n) ℂ)
  (hγγ : γ * γ = 1) (hγM : γ * M = M * (γ ⊗ₖ γ))

/-- If the multiplication matrix is graded, the grading of a product is the product of the
    gradings. -/
theorem frob_γ_mul (x y : Fin n → ℂ) (hγM : γ * M = M * (γ ⊗ₖ γ)) :
    γ *ᵥ (M *ᵥ vecTensor x y) = M *ᵥ vecTensor (γ *ᵥ x) (γ *ᵥ y) := by
  rw [mulVec_mulVec, hγM, ← mulVec_mulVec, kron_mulVec_vecTensor]

/-- For a graded multiplication matrix and an involutive grading, the left multiplication matrix of
    `γ x` is the conjugate of that of `x` by `γ`. -/
theorem frob_left_γ (x : Fin n → ℂ) (hγγ : γ * γ = 1) (hγM : γ * M = M * (γ ⊗ₖ γ)) :
    leftOf M (γ *ᵥ x) = γ * leftOf M x * γ :=
  FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [leftAction_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, leftAction_mulVec,
      frob_γ_mul M γ x _ hγM]
    simp only [mulVec_mulVec, hγγ, one_mulVec]

end FrobeniusParity

/-- **A special dagger Frobenius matrix algebra with an even parity and an ordinary trace counit is a
finite `*`-superalgebra** (Lemmas 15.21 and 15.17). -/
def ofFrobenius (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ) (γ : Matrix (Fin n) (Fin n) ℂ)
    (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγγ : γ * γ = 1) (hγh : γᴴ = γ)
    (hγM : γ * M = M * (γ ⊗ₖ γ)) (hγu : γ *ᵥ u = u)
    (htr : ∀ x y, star u ⬝ᵥ (M *ᵥ vecTensor x y) = star u ⬝ᵥ (M *ᵥ vecTensor y x)) :
    FinSuperStarAlgebra where
  N := n
  γ := γ
  m := M
  u := u
  st := frobSt M u
  γ_invol := hγγ
  γ_herm := hγh
  assoc := frob_assoc M u laws
  unit_left := frob_unit_left M u laws
  unit_right := frob_unit_right M u laws
  even x y := frob_γ_mul M γ x y hγM
  star_mul x y := by
    rw [← frobStar_eq, ← frobStar_eq, ← frobStar_eq]
    show (leftOf M (M *ᵥ vecTensor x y))ᴴ *ᵥ u = _
    rw [frob_left_mul M u laws, conjTranspose_mul, ← mulVec_mulVec, ← frob_left_star M u laws y,
      leftAction_mulVec]
    rfl
  star_star x := by rw [← frobStar_eq, ← frobStar_eq, frob_star_star M u laws]
  star_even x := by
    rw [← frobStar_eq, ← frobStar_eq, frobStar, frobStar, frob_left_γ M γ x hγγ hγM,
      conjTranspose_mul, conjTranspose_mul, hγh]
    simp only [← mulVec_mulVec, hγu]
  trace := htr
  form x y := by
    rw [← frobStar_eq, ← leftAction_mulVec]
    show star u ⬝ᵥ (leftOf M (frobStar M u x) *ᵥ y) = _
    rw [frob_left_star M u laws, dotProduct_mulVec, ← star_mulVec, leftAction_mulVec,
      frob_unit_right M u laws]

end SymPlGH.Algebra.SuperStar
