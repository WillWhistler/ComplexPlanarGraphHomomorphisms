module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreGTensor

/-!
# The Koszul exchange of the two factors of a graded product (Lemma 15.72, Step 8)

For finite `*`-superalgebras `B` and `B'`, the exchange `y ⊗ x ↦ (-1)^{|x||y|} x ⊗ y` of the coordinates of
`B' ⊗ B` with those of `B ⊗ B'`:

* `mat_eq_of_pure`: two matrices on `B ⊗ B'` agreeing on the tensors of homogeneous vectors are equal;
* `prodSwapMat`, `sgnMat_mul_self`, `sgnMat_conjTranspose`: the exchange of the coordinates, and the sign operator
  `(-1)^{|x||y|}`, a self-adjoint involution;
* `koszulSwap`, `koszulSwap_pure`, `koszulSwap_unitary`, `koszulSwap_unitary'`, `gParity_koszulSwap`: **the Koszul
  exchange**, unitary and even;
* `bilin_eq_of_pure`: two bilinear maps on a graded product agreeing on the tensors of homogeneous vectors are equal;
* `koszulSwapN`, `koszulSwapN_pure`, `koszulSwapN_conjTranspose_pure`: the same on the numbered coordinates of the graded products `gTensorAlg B' B` and `gTensorAlg B B'`.

Paper: Lemma 15.72, Step 8 (the product of the two actions, the first with the opposite product); Lemma 15.72(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators Kronecker

variable {B B' : FinSuperStarAlgebra}

/-- Two matrices on the coordinates of `B ⊗ B'` agreeing on the tensors of homogeneous vectors are equal. -/
theorem mat_eq_of_pure {X : Type} (M N : Matrix X (Fin B.N × Fin B'.N) ℂ)
    (h : ∀ (a b : Bool) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ), IsHom B a x → IsHom B' b y →
      M *ᵥ vecTensor x y = N *ᵥ vecTensor x y) : M = N := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  change M *ᵥ v = N *ᵥ v
  induction v using tensor_induction with
  | h0 => simp
  | hadd z w hz hw => rw [mulVec_add, mulVec_add, hz, hw]
  | hpure c a b x y hx hy => rw [mulVec_smul, mulVec_smul, h a b x y hx hy]

variable (B B') in
/-- The exchange of the coordinates of `B' ⊗ B` with those of `B ⊗ B'`. -/
def prodSwapMat : Matrix (Fin B.N × Fin B'.N) (Fin B'.N × Fin B.N) ℂ :=
  Matrix.of fun p q => if q = p.swap then 1 else 0

theorem prodSwapMat_mulVec (v : Fin B'.N × Fin B.N → ℂ) : prodSwapMat B B' *ᵥ v = fun p => v p.swap := by
  funext p
  simp [prodSwapMat, mulVec, dotProduct, Matrix.of_apply]

theorem prodSwapMat_vecTensor (y : Fin B'.N → ℂ) (x : Fin B.N → ℂ) :
    prodSwapMat B B' *ᵥ vecTensor y x = vecTensor x y := by
  rw [prodSwapMat_mulVec]
  funext p
  simp [vecTensor, mul_comm]

theorem prodSwapMat_conjTranspose : (prodSwapMat B B')ᴴ = prodSwapMat B' B := by
  ext q p
  simp only [conjTranspose_apply, prodSwapMat, Matrix.of_apply]
  by_cases h : p = q.swap
  · subst h; simp
  · have h' : ¬ q = p.swap := fun h' => h (by rw [h', Prod.swap_swap])
    simp [h, h']

theorem prodSwapMat_mul_prodSwapMat : prodSwapMat B B' * prodSwapMat B' B = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  change (prodSwapMat B B' * prodSwapMat B' B) *ᵥ v = 1 *ᵥ v
  rw [← mulVec_mulVec, prodSwapMat_mulVec, prodSwapMat_mulVec, one_mulVec]
  funext p
  simp

theorem sgnMat_mul_self : sgnMat B B' * sgnMat B B' = 1 := by
  refine mat_eq_of_pure _ _ fun a b x y hx hy => ?_
  rw [← mulVec_mulVec, sgnMat_mulVec_isHom hx hy, mulVec_smul, sgnMat_mulVec_isHom hx hy, smul_smul, one_mulVec]
  cases a <;> cases b <;> simp

theorem sgnMat_conjTranspose : (sgnMat B B')ᴴ = sgnMat B B' := by
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [sgnMat, conjTranspose_smul, conjTranspose_sub, conjTranspose_add, conjTranspose_one,
    conjTranspose_kronecker, B.γ_herm, B'.γ_herm, h2]

variable (B B') in
/-- **The Koszul exchange** `y ⊗ x ↦ (-1)^{|x||y|} x ⊗ y` from `B' ⊗ B` to `B ⊗ B'`. -/
def koszulSwap : Matrix (Fin B.N × Fin B'.N) (Fin B'.N × Fin B.N) ℂ := prodSwapMat B B' * sgnMat B' B

theorem koszulSwap_pure {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x) (hy : IsHom B' b y) :
    koszulSwap B B' *ᵥ vecTensor y x = (if b && a then -1 else 1 : ℂ) • vecTensor x y := by
  rw [koszulSwap, ← mulVec_mulVec, sgnMat_mulVec_isHom hy hx, mulVec_smul, prodSwapMat_vecTensor]

/-- The Koszul exchange is an isometry. -/
theorem koszulSwap_unitary : (koszulSwap B B')ᴴ * koszulSwap B B' = 1 := by
  rw [koszulSwap, conjTranspose_mul, sgnMat_conjTranspose, prodSwapMat_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (prodSwapMat B' B), prodSwapMat_mul_prodSwapMat, Matrix.one_mul, sgnMat_mul_self]

/-- The Koszul exchange is onto. -/
theorem koszulSwap_unitary' : koszulSwap B B' * (koszulSwap B B')ᴴ = 1 := by
  rw [koszulSwap, conjTranspose_mul, sgnMat_conjTranspose, prodSwapMat_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sgnMat B' B), sgnMat_mul_self, Matrix.one_mul, prodSwapMat_mul_prodSwapMat]

/-- **The Koszul exchange is even.** -/
theorem gParity_koszulSwap : gParity B B' * koszulSwap B B' = koszulSwap B B' * gParity B' B := by
  refine mat_eq_of_pure _ _ fun b a y x hy hx => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, koszulSwap_pure hx hy, mulVec_smul, gParity_mulVec_vecTensor,
    gParity_mulVec_vecTensor, hx, hy, vecTensor_smul_left, vecTensor_smul_right, vecTensor_smul_left,
    vecTensor_smul_right, mulVec_smul, mulVec_smul, koszulSwap_pure hx hy, smul_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  ring

/-- **Two bilinear maps on the graded product `gTensorAlg B B'` agreeing on the tensors of homogeneous vectors are
equal.** -/
theorem bilin_eq_of_pure {V : Type} [AddCommMonoid V] [Module ℂ V]
    (f g : (Fin (gTensorAlg B B').N → ℂ) →ₗ[ℂ] (Fin (gTensorAlg B B').N → ℂ) →ₗ[ℂ] V)
    (h : ∀ (a b a' b' : Bool) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (x' : Fin B.N → ℂ) (y' : Fin B'.N → ℂ),
      IsHom B a x → IsHom B' b y → IsHom B a' x' → IsHom B' b' y' →
      f (ofP B B' (vecTensor x y)) (ofP B B' (vecTensor x' y')) =
        g (ofP B B' (vecTensor x y)) (ofP B B' (vecTensor x' y')))
    (u v : Fin (gTensorAlg B B').N → ℂ) : f u v = g u v := by
  have hadd : ∀ z w : Fin B.N × Fin B'.N → ℂ, ofP B B' (z + w) = ofP B B' z + ofP B B' w := fun _ _ => rfl
  have hsm : ∀ (c : ℂ) (z : Fin B.N × Fin B'.N → ℂ), ofP B B' (c • z) = c • ofP B B' z := fun _ _ => rfl
  have h0 : ofP B B' 0 = 0 := rfl
  rw [← ofP_toP u, ← ofP_toP v]
  generalize toP B B' u = z
  generalize toP B B' v = w
  induction z using tensor_induction with
  | h0 => rw [h0, map_zero, map_zero]
  | hadd z z' hz hz' => rw [hadd, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz, hz']
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => rw [h0, map_zero, map_zero]
    | hadd w w' hw hw' => rw [hadd, map_add, map_add, hw, hw']
    | hpure c' a' b' x' y' hx' hy' =>
      rw [hsm, hsm, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        h a b a' b' x y x' y' hx hy hx' hy']

variable (B B') in
/-- **The Koszul exchange on the numbered coordinates**, from `gTensorAlg B' B` to `gTensorAlg B B'`. -/
def koszulSwapN : Matrix (Fin (gTensorAlg B B').N) (Fin (gTensorAlg B' B).N) ℂ :=
  (koszulSwap B B').submatrix (gTensorE B B').symm (gTensorE B' B).symm

theorem koszulSwapN_mulVec_ofP (v : Fin B'.N × Fin B.N → ℂ) :
    koszulSwapN B B' *ᵥ ofP B' B v = ofP B B' (koszulSwap B B' *ᵥ v) := by
  rw [koszulSwapN, Matrix.submatrix_mulVec_equiv]
  have h : ofP B' B v ∘ (gTensorE B' B).symm.symm = v := by
    funext q
    simp only [ofP, Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [h]
  rfl

theorem koszulSwapN_pure {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x) (hy : IsHom B' b y) :
    koszulSwapN B B' *ᵥ ofP B' B (vecTensor y x) = (if b && a then -1 else 1 : ℂ) • ofP B B' (vecTensor x y) := by
  rw [koszulSwapN_mulVec_ofP, koszulSwap_pure hx hy]
  rfl

theorem koszulSwapN_unitary : (koszulSwapN B B')ᴴ * koszulSwapN B B' = 1 := by
  rw [koszulSwapN, conjTranspose_submatrix, submatrix_mul_equiv, koszulSwap_unitary, submatrix_one_equiv]

theorem koszulSwapN_unitary' : koszulSwapN B B' * (koszulSwapN B B')ᴴ = 1 := by
  rw [koszulSwapN, conjTranspose_submatrix, submatrix_mul_equiv, koszulSwap_unitary', submatrix_one_equiv]

/-- **The numbered Koszul exchange carries the parity of `gTensorAlg B' B` to that of `gTensorAlg B B'`.** -/
theorem γ_koszulSwapN : (gTensorAlg B B').γ * koszulSwapN B B' = koszulSwapN B B' * (gTensorAlg B' B).γ := by
  change (gParity B B').submatrix (gTensorE B B').symm (gTensorE B B').symm * koszulSwapN B B' =
    koszulSwapN B B' * (gParity B' B).submatrix (gTensorE B' B).symm (gTensorE B' B).symm
  rw [koszulSwapN, submatrix_mul_equiv, submatrix_mul_equiv, gParity_koszulSwap]

/-- The adjoint of the numbered Koszul exchange on tensors of homogeneous vectors. -/
theorem koszulSwapN_conjTranspose_pure {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x)
    (hy : IsHom B' b y) :
    (koszulSwapN B B')ᴴ *ᵥ ofP B B' (vecTensor x y) = (if b && a then -1 else 1 : ℂ) • ofP B' B (vecTensor y x) := by
  have h := congrArg (fun v => (koszulSwapN B B')ᴴ *ᵥ v) (koszulSwapN_pure hx hy)
  simp only [mulVec_mulVec, mulVec_smul] at h
  rw [koszulSwapN_unitary, one_mulVec] at h
  rw [h, smul_smul]
  cases a <;> cases b <;> simp

/-- The numbering of the coordinates of a graded product is linear. -/
theorem ofP_smul (c : ℂ) (z : Fin B.N × Fin B'.N → ℂ) : ofP B B' (c • z) = c • ofP B B' z := rfl

/-- A multiple of a homogeneous vector is homogeneous. -/
theorem isHom_smul {A : FinSuperStarAlgebra} {a : Bool} {x : Fin A.N → ℂ} (hx : IsHom A a x) (c : ℂ) :
    IsHom A a (c • x) := by
  rw [IsHom, mulVec_smul, hx, smul_comm]

end SymPlGH.Paper.Section15Steps
