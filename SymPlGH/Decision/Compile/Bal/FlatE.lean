module

public import SymPlGH.Decision.Compile.FMat
public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Flat matrices of matrices on numbered coordinates

Section 43. A matrix
whose rows and columns are numbered by bijections with `Fin r` and `Fin c` is a flat matrix
(`matE`). Products, Kronecker products (for numberings of products in row-major order), identities,
conjugate transposes and sums become the corresponding operations on flat matrices, and a
renumbering that keeps the numbers of the coordinates does not change the flat matrix.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile Finset Matrix
open scoped Kronecker

variable {α β γ α' β' : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The flat matrix of a matrix on numbered coordinates. -/
def matE {r c : ℕ} (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M : Matrix β α ℂ) : FM := fun i j =>
  if h : i < r ∧ j < c then M (eY.symm ⟨i, h.1⟩) (eX.symm ⟨j, h.2⟩) else 0

variable {r c n r' c' : ℕ}

/-- The flat matrix of a matrix on numbered coordinates is boxed at the sizes of the numberings. -/
theorem boxed_matE (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M : Matrix β α ℂ) :
    Boxed r c (matE eY eX M) := fun i j h => by simp [matE, h]

/-- Inside its box, the flat matrix of `M` at `(i, j)` is the entry of `M` at the coordinates
    numbered `i` and `j`. -/
theorem matE_apply (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M : Matrix β α ℂ) (i j : ℕ) (hi : i < r)
    (hj : j < c) : matE eY eX M i j = M (eY.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩) := by
  simp [matE, hi, hj]

/-- The flat matrix of `M` at the numbers of `y` and `x` is `M y x`. -/
theorem matE_e (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M : Matrix β α ℂ) (y : β) (x : α) :
    matE eY eX M (eY y) (eX x) = M y x := by
  rw [matE_apply _ _ _ _ _ (eY y).isLt (eX x).isLt]; simp

/-- Flattening a matrix along numberings is injective. -/
theorem matE_injective (eY : β ≃ Fin r) (eX : α ≃ Fin c) :
    Function.Injective (matE eY eX) := by
  intro M N h
  ext y x
  rw [← matE_e eY eX M, ← matE_e eY eX N, h]

/-- A sum over a type numbered by `Fin n` is the sum over `k < n` of the value at the coordinate
    numbered `k`. -/
theorem sum_e (e : β ≃ Fin n) (f : β → ℂ) :
    ∑ b, f b = ∑ k ∈ range n, if h : k < n then f (e.symm ⟨k, h⟩) else 0 := by
  rw [← Fintype.sum_equiv e.symm (fun k => f (e.symm k)) f (fun _ => rfl),
    ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_congr _ _ fun k => by simp [k.isLt]

/-- Flattening commutes with matrix multiplication. -/
theorem matE_mul (eZ : γ ≃ Fin r) (eY : β ≃ Fin n) (eX : α ≃ Fin c) (M : Matrix γ β ℂ)
    (N : Matrix β α ℂ) : matE eZ eX (M * N) = fmul r n c (matE eZ eY M) (matE eY eX N) := by
  refine Boxed.ext (boxed_matE _ _ _) (boxed_fmul _ _ _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, fmul, ite_eq_left ⟨hi, hj⟩, Matrix.mul_apply, sum_e eY]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [dite_eq_left hk', matE_apply _ _ _ _ _ hi hk', matE_apply _ _ _ _ _ hk' hj]

/-- The flat matrix of the identity is the flat identity. -/
theorem matE_one (e : β ≃ Fin n) : matE e e (1 : Matrix β β ℂ) = fid n := by
  refine Boxed.ext (boxed_matE _ _ _) (boxed_fid _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, fid, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [hi]
  · rw [ite_eq_right, ite_eq_right]
    · exact fun h' => h h'.1
    · intro h'
      exact h (by simpa using congrArg (fun w => (e w : ℕ)) h')

/-- Flattening commutes with the conjugate transpose. -/
theorem matE_conjTranspose (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M : Matrix β α ℂ) :
    matE eX eY Mᴴ = fadj r c (matE eY eX M) := by
  refine Boxed.ext (boxed_matE _ _ _) (boxed_fadj _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, fadj, ite_eq_left ⟨hi, hj⟩, matE_apply _ _ _ _ _ hj hi,
    Matrix.conjTranspose_apply]

/-- Flattening is additive. -/
theorem matE_add (eY : β ≃ Fin r) (eX : α ≃ Fin c) (M N : Matrix β α ℂ) :
    matE eY eX (M + N) = matE eY eX M + matE eY eX N := by
  funext i j; simp only [matE, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Flattening commutes with scalar multiplication. -/
theorem matE_smul (eY : β ≃ Fin r) (eX : α ≃ Fin c) (a : ℂ) (M : Matrix β α ℂ) :
    matE eY eX (a • M) = a • matE eY eX M := by
  funext i j; simp only [matE, Pi.smul_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- The flat matrix of zero is zero. -/
theorem matE_zero (eY : β ≃ Fin r) (eX : α ≃ Fin c) : matE eY eX (0 : Matrix β α ℂ) = 0 := by
  funext i j; simp [matE]

/-- Flattening commutes with finite sums. -/
theorem matE_sum {ι : Type*} (s : Finset ι) (eY : β ≃ Fin r) (eX : α ≃ Fin c)
    (M : ι → Matrix β α ℂ) : matE eY eX (∑ t ∈ s, M t) = ∑ t ∈ s, matE eY eX (M t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matE_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matE_add, ih]

/-- A renumbering keeping the numbers of the rows. -/
theorem matE_congr_left {r₂ : ℕ} (eY : β ≃ Fin r) (eY' : β ≃ Fin r₂) (eX : α ≃ Fin c)
    (M : Matrix β α ℂ) (h : ∀ y, (eY y : ℕ) = eY' y) : matE eY eX M = matE eY' eX M := by
  have hr : r = r₂ := by
    simpa using Fintype.card_congr (eY.symm.trans eY')
  subst hr
  have : eY = eY' := Equiv.ext fun y => Fin.ext (h y)
  rw [this]

/-- The flat matrix depends only on the numbers assigned to the columns. -/
theorem matE_congr_right {c₂ : ℕ} (eY : β ≃ Fin r) (eX : α ≃ Fin c) (eX' : α ≃ Fin c₂)
    (M : Matrix β α ℂ) (h : ∀ x, (eX x : ℕ) = eX' x) : matE eY eX M = matE eY eX' M := by
  have hc : c = c₂ := by
    simpa using Fintype.card_congr (eX.symm.trans eX')
  subst hc
  have : eX = eX' := Equiv.ext fun x => Fin.ext (h x)
  rw [this]

/-- Permuting the rows along a bijection that keeps the numbers. -/
theorem matE_ofEquiv_mul {r₂ : ℕ} (σ : β ≃ γ) (eY : β ≃ Fin r) (eZ : γ ≃ Fin r₂)
    (eX : α ≃ Fin c) (M : Matrix β α ℂ) (h : ∀ y, (eZ (σ y) : ℕ) = eY y) :
    matE eZ eX (OrderedCoordinateMatrix.ofEquiv σ * M) = matE eY eX M := by
  have hr : r₂ = r := by simpa using Fintype.card_congr (eZ.symm.trans (σ.symm.trans eY))
  subst hr
  rw [OrderedCoordinateMatrix.ofEquiv_mul]
  refine Boxed.ext (boxed_matE _ _ _) (boxed_matE _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, matE_apply _ _ _ _ _ hi hj, Matrix.submatrix_apply, id]
  congr 1
  apply eY.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Flattening a product with a permutation matrix renumbers the columns along the permutation. -/
theorem matE_mul_ofEquiv [DecidableEq β'] {c₂ : ℕ} (σ : α ≃ γ) (eY : β' ≃ Fin r)
    (eX : α ≃ Fin c) (eZ : γ ≃ Fin c₂) (M : Matrix β' γ ℂ) (h : ∀ x, (eZ (σ x) : ℕ) = eX x) :
    matE eY eX (M * OrderedCoordinateMatrix.ofEquiv σ) = matE eY eZ M := by
  have hc : c₂ = c := by simpa using Fintype.card_congr (eZ.symm.trans (σ.symm.trans eX))
  subst hc
  rw [OrderedCoordinateMatrix.mul_ofEquiv]
  refine Boxed.ext (boxed_matE _ _ _) (boxed_matE _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, matE_apply _ _ _ _ _ hi hj, Matrix.submatrix_apply, id]
  congr 1
  apply eZ.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [h]; simp

/-- **Kronecker products** for row-major numberings of the products. -/
theorem matE_kron {R C' : ℕ} [DecidableEq β'] [DecidableEq α'] (eY : β ≃ Fin r) (eX : α ≃ Fin c)
    (eY' : β' ≃ Fin r') (eX' : α' ≃ Fin c') (e : β × β' ≃ Fin R) (e' : α × α' ≃ Fin C')
    (he : ∀ y y', (e (y, y') : ℕ) = eY' y' + r' * eY y)
    (he' : ∀ x x', (e' (x, x') : ℕ) = eX' x' + c' * eX x)
    (hR : R = r * r') (hC : C' = c * c') (M : Matrix β α ℂ) (N : Matrix β' α' ℂ) :
    matE e e' (M ⊗ₖ N) = fkron r c r' c' (matE eY eX M) (matE eY' eX' N) := by
  subst hR hC
  refine Boxed.ext (boxed_matE _ _ _) (boxed_fkron _ _ _ _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, fkron, ite_eq_left ⟨hi, hj⟩,
    matE_apply _ _ _ _ _ (div_lt_of_lt_mul' hi) (div_lt_of_lt_mul' hj),
    matE_apply _ _ _ _ _ (Nat.mod_lt _ (pos_of_lt_mul_right hi))
      (Nat.mod_lt _ (pos_of_lt_mul_right hj)), Matrix.kroneckerMap_apply]
  have k1 : e.symm ⟨i, hi⟩ = (eY.symm ⟨i / r', div_lt_of_lt_mul' hi⟩,
      eY'.symm ⟨i % r', Nat.mod_lt _ (pos_of_lt_mul_right hi)⟩) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [he]; simp only [Equiv.apply_symm_apply]
    exact (Nat.mod_add_div i r').symm
  have k2 : e'.symm ⟨j, hj⟩ = (eX.symm ⟨j / c', div_lt_of_lt_mul' hj⟩,
      eX'.symm ⟨j % c', Nat.mod_lt _ (pos_of_lt_mul_right hj)⟩) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [he']; simp only [Equiv.apply_symm_apply]
    exact (Nat.mod_add_div j c').symm
  rw [k1, k2]

end SymPlGH.Decision.Compile.Bal
