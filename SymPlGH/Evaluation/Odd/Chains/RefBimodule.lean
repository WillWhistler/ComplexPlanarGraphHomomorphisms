module

public import SymPlGH.Core.HermitianProjectionCoordinates
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Star.Basic

/-!
# Bimodules over the reference and their balanced products (Section 15)

Section 15 (a product `XY` of opened objects is `X ⊗_K Y` unless another balancing algebra is named),
Lemma 13.19 (opened objects are bimodules over the reference), with the balancing projections of actual
separability idempotents.

Coordinates. The reference is a finite-dimensional complex `*`-algebra `K`. A bimodule over `K`
(`RefBimodule K`) is a coordinate space `ℂ^ι` with commuting unital `*`-representations of `K` on
the left and of `Kᵐᵒᵖ` on the right. A separability element of `K` (`Separability K`) is
`e = ∑ x_i ⊗ y_i ∈ K ⊗ K` with `∑ x_i y_i = 1`, `a e = e a` for every `a`, and invariant under
`x ⊗ y ↦ y* ⊗ x*` read as `∑ x_i* ⊗ y_i* = e`.

* `RefBimodule.balancing M N e`: the balancing projection `Π = ∑ r_M(x_i) ⊗ l_N(y_i)` on
  `ℂ^(ι_M × ι_N)`; it is idempotent (`balancing_idem`), Hermitian (`balancing_conjTranspose`), and
  it identifies the two actions of `K` in the middle (`balancing_right_eq_left`:
  `Π (r_M(a) ⊗ 1) = Π (1 ⊗ l_N(a))`), so its range is `M ⊗_K N`.
* `RefBimodule.mul_balancing_of_balanced`: a balanced map `f` (`f (r_M(a) ⊗ 1) = f (1 ⊗ l_N(a))`)
  satisfies `f Π = f`.
* `RefBimodule.BalancedCoords M N e` (chosen: `balancedCoords`): an isometry `E` onto the range of
  `Π`; `BalancedCoords.adj_balanced` (the quotient `Eᴴ` is balanced), `BalancedCoords.factor` (balanced
  maps factor uniquely through `Eᴴ`), `BalancedCoords.toBimodule` (the bimodule `M ⊗_K N` with the
  compressed outer actions, `leftAct`, `rightAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite TensorProduct
open scoped Kronecker BigOperators

variable (K : Type) [Ring K] [Algebra ℂ K] [StarRing K]

/-- **A bimodule over the reference** (Section 15 and Lemma 13.19): commuting unital `*`-representations of
`K` on the left and of `Kᵐᵒᵖ` on the right of `ℂ^ι`. -/
structure RefBimodule where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  left : K →ₐ[ℂ] Matrix ι ι ℂ
  right : Kᵐᵒᵖ →ₐ[ℂ] Matrix ι ι ℂ
  left_star : ∀ a, left (star a) = (left a)ᴴ
  right_star : ∀ a, right (op (star a)) = (right (op a))ᴴ
  commute : ∀ a b, left a * right (op b) = right (op b) * left a

attribute [instance] RefBimodule.fin RefBimodule.dec

/-- **A separability element of the reference**: `∑ x_i y_i = 1`, central, and self-adjoint in the
sense `∑ x_i* ⊗ y_i* = ∑ x_i ⊗ y_i`. -/
structure Separability where
  r : ℕ
  x : Fin r → K
  y : Fin r → K
  sum_mul : ∑ i, x i * y i = 1
  central : ∀ a : K, ∑ i, (a * x i) ⊗ₜ[ℂ] y i = ∑ i, x i ⊗ₜ[ℂ] (y i * a)
  star_eq : ∑ i, star (x i) ⊗ₜ[ℂ] star (y i) = ∑ i, x i ⊗ₜ[ℂ] y i

variable {K}

namespace Separability

variable (e : Separability K)

/-- `∑_{i,j} x_j x_i ⊗ y_i y_j = ∑_i x_i ⊗ y_i`: the separability element is idempotent. -/
theorem idem_tensor :
    ∑ j, ∑ i, (e.x j * e.x i) ⊗ₜ[ℂ] (e.y i * e.y j) = ∑ i, e.x i ⊗ₜ[ℂ] e.y i := by
  have step : ∀ j, ∑ i, (e.x j * e.x i) ⊗ₜ[ℂ] (e.y i * e.y j) =
      ∑ i, e.x i ⊗ₜ[ℂ] (e.y i * (e.x j * e.y j)) := by
    intro j
    have c := congrArg (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ (e.y j)))
      (e.central (e.x j))
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
      mul_assoc] at c
    exact c
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.tmul_sum]
  congr 1
  rw [← Finset.mul_sum, e.sum_mul, mul_one]

end Separability

namespace RefBimodule

variable (M N : RefBimodule K)

/-- The bilinear reading `x ⊗ y ↦ r_M(x) ⊗ l_N(y)` of `K ⊗ K` on `ℂ^(ι_M × ι_N)`. -/
def readPair : K ⊗[ℂ] K →ₗ[ℂ] Matrix (M.ι × N.ι) (M.ι × N.ι) ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun a b => M.right (op a) ⊗ₖ N.left b)
      (fun a a' b => by simp only [op_add, map_add, add_kronecker])
      (fun c a b => by simp only [op_smul, map_smul, smul_kronecker])
      (fun a b b' => by simp only [map_add, kronecker_add])
      (fun c a b => by simp only [map_smul, kronecker_smul]))

/-- The pair reading of `a ⊗ b` is the right action of `a` tensored with the left action of `b`. -/
@[simp] theorem readPair_tmul (a b : K) :
    M.readPair N (a ⊗ₜ[ℂ] b) = M.right (op a) ⊗ₖ N.left b := by
  simp [readPair]

/-- **The balancing projection** `Π = ∑ r_M(x_i) ⊗ l_N(y_i)`. -/
def balancing (e : Separability K) : Matrix (M.ι × N.ι) (M.ι × N.ι) ℂ :=
  ∑ i, M.right (op (e.x i)) ⊗ₖ N.left (e.y i)

/-- The balancing projection is the pair reading of the separability element. -/
theorem balancing_eq_readPair (e : Separability K) :
    M.balancing N e = M.readPair N (∑ i, e.x i ⊗ₜ[ℂ] e.y i) := by
  simp [balancing, map_sum]

/-- The balancing projection of `M ⊗ N` is idempotent. -/
theorem balancing_idem (e : Separability K) : M.balancing N e * M.balancing N e = M.balancing N e := by
  have expand : M.balancing N e * M.balancing N e =
      M.readPair N (∑ j, ∑ i, (e.x j * e.x i) ⊗ₜ[ℂ] (e.y i * e.y j)) := by
    simp only [balancing, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, map_sum,
      readPair_tmul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← map_mul, ← map_mul, op_mul]
  rw [expand, e.idem_tensor, ← balancing_eq_readPair]

/-- The balancing projection of `M ⊗ N` is self-adjoint. -/
theorem balancing_conjTranspose (e : Separability K) : (M.balancing N e)ᴴ = M.balancing N e := by
  have h : (M.balancing N e)ᴴ = M.readPair N (∑ i, star (e.x i) ⊗ₜ[ℂ] star (e.y i)) := by
    simp only [balancing, conjTranspose_sum, conjTranspose_kronecker, map_sum, readPair_tmul,
      M.right_star, N.left_star]
  rw [h, e.star_eq, ← balancing_eq_readPair]

/-- **The balancing identifies the two middle actions**: `Π (r_M(a) ⊗ 1) = Π (1 ⊗ l_N(a))`. -/
theorem balancing_right_eq_left (e : Separability K) (a : K) :
    M.balancing N e * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) =
      M.balancing N e * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a) := by
  have l : M.balancing N e * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) =
      M.readPair N (∑ i, (a * e.x i) ⊗ₜ[ℂ] e.y i) := by
    simp only [balancing, Finset.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, map_sum,
      readPair_tmul, ← map_mul, op_mul]
  have r : M.balancing N e * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a) =
      M.readPair N (∑ i, e.x i ⊗ₜ[ℂ] (e.y i * a)) := by
    simp only [balancing, Finset.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, map_sum,
      readPair_tmul, ← map_mul]
  rw [l, r, e.central]

/-- The outer actions commute with the balancing projection. -/
theorem balancing_left_comm (e : Separability K) (a : K) :
    M.balancing N e * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) =
      (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * M.balancing N e := by
  simp only [balancing, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, M.commute]

/-- The balancing projection commutes with the right action on `N`. -/
theorem balancing_right_comm (e : Separability K) (b : K) :
    M.balancing N e * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op b)) =
      ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op b)) * M.balancing N e := by
  simp only [balancing, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, N.commute]

/-- Orthonormal coordinates of the balanced range `M ⊗_K N`. -/
theorem exists_balancedCoordinates (e : Separability K) :
    ∃ (d : ℕ) (E : Matrix (M.ι × N.ι) (Fin d) ℂ), Eᴴ * E = 1 ∧ E * Eᴴ = M.balancing N e :=
  SymPlGH.CopyPartition.hermitianProjection_coordinates _ (M.balancing_idem N e)
    (M.balancing_conjTranspose N e)

/-- **The universal property of the balanced product**: a map out of `ℂ^(ι_M × ι_N)` that is
balanced, `f (r_M(a) ⊗ 1) = f (1 ⊗ l_N(a))` for every `a`, satisfies `f Π = f`, so it factors
through the range of the balancing projection. -/
theorem mul_balancing_of_balanced (e : Separability K) {V : Type} [Fintype V]
    (f : Matrix V (M.ι × N.ι) ℂ)
    (hf : ∀ a, f * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) = f * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a)) :
    f * M.balancing N e = f := by
  have split : ∀ i, M.right (op (e.x i)) ⊗ₖ N.left (e.y i) =
      (M.right (op (e.x i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (e.y i)) := by
    intro i
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc f * M.balancing N e
      = ∑ i, f * (M.right (op (e.x i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) *
          ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (e.y i)) := by
        rw [balancing, Matrix.mul_sum]
        simp only [split, Matrix.mul_assoc]
    _ = ∑ i, f * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (e.x i * e.y i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← map_mul]
    _ = f := by
        have hs : ∑ i, (1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (e.x i * e.y i) =
            (1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (∑ i, e.x i * e.y i) := by
          ext ⟨a, b⟩ ⟨c, d⟩
          simp [Matrix.sum_apply, map_sum, Finset.mul_sum]
        rw [← Matrix.mul_sum, hs, e.sum_mul, map_one, one_kronecker_one, Matrix.mul_one]

/-- **Coordinates of the balanced product** `M ⊗_K N`: an isometry onto the range of `Π`. -/
structure BalancedCoords (e : Separability K) where
  d : ℕ
  E : Matrix (M.ι × N.ι) (Fin d) ℂ
  iso : Eᴴ * E = 1
  range : E * Eᴴ = M.balancing N e

/-- Chosen coordinates of the balanced product. -/
def balancedCoords (e : Separability K) : M.BalancedCoords N e :=
  let h := M.exists_balancedCoordinates N e
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2⟩

namespace BalancedCoords

variable {M N} {e : Separability K} (B : M.BalancedCoords N e)

/-- The adjoint of the balanced embedding absorbs the balancing projection. -/
theorem adj_balancing : B.Eᴴ * M.balancing N e = B.Eᴴ := by
  rw [← B.range, ← Matrix.mul_assoc, B.iso, Matrix.one_mul]

/-- The balancing projection fixes the balanced embedding. -/
theorem balancing_E : M.balancing N e * B.E = B.E := by
  rw [← B.range, Matrix.mul_assoc, B.iso, Matrix.mul_one]

/-- The quotient map `Eᴴ` is balanced. -/
theorem adj_balanced (a : K) :
    B.Eᴴ * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) = B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a) := by
  rw [← B.adj_balancing, Matrix.mul_assoc, M.balancing_right_eq_left N e, ← Matrix.mul_assoc]

/-- **Balanced maps factor uniquely** through the balanced product: `f = (f E) Eᴴ`, and `g Eᴴ = f`
determines `g = f E`. -/
theorem factor {V : Type} [Fintype V] (f : Matrix V (M.ι × N.ι) ℂ)
    (hf : ∀ a, f * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) = f * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a)) :
    f * B.E * B.Eᴴ = f ∧ ∀ g : Matrix V (Fin B.d) ℂ, g * B.Eᴴ = f → g = f * B.E := by
  refine ⟨by rw [Matrix.mul_assoc, B.range, M.mul_balancing_of_balanced N e f hf], fun g hg => ?_⟩
  rw [← hg, Matrix.mul_assoc, B.iso, Matrix.mul_one]

/-- The left action of `K` on `M ⊗_K N`. -/
def leftAct : K →ₐ[ℂ] Matrix (Fin B.d) (Fin B.d) ℂ where
  toFun a := B.Eᴴ * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E
  map_one' := by rw [map_one, one_kronecker_one, Matrix.mul_one, B.iso]
  map_mul' a b := by
    have hk : M.left (a * b) ⊗ₖ (1 : Matrix N.ι N.ι ℂ) =
        (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * (M.left b ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, map_mul]
    calc B.Eᴴ * (M.left (a * b) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E
        = B.Eᴴ * M.balancing N e * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) *
            ((M.left b ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E) := by
          rw [B.adj_balancing, hk]; simp only [Matrix.mul_assoc]
      _ = B.Eᴴ * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * M.balancing N e *
            ((M.left b ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E) := by
          rw [Matrix.mul_assoc B.Eᴴ, M.balancing_left_comm N e]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← B.range]; simp only [Matrix.mul_assoc]
  map_zero' := by rw [map_zero, zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by rw [map_add, add_kronecker, Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_kronecker, one_kronecker_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, B.iso, Algebra.algebraMap_eq_smul_one]

/-- Compression of operators commuting with the balancing projection is multiplicative. -/
theorem compress_mul {X Y : Matrix (M.ι × N.ι) (M.ι × N.ι) ℂ}
    (hX : M.balancing N e * X = X * M.balancing N e) :
    B.Eᴴ * X * B.E * (B.Eᴴ * Y * B.E) = B.Eᴴ * (X * Y) * B.E := by
  calc B.Eᴴ * X * B.E * (B.Eᴴ * Y * B.E) = B.Eᴴ * (X * M.balancing N e) * Y * B.E := by
        rw [← B.range]; simp only [Matrix.mul_assoc]
    _ = B.Eᴴ * (X * Y) * B.E := by
        rw [← hX, ← Matrix.mul_assoc, B.adj_balancing]; simp only [Matrix.mul_assoc]

/-- The right action of `K` on `M ⊗_K N`. -/
def rightAct : Kᵐᵒᵖ →ₐ[ℂ] Matrix (Fin B.d) (Fin B.d) ℂ where
  toFun b := B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right b) * B.E
  map_one' := by rw [map_one, one_kronecker_one, Matrix.mul_one, B.iso]
  map_mul' a b := by
    have h := B.compress_mul (Y := (1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right b) (M.balancing_right_comm N e (unop a))
    rw [op_unop] at h
    rw [h, ← mul_kronecker_mul, Matrix.mul_one, ← map_mul]
  map_zero' := by rw [map_zero, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by rw [map_add, kronecker_add, Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, kronecker_smul, one_kronecker_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, B.iso, Algebra.algebraMap_eq_smul_one]

/-- **The balanced product `M ⊗_K N` as a bimodule** over the reference. -/
def toBimodule : RefBimodule K where
  ι := Fin B.d
  left := B.leftAct
  right := B.rightAct
  left_star a := by
    change B.Eᴴ * (M.left (star a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E =
      (B.Eᴴ * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E)ᴴ
    rw [M.left_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  right_star a := by
    change B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op (star a))) * B.E =
      (B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op a)) * B.E)ᴴ
    rw [N.right_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  commute a b := by
    change B.Eᴴ * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E *
        (B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op b)) * B.E) =
      B.Eᴴ * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.right (op b)) * B.E *
        (B.Eᴴ * (M.left a ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) * B.E)
    rw [B.compress_mul (M.balancing_left_comm N e a), B.compress_mul (M.balancing_right_comm N e b),
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]

end BalancedCoords

end RefBimodule

end SymPlGH.Evaluation.Odd.Chains
