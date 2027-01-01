module

public import SymPlGH.Evaluation.Odd.Chains.BimCategory

/-!
# The reference as a bimodule over itself

See Section 43 (`τ(x) = ⟨1, x⟩` has `τ(x^# y) = ⟨x, y⟩ = τ(y x^#)`, and a real
orthonormal basis of the self-adjoint part is taken for this trace form) and Lemma 13.19. In the
coordinates of the orthonormal basis `b` of the Frobenius normalization, left and right
multiplication by `K` are commuting unital `*`-representations (`RefFrobenius.regular`): the
matrix of left multiplication by `a` has entries `τ(b_i a b_j)`, that of right multiplication by
`c` has entries `τ(b_i b_j c)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefFrobenius

variable (F : RefFrobenius K)

/-- Expanding in the orthonormal basis inside a linear functional. -/
theorem sum_coord (x : K) (g : K →ₗ[ℂ] ℂ) : ∑ l, F.τ (F.b l * x) * g (F.b l) = g x := by
  conv_rhs => rw [← F.expand x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The functional `x ↦ τ(y x z)`. -/
def sandwich (y z : K) : K →ₗ[ℂ] ℂ :=
  F.τ ∘ₗ (LinearMap.mulLeft ℂ y ∘ₗ LinearMap.mulRight ℂ z)

/-- The sandwich functional `sandwich y z` evaluates `x` to `τ (y * (x * z))`. -/
@[simp] theorem sandwich_apply (y z x : K) : F.sandwich y z x = F.τ (y * (x * z)) := rfl

/-- Conjugation symmetry of the trace pairings of basis elements against `star a`. -/
theorem tau_star_b (i j : Fin F.k) (a : K) :
    F.τ (F.b i * (star a * F.b j)) = star (F.τ (F.b j * (a * F.b i))) := by
  rw [← F.trace_star]
  congr 1
  rw [star_mul, star_mul, F.sa, F.sa, mul_assoc]

/-- Left multiplication in the coordinates of the basis. -/
def leftMat : K →ₐ[ℂ] Matrix (Fin F.k) (Fin F.k) ℂ where
  toFun a := Matrix.of fun i j => F.τ (F.b i * (a * F.b j))
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, one_mul, F.orthonormal, Matrix.one_apply]
  map_mul' a a' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have h := F.sum_coord (a' * F.b j) (F.sandwich (F.b i * a) 1)
    simp only [sandwich_apply, mul_one] at h
    rw [show F.τ (F.b i * (a * a' * F.b j)) = F.τ (F.b i * a * (a' * F.b j)) by
      simp only [mul_assoc]]
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, mul_assoc]
  map_zero' := by ext i j; simp
  map_add' a a' := by ext i j; simp [add_mul, mul_add]
  commutes' c := by
    ext i j
    simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, map_smul, F.orthonormal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]

/-- Right multiplication in the coordinates of the basis. -/
def rightMat : Kᵐᵒᵖ →ₐ[ℂ] Matrix (Fin F.k) (Fin F.k) ℂ where
  toFun c := Matrix.of fun i j => F.τ (F.b i * (F.b j * unop c))
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, unop_one, mul_one, F.orthonormal, Matrix.one_apply]
  map_mul' c c' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, unop_mul]
    have h := F.sum_coord (F.b j * unop c') (F.sandwich (F.b i) (unop c))
    simp only [sandwich_apply] at h
    rw [show F.τ (F.b i * (F.b j * (unop c' * unop c))) =
        F.τ (F.b i * (F.b j * unop c' * unop c)) by rw [mul_assoc (F.b j)]]
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  map_zero' := by ext i j; simp
  map_add' c c' := by ext i j; simp [mul_add]
  commutes' c := by
    ext i j
    simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, unop_smul, unop_one,
      mul_smul_comm, mul_one, map_smul, F.orthonormal, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_zero]

/-- **The reference as a bimodule over itself.** -/
abbrev regular : RefBimodule K where
  ι := Fin F.k
  left := F.leftMat
  right := F.rightMat
  left_star a := by
    ext i j
    change F.τ (F.b i * (star a * F.b j)) = star (F.τ (F.b j * (a * F.b i)))
    exact F.tau_star_b i j a
  right_star c := by
    ext i j
    change F.τ (F.b i * (F.b j * star c)) = star (F.τ (F.b j * (F.b i * c)))
    rw [← F.trace_star, star_mul, star_mul, F.sa, F.sa, ← mul_assoc,
      F.trace_comm (F.b i * F.b j) (star c)]
    simp only [mul_assoc]
  commute a c := by
    ext i j
    change ∑ l, F.τ (F.b i * (a * F.b l)) * F.τ (F.b l * (F.b j * c)) =
      ∑ l, F.τ (F.b i * (F.b l * c)) * F.τ (F.b l * (a * F.b j))
    have h1 := F.sum_coord (F.b j * c) (F.sandwich (F.b i * a) 1)
    have h2 := F.sum_coord (a * F.b j) (F.sandwich (F.b i) c)
    simp only [sandwich_apply, mul_one] at h1 h2
    rw [show ∑ l, F.τ (F.b i * (a * F.b l)) * F.τ (F.b l * (F.b j * c)) =
        ∑ l, F.τ (F.b l * (F.b j * c)) * F.τ (F.b i * a * F.b l) from
      Finset.sum_congr rfl fun l _ => by rw [mul_comm, mul_assoc],
      h1, show ∑ l, F.τ (F.b i * (F.b l * c)) * F.τ (F.b l * (a * F.b j)) =
        ∑ l, F.τ (F.b l * (a * F.b j)) * F.τ (F.b i * (F.b l * c)) from
      Finset.sum_congr rfl fun l _ => mul_comm _ _, h2]
    simp only [mul_assoc]

end RefFrobenius

end SymPlGH.Evaluation.Odd.Chains
