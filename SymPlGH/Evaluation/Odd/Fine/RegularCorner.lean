module

public import SymPlGH.Evaluation.Odd.Fine.MatrixRefFrobenius
public import SymPlGH.Core.FrobeniusRightAdjoint
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# The reference as a star algebra and its corner at a component (Lemmas 13.19 and 15.16)

Lemma 13.25 (in the full bimodule calculus an endomorphism `T` of `K` is
multiplication by `T(1) ∈ Z(K)`) and Lemma 15.16 (the common unit
components are the primitive projections of the passing central scalars).

* `regularAlg m`: for a special dagger Frobenius product `m` in coordinates, the left
  multiplications, i.e. the matrices `T` with `T m = m (T ⊗ 1)`; a star subalgebra of the matrices
  (closed under adjoints by the Frobenius law, `IntertwinesRightProduct.adjoint`).
* `cornerAlg A p V`: for a central self-adjoint idempotent `p` of a star algebra `A` of matrices and
  orthonormal coordinates `V` of its range (`Vᴴ V = 1`, `V Vᴴ = p`), the corner `p A p` in the
  coordinates of `V`, as a star subalgebra of `Matrix (Fin r) (Fin r) ℂ`; `cornerHom` is the
  compression `T ↦ Vᴴ T V`, a unital star homomorphism on `A`.
* With `matrixRefFrobenius`, every such corner carries its special Frobenius normalization.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Regular

variable {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)

/-- **The reference as an algebra of left multiplications**: the matrices commuting with the right
multiplications. -/
def regularAlg : StarSubalgebra ℂ (Matrix X X ℂ) where
  carrier := {T | IntertwinesRightProduct m T}
  mul_mem' {T S} hT hS := by
    change T * S * m = m * ((T * S) ⊗ₖ (1 : Matrix X X ℂ))
    change T * m = m * (T ⊗ₖ (1 : Matrix X X ℂ)) at hT
    change S * m = m * (S ⊗ₖ (1 : Matrix X X ℂ)) at hS
    rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, hT, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  one_mem' := by
    change (1 : Matrix X X ℂ) * m = m * ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix X X ℂ))
    rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  add_mem' {T S} hT hS := by
    change (T + S) * m = m * ((T + S) ⊗ₖ (1 : Matrix X X ℂ))
    change T * m = m * (T ⊗ₖ (1 : Matrix X X ℂ)) at hT
    change S * m = m * (S ⊗ₖ (1 : Matrix X X ℂ)) at hS
    rw [Matrix.add_mul, hT, hS, add_kronecker, Matrix.mul_add]
  zero_mem' := by
    change (0 : Matrix X X ℂ) * m = m * ((0 : Matrix X X ℂ) ⊗ₖ (1 : Matrix X X ℂ))
    rw [zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  algebraMap_mem' c := by
    change (algebraMap ℂ (Matrix X X ℂ) c) * m = m * ((algebraMap ℂ (Matrix X X ℂ) c) ⊗ₖ
      (1 : Matrix X X ℂ))
    rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  star_mem' {T} hT := by
    rw [star_eq_conjTranspose]
    exact IntertwinesRightProduct.adjoint laws conjTranspose_one
      (by rw [one_kronecker_one, Matrix.mul_one]) (Matrix.mul_one T) hT

/-- A matrix lies in the regular algebra exactly when it commutes with the multiplication as a left
    multiplier. -/
theorem mem_regularAlg {T : Matrix X X ℂ} : T ∈ regularAlg m laws ↔ T * m = m * (T ⊗ₖ 1) :=
  Iff.rfl

end Regular

section Corner

variable {X : Type} [Fintype X] [DecidableEq X] (A : StarSubalgebra ℂ (Matrix X X ℂ))
  {r : ℕ} (V : Matrix X (Fin r) ℂ)

/-- **A corner of a star algebra of matrices at a central projection**, in orthonormal coordinates
of the range of the projection. -/
structure CornerData where
  iso : Vᴴ * V = 1
  central : ∀ T ∈ A, V * Vᴴ * T = T * (V * Vᴴ)

variable {A V} (hV : CornerData A V)

/-- The compression `T ↦ Vᴴ T V`, a unital star homomorphism on the algebra. -/
def cornerHom : A →⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun T := Vᴴ * (T : Matrix X X ℂ) * V
  map_one' := by
    show Vᴴ * 1 * V = 1
    rw [Matrix.mul_one, hV.iso]
  map_mul' T S := by
    show Vᴴ * ((T : Matrix X X ℂ) * (S : Matrix X X ℂ)) * V =
      Vᴴ * (T : Matrix X X ℂ) * V * (Vᴴ * (S : Matrix X X ℂ) * V)
    have e : Vᴴ * (T : Matrix X X ℂ) * V * Vᴴ = Vᴴ * (T : Matrix X X ℂ) := by
      rw [Matrix.mul_assoc (Vᴴ * (T : Matrix X X ℂ)), Matrix.mul_assoc Vᴴ, ← hV.central T T.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul]
    calc Vᴴ * ((T : Matrix X X ℂ) * (S : Matrix X X ℂ)) * V
        = (Vᴴ * (T : Matrix X X ℂ) * V * Vᴴ) * (S : Matrix X X ℂ) * V := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by
    show Vᴴ * 0 * V = 0
    rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' T S := by
    show Vᴴ * ((T : Matrix X X ℂ) + (S : Matrix X X ℂ)) * V =
      Vᴴ * (T : Matrix X X ℂ) * V + Vᴴ * (S : Matrix X X ℂ) * V
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    show Vᴴ * (algebraMap ℂ (Matrix X X ℂ) c) * V = algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hV.iso]
  map_star' T := by
    show Vᴴ * star (T : Matrix X X ℂ) * V = star (Vᴴ * (T : Matrix X X ℂ) * V)
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The corner map is compression by `V`. -/
theorem cornerHom_apply (T : A) : cornerHom hV T = Vᴴ * (T : Matrix X X ℂ) * V := rfl

/-- **The corner algebra** `p A p` in the coordinates `V`. -/
def cornerAlg : StarSubalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) := (cornerHom hV).range

/-- A matrix lies in the corner algebra exactly when it is a compression of an element of `A`. -/
theorem mem_cornerAlg {x : Matrix (Fin r) (Fin r) ℂ} :
    x ∈ cornerAlg hV ↔ ∃ T ∈ A, Vᴴ * T * V = x := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T, T.2, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨T, hT⟩, rfl⟩

/-- **The special Frobenius normalization of the corner** (Section 43). -/
def cornerRefFrobenius : Chains.RefFrobenius (cornerAlg hV) := matrixRefFrobenius (cornerAlg hV)

/-- Orthonormal coordinates of the range of a central projection. -/
theorem exists_cornerData {p : Matrix X X ℂ} (idem : p * p = p) (adj : pᴴ = p)
    (central : ∀ T ∈ A, p * T = T * p) :
    ∃ (r : ℕ) (V : Matrix X (Fin r) ℂ), CornerData A V ∧ V * Vᴴ = p := by
  obtain ⟨r, V, iso, range⟩ := hermitianProjection_coordinates p idem adj
  exact ⟨r, V, ⟨iso, fun T hT => by rw [range]; exact central T hT⟩, range⟩

end Corner

end SymPlGH.Evaluation.Odd.Fine
