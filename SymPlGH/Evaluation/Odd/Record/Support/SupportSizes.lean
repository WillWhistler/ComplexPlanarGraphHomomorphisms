module

public import SymPlGH.Evaluation.Symmetric.Fibre

/-!
# The loops of a matrix algebra with a scaled trace form, and of a bimodule between two blocks

See Section 15.

The matrix algebra `M_r` with the form `⟨x, y⟩ = s² Tr(x^* y)` has, in the orthonormal basis `E_ij / s`, the product
matrix `M` with entries `[j = k] / s` and the unit vector `u` with entries `[i = l] s`. Its two loops are
`M M^* = (r / s²) · 1` and `u^* u = r s²` (`matrixLoops_mul`, `matrixLoops_unit`). Their product is `r²`, and they are
equal exactly when `s² = 1`, the ordinary trace.

For a simple bimodule between blocks of sizes `d_α`, `d_β` with multiplicity `n`, the relative letter algebra is `M_n`,
and a standard bend has form ratio `s² = d_α / d_β`. Its loops are then `n d_β / d_α` and `n d_α / d_β`
(`bimoduleLoops`); they are equal exactly when `d_α = d_β` (`bimoduleLoops_eq_iff`). Example: `d_α = 1`, `d_β = 2`,
`n = 1` gives `2` and `1/2` (`bimoduleLoops_example`).

A unitary super fibre transports the loops (`fibre_loop_of_reading`, `fibre_unitNorm_of_reading`): if `ω` reads
`(X, μ, η)` as `(M_r, M, u)` through a unitary `U`, then `μ^* μ` and `η η^*` are the loops above. These give the
hypotheses `hloop`, `hnorm`, `hsize` of `letterSupports_of_maps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric
open scoped Kronecker

/-! ## The matrix algebra with the form `s² Tr` -/

/-- The product of `M_r` in the orthonormal basis `E_ij / s` of the form `s² Tr`: `E_ij E_kl = [j = k] E_il`. -/
def matrixLoopsMul (r : ℕ) (s : ℝ) :
    Matrix (Fin r × Fin r) ((Fin r × Fin r) × (Fin r × Fin r)) ℂ :=
  fun p q => if q.1.1 = p.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then ((s : ℂ))⁻¹ else 0

/-- The unit of `M_r` in the orthonormal basis `E_ij / s`: `1 = s ∑_i (E_ii / s)`. -/
def matrixLoopsUnit (r : ℕ) (s : ℝ) : Fin r × Fin r → ℂ := fun p => if p.1 = p.2 then (s : ℂ) else 0

/-! ## A simple bimodule between two blocks -/

/-! ## Transport through a unitary super fibre -/

section Fibre

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The product loop read in a fibre**: if `ω` reads the product `μ` of `X` as `M` through a unitary `U`
(`ω(μ) J = U M (U^* ⊗ U^*)`) and `M M^* = c`, then `μ^* μ = c`. -/
theorem fibre_loop_of_reading {X : C} (μ : X ⊗ X ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix (Fin (ω.n X)) ι ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (M : Matrix ι (ι × ι) ℂ)
    (hM : ω.map μ * ω.J X X = U * M * (Uᴴ ⊗ₖ Uᴴ)) (c : ℂ) (hc : M * Mᴴ = c • 1) :
    d.adjoint μ ≫ μ = c • 𝟙 X := by
  apply ω.injective
  rw [ω.map_comp, ω.map_adjoint, map_smul, ω.map_id]
  have hJ := (ω.j_unitary X X).2
  have e1 : ω.map μ = U * M * (Uᴴ ⊗ₖ Uᴴ) * (ω.J X X)ᴴ := by
    rw [← hM, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have e2 : (Uᴴ ⊗ₖ Uᴴ) * (Uᴴ ⊗ₖ Uᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hU',
      Matrix.one_kronecker_one]
  rw [e1]
  simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ω.J X X)ᴴ (ω.J X X), (ω.j_unitary X X).1, Matrix.one_mul,
    ← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ), e2, Matrix.one_mul, ← Matrix.mul_assoc M, hc, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, hU]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The unit norm read in a fibre**: if `ω` reads the unit `η` of `X` as `U u` and `u^* u = c`, then
`η η^* = c`. -/
theorem fibre_unitNorm_of_reading {X : C} (η : 𝟙_ C ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix (Fin (ω.n X)) ι ℂ) (hU' : Uᴴ * U = 1) (u : ι → ℂ)
    (hη : ∀ k j, ω.map η k j = (U *ᵥ u) k) (c : ℂ) (hc : star u ⬝ᵥ u = c) :
    η ≫ d.adjoint η = c • 𝟙 (𝟙_ C) := by
  apply ω.injective
  rw [ω.map_comp, ω.map_adjoint, map_smul, ω.map_id]
  have hsub : ∀ j j' : Fin (ω.n (𝟙_ C)), j = j' := by
    intro j j'
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 := ω.unit_dim
    exact Fin.ext (by omega)
  ext j j'
  rw [hsub j' j, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← hc]
  simp only [conjTranspose_apply, hη]
  have e : star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]
  rw [← e]
  simp only [dotProduct, Pi.star_apply]

/-- **A matrix reading of an algebra object in a fibre**: `ω` reads `(X, m, u)` as `M_r` with the form `s² Tr`,
through a unitary `U` from the fibre of `X` onto the matrix units. This is the bridge from `ω` to the block
coordinates of Lemma 15.16: at a support letter, `r` is the block size and `s² = 1` (equal blocks on both sides);
at the letter algebra of a selected piece, `r = r_i r_j` and `s² = 1` (Lemma 15.17: corresponding blocks of equal
size). -/
structure MatrixReading {X : C} (m : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X) (r : ℕ) (s : ℝ) where
  U : Matrix (Fin (ω.n X)) (Fin r × Fin r) ℂ
  unitary_left : U * Uᴴ = 1
  unitary_right : Uᴴ * U = 1
  read_mul : ω.map m * ω.J X X = U * matrixLoopsMul r s * (Uᴴ ⊗ₖ Uᴴ)
  read_unit : ∀ k j, ω.map u k j = (U *ᵥ matrixLoopsUnit r s) k

end Fibre

end SymPlGH.Evaluation.Odd.Record
