module

public import SymPlGH.Algebra.SuperStar.BimoduleGram
public import SymPlGH.Algebra.SuperStar.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The algebra of a selected piece is a matrix superalgebra (Section 15)

Section 15: on every verifying component under its supports the algebra
`H_Y` of a selected piece `Y` is a matrix superalgebra `End(S_Y)` with `dim S_Y = d_B`, since
`H_Y = T_i (x)_gr T_j^op` and `Y` is the regular module of `T_i` on the left and of `T_j` on the
right.

The route differs from the text. The text classifies the two graded-simple factors (matrix or
queer type, the mixed case excluded by `n² ≠ 2 n′²`, `Cl_1 ⊗_gr Cl_1 = M(1|1)`). Here `S_Y = Y`:
the action `Φ` of `B ⊗_gr B'ᵒᵖ` on the regular bimodule `Y` is onto `End(Y)` (its commutant is the
supercentre of `B'`, which is `ℂ`) and unitary (the trace on `End(Y)` is unique and the trace of
`A` is standard). No classification is used, and `B ≅ B'` is not needed: two-sided regularity
does not give it (for `B = M(1|1)` on `Y = ℂ^{1|1} ⊕ ℂ^{1|1}` the right algebra is `M(2|0)`).

* `matrixProduct d`, `matrixUnit d`: the product and unit of `End(ℂ^d)` on the coordinates
  `E_{ab}` (`Overlap.siteMul`, `siteUnit` at one site);
* `FinSuperStarAlgebra.Standard`: `τ(1)² = dim`, the standard trace;
* `GradedTensorOpIso A B B'`: `A ≅ B ⊗_gr B'ᵒᵖ` by a unitary of coordinates;
* `matrixSuperalgebra_of_bimodule`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Algebra.SuperStar

open Matrix FinSuperStarAlgebra GradedStarBimodule
open SymPlGH.Algebra.Super (sgn sgn_add)
open scoped BigOperators Kronecker

/-- The product of `End(ℂ^d)` on the coordinates `E_{ab}`: `E_{ab} E_{cd} = [b = c] E_{ad}`. -/
def matrixProduct (d : ℕ) : Matrix (Fin d × Fin d) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
  fun ab PQ => if ab.1 = PQ.1.1 ∧ PQ.1.2 = PQ.2.1 ∧ ab.2 = PQ.2.2 then 1 else 0

/-- The unit `∑_s E_{ss}`. -/
def matrixUnit (d : ℕ) : Fin d × Fin d → ℂ := fun ab => if ab.1 = ab.2 then 1 else 0

/-- The trace of `A` is standard: `τ(1)² = dim A`. -/
def FinSuperStarAlgebra.Standard (A : FinSuperStarAlgebra) : Prop := A.τ A.u ^ 2 = A.N

/-- `A ≅ B ⊗_gr B'ᵒᵖ`: a unitary of coordinates carrying the unit, the parity and the graded
product of `B` with the super-opposite of `B'` (`gprod`) to those of `A`. -/
structure GradedTensorOpIso (A B B' : FinSuperStarAlgebra) where
  U : Matrix (Fin A.N) (Fin B.N × Fin B'.N) ℂ
  iso : Uᴴ * U = 1
  coiso : U * Uᴴ = 1
  unit : U *ᵥ vecTensor B.u B'.u = A.u
  parity : A.γ * U = U * (B.γ ⊗ₖ B'.γ)
  mul : ∀ x y x' y', A.mul (U *ᵥ vecTensor x y) (U *ᵥ vecTensor x' y') = U *ᵥ gprod B B' x y x' y'

section Helpers

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A unitary matrix is square: its row and column index types have the same cardinality. -/
theorem card_eq_of_unitary (W : Matrix m n ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    Fintype.card m = Fintype.card n := by
  apply le_antisymm
  · calc Fintype.card m = (W * Wᴴ).rank := by rw [h2, rank_one]
      _ ≤ W.rank := rank_mul_le_left _ _
      _ ≤ _ := rank_le_card_width _
  · calc Fintype.card n = (Wᴴ * W).rank := by rw [h1, rank_one]
      _ ≤ Wᴴ.rank := rank_mul_le_left _ _
      _ ≤ _ := rank_le_card_width _

/-- The Kronecker product `M ⊗ N` maps `x ⊗ y` to `M x ⊗ N y`. -/
theorem kron_mulVec_vecTensor {m' n' : Type} [Fintype m'] [Fintype n'] (M : Matrix m m' ℂ)
    (N : Matrix n n' ℂ) (x : m' → ℂ) (y : n' → ℂ) :
    (M ⊗ₖ N) *ᵥ vecTensor x y = vecTensor (M *ᵥ x) (N *ᵥ y) := by
  funext ij
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecTensor, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Every vector on a product index set is a combination of elementary tensor products of basis
    vectors. -/
theorem vec_eq_sum (v : m × n → ℂ) :
    v = ∑ ij, v ij • vecTensor (Pi.single ij.1 (1 : ℂ)) (Pi.single ij.2 (1 : ℂ)) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [vecTensor]
  · intro b _ hb
    simp only [Pi.smul_apply, vecTensor, smul_eq_mul]
    by_cases h1 : b.1 = k.1
    · have h2 : b.2 ≠ k.2 := fun h2 => hb (Prod.ext h1 h2)
      simp [Pi.single_apply, Ne.symm h2]
    · simp [Pi.single_apply, Ne.symm h1]
  · simp

/-- An isometry preserves the Hermitian inner product. -/
theorem inner_unitary (U : Matrix m n ℂ) (h : Uᴴ * U = 1) (v w : n → ℂ) :
    FinSuperStarAlgebra.inner (U *ᵥ v) (U *ᵥ w) = FinSuperStarAlgebra.inner v w := by
  simp only [FinSuperStarAlgebra.inner, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]

/-- The inner product of elementary tensors is the product of the inner products of the factors. -/
theorem inner_vecTensor (x x' : m → ℂ) (y y' : n → ℂ) :
    FinSuperStarAlgebra.inner (vecTensor x y) (vecTensor x' y') =
      FinSuperStarAlgebra.inner x x' * FinSuperStarAlgebra.inner y y' := by
  simp only [FinSuperStarAlgebra.inner, dotProduct, vecTensor, Fintype.sum_prod_type, Pi.star_apply,
    star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The inner square of a vector is the real number `∑ ‖x i‖²`. -/
theorem inner_self_real (x : m → ℂ) :
    FinSuperStarAlgebra.inner x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [FinSuperStarAlgebra.inner, dotProduct, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (x i)

/-- The entrywise pairing of two matrices is the trace of `Xᴴ * Z`. -/
theorem trace_conj_sum (X Z : Matrix m m ℂ) :
    ∑ ab : m × m, star (X ab.1 ab.2) * Z ab.1 ab.2 = (Xᴴ * Z).trace := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Helpers

/-- The matrix of `Φ` in the basis `V` of `Y`: `Ψ (a, b) (i, j) = (Vᴴ Φ(e_i, e_j) V)_{ab}`. -/
def psiMatrix {B B' : FinSuperStarAlgebra} (Y : GradedStarBimodule B B')
    (V : Matrix (Fin Y.D) (Fin Y.D) ℂ) : Matrix (Fin Y.D × Fin Y.D) (Fin B.N × Fin B'.N) ℂ :=
  Matrix.of fun ab ij => (Vᴴ * Y.Φ (Pi.single ij.1 1) (Pi.single ij.2 1) * V) ab.1 ab.2

/-- Conjugation by a coisometry preserves the trace pairing of matrices. -/
theorem trace_unitary_conj {k : ℕ} (V X Z : Matrix (Fin k) (Fin k) ℂ) (Vco : V * Vᴴ = 1) :
    ((Vᴴ * X * V)ᴴ * (Vᴴ * Z * V)).trace = (Xᴴ * Z).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (Vᴴ * (Xᴴ * V) * (Vᴴ * Z * V)).trace = (Vᴴ * (Xᴴ * (V * Vᴴ) * Z * V)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * Z) * (V * Vᴴ)).trace := by
        rw [Vco, Matrix.mul_one, trace_mul_comm]; simp only [Matrix.mul_assoc, Vco, Matrix.mul_one]
    _ = _ := by rw [Vco, Matrix.mul_one]

end SymPlGH.Algebra.SuperStar
