module

public import SymPlGH.Evaluation.Odd.Codes.CutMatrix
public import SymPlGH.Evaluation.Odd.Codes.BimBlockReading
public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre
public import SymPlGH.Evaluation.Odd.Record.Support.SupportBlocks

/-!
# A finite `*`-superalgebra read in unitary coordinates of a block (Section 27)

Section 15 and Lemma 15.17 (the graded-simple blocks of the vacuum, special with the standard
form), Lemma 15.21 (the separability tensor).

For a finite `*`-superalgebra `B` and unitary coordinates `U : P → Fin B.N` of a finite set `P`, the product, the
unit and the super flip of the parity of `B` read in `U` (`chartMul`, `chartUnit`, `chartFlip`) satisfy the matrix
equations consumed by the laws at the cut of `CutMatrix`: associativity and the unit laws in the form of
`BlockReading.cut_assoc`, `cut_unit_mul`, `cut_mul_unit` (`chart_assoc`, `chart_unit_left`, `chart_unit_right`),
the loops `m mᴴ = τ(1)`, `uᴴ u = τ(1)` of a graded-simple standard `B` (`chart_loop`, `chart_unitNorm`), and the
separability expression of the product, the unit and the super flip, which is the separability operator of `B`
read in `U` (`chart_sep`), a multiple of the projection onto the unit when `B` is graded-simple
(`chart_sep_of_gradedSimple`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Symmetric
  OrderedCoordinateMatrix
open scoped Kronecker

section Generic

variable {X Y Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q]

/-- The column of a vector. -/
def colOfVec (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun i _ => v i

/-- Multiplying the first pair acts on a triple tensor by multiplying the first two vectors. -/
theorem multiplyFirstPair_mulVec' (M : Matrix X (X × X) ℂ) (x y z : X → ℂ) :
    multiplyFirstPair M *ᵥ vecTensor x (vecTensor y z) = vecTensor (M *ᵥ vecTensor x y) z := by
  funext ⟨a, c⟩
  simp only [multiplyFirstPair, mulVec, dotProduct, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
    vecTensor, Fintype.sum_prod_type, id_eq, Equiv.prodAssoc_symm_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single c (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- Inserting a left unit from the vector `a` acts on `y` as the tensor `a ⊗ y`. -/
theorem insertLeftUnit_mulVec' (a y : X → ℂ) : insertLeftUnit (colOfVec a) *ᵥ y = vecTensor a y := by
  funext ⟨p, q⟩
  simp [insertLeftUnit, colOfVec, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor]

/-- Inserting a right unit from the vector `a` acts on `y` as the tensor `y ⊗ a`. -/
theorem insertRightUnit_mulVec' (a y : X → ℂ) : insertRightUnit (colOfVec a) *ᵥ y = vecTensor y a := by
  funext ⟨p, q⟩
  simp [insertRightUnit, colOfVec, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor, mul_comm]

/-- Two matrices agree when they agree on every vector. -/
theorem mat_ext_mulVec' {M M' : Matrix Q Y ℂ} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simp only [Matrix.toLin'_apply, h v])

/-- Two matrices on a triple product agree when they agree on the tensors of three vectors. -/
theorem mat_ext_triple {M M' : Matrix Q (X × (X × X)) ℂ}
    (h : ∀ x y z, M *ᵥ vecTensor x (vecTensor y z) = M' *ᵥ vecTensor x (vecTensor y z)) : M = M' := by
  ext k ⟨i, j, l⟩
  have e : vecTensor (Pi.single i (1 : ℂ)) (vecTensor (Pi.single j (1 : ℂ)) (Pi.single l (1 : ℂ))) =
      Pi.single (i, j, l) 1 := by
    funext ⟨a, b, c⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hc : c = l <;>
      simp [vecTensor, ha, hb, hc]
  have := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) k
  rw [e, mulVec_single_one, mulVec_single_one] at this
  simpa using this

end Generic

section Chart

variable {P : Type} [Fintype P] [DecidableEq P] (B : FinSuperStarAlgebra) (U : Matrix P (Fin B.N) ℂ)

/-- The product of `B` read in the coordinates `U`. -/
def chartMul : Matrix P (P × P) ℂ := U * B.m * (Uᴴ ⊗ₖ Uᴴ)

/-- The unit of `B` read in the coordinates `U`, as a column. -/
def chartUnit : Matrix P Unit ℂ := colOfVec (U *ᵥ B.u)

/-- The super flip of the parity of `B` read in the coordinates `U`. -/
def chartFlip : Matrix (P × P) (P × P) ℂ := (U ⊗ₖ U) * superFlipFin B.γ B.γ * (Uᴴ ⊗ₖ Uᴴ)

variable {B U}

/-- The chart multiplication acts on a tensor through the algebra multiplication. -/
theorem chartMul_mulVec (x y : P → ℂ) :
    chartMul B U *ᵥ vecTensor x y = U *ᵥ B.mul (Uᴴ *ᵥ x) (Uᴴ *ᵥ y) := by
  rw [chartMul, ← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_vecTensor]
  rfl

variable (hU : Uᴴ * U = 1)
include hU

/-- `Uᴴ` undoes `U` on vectors. -/
theorem conjTranspose_mulVec_mulVec' (y : Fin B.N → ℂ) : Uᴴ *ᵥ (U *ᵥ y) = y := by
  rw [mulVec_mulVec, hU, one_mulVec]

/-- **Associativity in the coordinates `U`.** -/
theorem chart_assoc : chartMul B U * multiplyFirstPair (chartMul B U) =
    chartMul B U * ((1 : Matrix P P ℂ) ⊗ₖ chartMul B U) := by
  refine mat_ext_triple fun x y z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, multiplyFirstPair_mulVec', kron_mulVec_vecTensor, one_mulVec,
    chartMul_mulVec, chartMul_mulVec, chartMul_mulVec, chartMul_mulVec, conjTranspose_mulVec_mulVec' hU,
    conjTranspose_mulVec_mulVec' hU, B.mul_assoc']

/-- **The left unit law in the coordinates `U`.** -/
theorem chart_unit_left (hU' : U * Uᴴ = 1) : chartMul B U * insertLeftUnit (chartUnit B U) = 1 := by
  refine mat_ext_mulVec' fun v => ?_
  rw [← mulVec_mulVec, chartUnit, insertLeftUnit_mulVec', chartMul_mulVec, conjTranspose_mulVec_mulVec' hU,
    B.one_mul', mulVec_mulVec, hU', one_mulVec]

/-- **The right unit law in the coordinates `U`.** -/
theorem chart_unit_right (hU' : U * Uᴴ = 1) : chartMul B U * insertRightUnit (chartUnit B U) = 1 := by
  refine mat_ext_mulVec' fun v => ?_
  rw [← mulVec_mulVec, chartUnit, insertRightUnit_mulVec', chartMul_mulVec, conjTranspose_mulVec_mulVec' hU,
    B.mul_one', mulVec_mulVec, hU', one_mulVec]

/-- **The loop of the product in the coordinates `U`**: `m mᴴ = τ(1)` for a graded-simple standard `B`. -/
theorem chart_loop (hU' : U * Uᴴ = 1) (hB : B.GradedSimple) (hstd : B.Standard) :
    chartMul B U * (chartMul B U)ᴴ = (B.τ B.u) • (1 : Matrix P P ℂ) := by
  have hUU : (Uᴴ ⊗ₖ Uᴴ) * (Uᴴ ⊗ₖ Uᴴ)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, ← mul_kronecker_mul, hU, one_kronecker_one]
  rw [chartMul, conjTranspose_mul, conjTranspose_mul]
  calc U * B.m * (Uᴴ ⊗ₖ Uᴴ) * ((Uᴴ ⊗ₖ Uᴴ)ᴴ * (B.mᴴ * Uᴴ))
      = U * (B.m * ((Uᴴ ⊗ₖ Uᴴ) * (Uᴴ ⊗ₖ Uᴴ)ᴴ) * B.mᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = (B.τ B.u) • (1 : Matrix P P ℂ) := by
      rw [hUU, Matrix.mul_one, FinSuperStarAlgebra.m_mul_conjTranspose_m hB hstd, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hU']

/-- **The squared norm of the unit in the coordinates `U`**: `uᴴ u = τ(1)`. -/
theorem chart_unitNorm : (chartUnit B U)ᴴ * chartUnit B U = (B.τ B.u) • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst hij
  have h := inner_unitary U hU B.u B.u
  simp only [FinSuperStarAlgebra.inner] at h
  simp only [chartUnit, colOfVec, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  change ∑ k, star ((U *ᵥ B.u) k) * (U *ᵥ B.u) k = star B.u ⬝ᵥ B.u
  rw [← h]
  rfl

end Chart

/-! ### The separability expression -/

section Sep

variable {P : Type} [Fintype P] [DecidableEq P]

/-- **The separability expression** of a product `M`, a unit `u` and a crossing `F`: the cup `M^* u`, the second
leg crossed with the input and multiplied, then multiplied with the first leg (the matrix form of `sepMorW`). -/
def sepExpr (M : Matrix P (P × P) ℂ) (u : Matrix P Unit ℂ) (F : Matrix (P × P) (P × P) ℂ) : Matrix P P ℂ :=
  M * ((1 : Matrix P P ℂ) ⊗ₖ (M * F)) * assocMat P P P * (Mᴴ ⊗ₖ (1 : Matrix P P ℂ)) * insertLeftUnit u

/-- The reassociation matrix intertwines triple Kronecker powers. -/
theorem assocMat_mul_kron {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix P Y ℂ) :
    assocMat P P P * ((A ⊗ₖ A) ⊗ₖ A) = (A ⊗ₖ (A ⊗ₖ A)) * assocMat Y Y Y := by
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [assocMat, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_assoc]

variable {B : FinSuperStarAlgebra} {U : Matrix P (Fin B.N) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
include hU

/-- The chart multiplication through `U ⊗ₖ U` is `U` after the algebra multiplication. -/
theorem chartMul_mul_kron : chartMul B U * (U ⊗ₖ U) = U * B.m := by
  rw [chartMul, Matrix.mul_assoc, ← mul_kronecker_mul, hU, one_kronecker_one, Matrix.mul_one]

/-- The adjoint chart multiplication times `U` is `U ⊗ₖ U` times the adjoint algebra
    multiplication. -/
theorem chartMul_adj_mul : (chartMul B U)ᴴ * U = (U ⊗ₖ U) * B.mᴴ := by
  rw [chartMul, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- The chart multiplication after the chart flip, precomposed with `U ⊗ₖ U`, is `U` times the code
    multiplication followed by the super flip: `chartMul B U * chartFlip B U * (U ⊗ₖ U) = U * (B.m
    * superFlipFin B.γ B.γ)`. -/
theorem chartMul_flip_mul_kron :
    chartMul B U * chartFlip B U * (U ⊗ₖ U) = U * (B.m * superFlipFin B.γ B.γ) := by
  have hUU : (Uᴴ ⊗ₖ Uᴴ) * (U ⊗ₖ U) = 1 := by rw [← mul_kronecker_mul, hU, one_kronecker_one]
  rw [chartMul, chartFlip]
  simp only [Matrix.mul_assoc]
  rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ) (U ⊗ₖ U), hUU, Matrix.one_mul]

include hU' in
/-- **The separability expression in the coordinates `U` is the separability operator of `B`.** -/
theorem chart_sep : sepExpr (chartMul B U) (chartUnit B U) (chartFlip B U) = U * B.sep * Uᴴ := by
  refine mat_ext_mulVec' fun z => ?_
  have hz : z = U *ᵥ (Uᴴ *ᵥ z) := by rw [mulVec_mulVec, hU', one_mulVec]
  have h3 : (chartMul B U)ᴴ *ᵥ (U *ᵥ B.u) = (U ⊗ₖ U) *ᵥ (B.mᴴ *ᵥ B.u) := by
    rw [mulVec_mulVec, chartMul_adj_mul hU, ← mulVec_mulVec]
  have h4 : vecTensor ((U ⊗ₖ U) *ᵥ (B.mᴴ *ᵥ B.u)) z =
      ((U ⊗ₖ U) ⊗ₖ U) *ᵥ vecTensor (B.mᴴ *ᵥ B.u) (Uᴴ *ᵥ z) := by
    rw [kron_mulVec_vecTensor, ← hz]
  have h5 : ∀ v, assocMat P P P *ᵥ (((U ⊗ₖ U) ⊗ₖ U) *ᵥ v) =
      (U ⊗ₖ (U ⊗ₖ U)) *ᵥ (assocMat (Fin B.N) (Fin B.N) (Fin B.N) *ᵥ v) := by
    intro v
    rw [mulVec_mulVec, assocMat_mul_kron, ← mulVec_mulVec]
  have h6 : ∀ v, ((1 : Matrix P P ℂ) ⊗ₖ (chartMul B U * chartFlip B U)) *ᵥ ((U ⊗ₖ (U ⊗ₖ U)) *ᵥ v) =
      (U ⊗ₖ U) *ᵥ (((1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ (B.m * superFlipFin B.γ B.γ)) *ᵥ v) := by
    intro v
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      chartMul_flip_mul_kron hU]
  have h7 : ∀ w, chartMul B U *ᵥ ((U ⊗ₖ U) *ᵥ w) = U *ᵥ (B.m *ᵥ w) := by
    intro w
    rw [mulVec_mulVec, chartMul_mul_kron hU, ← mulVec_mulVec]
  have hsep := FinSuperStarAlgebra.sep_mulVec_eq (A := B) (Uᴴ *ᵥ z)
  rw [← assocMat_eq_ofEquiv (Fin B.N) (Fin B.N) (Fin B.N)] at hsep
  simp only [sepExpr, ← mulVec_mulVec]
  rw [chartUnit, insertLeftUnit_mulVec', kron_mulVec_vecTensor, one_mulVec, h3, h4, h5, h6, h7, ← hsep]

include hU' in
/-- **Separability in the coordinates `U`** (Lemma 15.21): when the separability operator of `B` is `c` times the
projection onto the unit, so is the separability expression of its product, unit and super flip read in `U`. -/
theorem chart_sep_eq {c : ℂ} (hc : B.sep = c • vecMulVec B.u (star B.u)) :
    sepExpr (chartMul B U) (chartUnit B U) (chartFlip B U) = c • (chartUnit B U * (chartUnit B U)ᴴ) := by
  rw [chart_sep hU hU', hc, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  simp only [chartUnit, colOfVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, vecMulVec_apply,
    Fintype.sum_unique, mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul,
    star_sum, star_mul', Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end Sep

end SymPlGH.Evaluation.Odd.Codes
