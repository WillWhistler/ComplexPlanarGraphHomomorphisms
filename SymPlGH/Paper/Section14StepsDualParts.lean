module

public import SymPlGH.Paper.Section14StepsNumberedMultiplicities

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dual of a numbered part (Section 14.3, before Lemma 14.33)

For an algebra of numberings `N` with simple summands given by matrix units, a wire `X` that the list
wire passes by `P : N ⊗ X → X ⊗ N` (supported on `N`, unitary onto `X ⊗ N`, carrying the unit across)
and the dual wire `X^∨`, passed by the mate `D` of `P` (`D (j, h) (t, i) = conj P (j, t) (h, i)`):

* `dualPair`: the pairing `pair : (N ⊗ X^∨) ⊗_N (N ⊗ X) → N`, `pair(y, x) = ∑_i y_i (P x)_i`;
  `pair_snake_left`, `pair_snake_right`: the two snake identities, the cup being
  `cup(1) = ∑_i (1 ⊗ e_i) ⊗_N (1 ⊗ ē_i)`;
* `cupMate`: the mate `T^∨` of a map `T` of `N ⊗ X` commuting with both actions;
  `cupMate_apply_cups`: `T^∨ = (pair ⊗ 1)(1 ⊗ T ⊗ 1)(1 ⊗ cup)`;
* (14.mate): `cupMate_cup` (`(T ⊗ 1) cup = (1 ⊗ T^∨) cup`), `pair_cupMate`
  (`pair (T^∨ ⊗ 1) = pair (1 ⊗ T)`), `cupMate_mul` (`(ST)^∨ = T^∨ S^∨`);
* `cupMate_commutes`: `T^∨` commutes with both actions; `cupMate_idem`;
* `cupMate_Theta`: for `Θ_i(η ⊗ x) = ∑_g η γ_i(e_g) ⊗ Q_g x`,
  `Θ_i^∨(w) = ∑_g (1 ⊗ Q_gᵀ)(w · γ_i(e_g))`;
* `pairMult_cupMate`: the multiplicity of `(γ', γ)` in the range of `T^∨` is that of `(γ, γ')` in the
  range of `T`; `dual_matching`: the dual of a single numbered part with the matching `λ` is single,
  with the inverse matching (the second half of Lemma 14.33).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualParts

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsNumberedMultiplicities SymPlGH.Paper.StepsNumberedStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-! ### Blocks -/

/-- The block `(i, j)` of a matrix on `X ⊗ N`, a matrix on `N`. -/
def blkR (M : Matrix (Y × K) (Y × K) ℂ) (i j : Y) : Matrix K K ℂ := Matrix.of fun k k' => M (i, k) (j, k')

/-- The block `(i, j)` of a matrix on `N ⊗ X`, a matrix on `N`. -/
def blkL (M : Matrix (K × Y) (K × Y) ℂ) (i j : Y) : Matrix K K ℂ := Matrix.of fun k k' => M (k, i) (k', j)

theorem blkR_mul (M M' : Matrix (Y × K) (Y × K) ℂ) (i j : Y) :
    blkR (M * M') i j = ∑ a, blkR M i a * blkR M' a j := by
  ext k k'
  simp [blkR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blkL_mul (M M' : Matrix (K × Y) (K × Y) ℂ) (i j : Y) :
    blkL (M * M') i j = ∑ a, blkL M i a * blkL M' a j := by
  ext k k'
  simp only [blkL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.of_apply]
  exact Finset.sum_comm

theorem blkR_one_kron (Rm : Matrix K K ℂ) (i j : Y) :
    blkR ((1 : Matrix Y Y ℂ) ⊗ₖ Rm) i j = if i = j then Rm else 0 := by
  ext k k'
  by_cases h : i = j <;> simp [blkR, Matrix.one_apply, h]

theorem blkL_kron_one (Lm : Matrix K K ℂ) (i j : Y) :
    blkL (Lm ⊗ₖ (1 : Matrix Y Y ℂ)) i j = if i = j then Lm else 0 := by
  ext k k'
  by_cases h : i = j <;> simp [blkL, Matrix.one_apply, h]

theorem blkL_ext {M M' : Matrix (K × Y) (K × Y) ℂ} (h : ∀ i j, blkL M i j = blkL M' i j) : M = M' := by
  ext ⟨k, i⟩ ⟨k', j⟩
  have := congrFun (congrFun (congrArg (fun B : Matrix K K ℂ => B) (h i j)) k) k'
  simpa [blkL] using this

theorem blkL_sum {ι : Type} [Fintype ι] (f : ι → Matrix (K × Y) (K × Y) ℂ) (i j : Y) :
    blkL (∑ g, f g) i j = ∑ g, blkL (f g) i j := by
  ext k k'
  simp [blkL, Matrix.sum_apply]

theorem trace_blkR (M : Matrix (Y × K) (Y × K) ℂ) : M.trace = ∑ i, (blkR M i i).trace := by
  simp [Matrix.trace, blkR, Fintype.sum_prod_type]

theorem trace_blkL (M : Matrix (K × Y) (K × Y) ℂ) : M.trace = ∑ i, (blkL M i i).trace := by
  simp only [Matrix.trace, blkL, Fintype.sum_prod_type, Matrix.diag, Matrix.of_apply]
  exact Finset.sum_comm

theorem mulVec_blkR (M : Matrix (Y × K) (Y × K) ℂ) (v : Y × K → ℂ) (i : Y) :
    (fun k => (M *ᵥ v) (i, k)) = ∑ a, blkR M i a *ᵥ (fun k => v (a, k)) := by
  ext k
  simp [blkR, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-! ### The product of `N` -/

theorem mul_assoc_num (x y z : K → ℂ) : A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  rw [← lmul_vec, ← lmul_mul, ← Matrix.mulVec_mulVec, lmul_vec, lmul_vec]

theorem dualMul_sum_right {ι : Type} [Fintype ι] (x : K → ℂ) (f : ι → K → ℂ) :
    A.mul x (∑ g, f g) = ∑ g, A.mul x (f g) := by
  simp only [← lmul_vec, Matrix.mulVec_sum]

theorem dualMul_sum_left {ι : Type} [Fintype ι] (f : ι → K → ℂ) (y : K → ℂ) :
    A.mul (∑ g, f g) y = ∑ g, A.mul (f g) y := by
  simp only [← rmul_vec, Matrix.mulVec_sum]

theorem dualMul_smul_right (x : K → ℂ) (c : ℂ) (y : K → ℂ) : A.mul x (c • y) = c • A.mul x y := by
  simp only [← lmul_vec, Matrix.mulVec_smul]

theorem lmul_eq_rmul_of {z : K → ℂ} (h : ∀ w, A.InNum w → A.mul z w = A.mul w z) :
    leftMulM A.m z = rightMulM A.m z := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change leftMulM A.m z *ᵥ v = rightMulM A.m z *ᵥ v
  have hv : A.InNum (A.O *ᵥ v) := by unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem]
  rw [← A.leftMulM_O, ← A.rightMulM_O, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lmul_vec,
    rmul_vec, h _ hv]

/-! ### The chart of a map through the passage -/

/-- The vector `x ⊗ e_j` of `N ⊗ X`. -/
def vecL (x : K → ℂ) (j : Y) : K × Y → ℂ := fun q => if q.2 = j then x q.1 else 0

/-- The vector `e_j ⊗ x` of `X ⊗ N`. -/
def vecR (j : Y) (x : K → ℂ) : Y × K → ℂ := fun q => if q.1 = j then x q.2 else 0

/-- The vector `e_j ⊗ 1` of `X ⊗ N`. -/
abbrev numUnitR (j : Y) : Y × K → ℂ := vecR j A.u

/-- The vector `1 ⊗ e_j` of `N ⊗ X` (and `1 ⊗ ē_j` of `N ⊗ X^∨`). -/
abbrev numUnitL (j : Y) : K × Y → ℂ := vecL A.u j

/-- The chart `P T P⁻¹` of a map `T` of `N ⊗ X`, a map of `X ⊗ N`. -/
def numChart (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) : Matrix (Y × K) (Y × K) ℂ :=
  P * T * Pᴴ

/-- The coefficient `t_{ij} ∈ N` of a map `T`: the block `(i, j)` of its chart applied to `1`. -/
def mateCoef (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) (i j : Y) : K → ℂ :=
  fun k => (numChart P T *ᵥ numUnitR A j) (i, k)

/-- **The mate `T^∨` of a map `T` of `N ⊗ X`**, a map of `N ⊗ X^∨`: its block `(i, j)` is the right
multiplication by `t_{ji}`. (`cupMate_apply_cups` shows that it is
`(pair ⊗ 1)(1 ⊗ T ⊗ 1)(1 ⊗ cup)`.) -/
def cupMate (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) : Matrix (K × Y) (K × Y) ℂ :=
  Matrix.of fun p q => rightMulM A.m (mateCoef A P T q.2 p.2) p.1 q.1

theorem blkL_cupMate (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) (i j : Y) :
    blkL (cupMate A P T) i j = rightMulM A.m (mateCoef A P T j i) := by
  ext k k'
  simp [blkL, cupMate]

theorem mateCoef_eq_blk (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) (i j : Y) :
    mateCoef A P T i j = blkR (numChart P T) i j *ᵥ A.u := by
  have h := mulVec_blkR (numChart P T) (numUnitR A j) i
  unfold mateCoef
  rw [h]
  rw [Finset.sum_eq_single j]
  · congr 1
    ext k; simp [vecR]
  · intro a _ ha
    rw [show (fun k => numUnitR A j (a, k)) = 0 by ext k; simp [vecR, ha], Matrix.mulVec_zero]
  · simp

theorem blkR_one_kron_mul (Rm : Matrix K K ℂ) (M : Matrix (Y × K) (Y × K) ℂ) (i j : Y) :
    blkR (((1 : Matrix Y Y ℂ) ⊗ₖ Rm) * M) i j = Rm * blkR M i j := by
  rw [blkR_mul]; simp [blkR_one_kron]

theorem blkR_mul_one_kron (M : Matrix (Y × K) (Y × K) ℂ) (Rm : Matrix K K ℂ) (i j : Y) :
    blkR (M * ((1 : Matrix Y Y ℂ) ⊗ₖ Rm)) i j = blkR M i j * Rm := by
  rw [blkR_mul]; simp [blkR_one_kron]

theorem blkL_kron_one_mul (Lm : Matrix K K ℂ) (M : Matrix (K × Y) (K × Y) ℂ) (i j : Y) :
    blkL ((Lm ⊗ₖ (1 : Matrix Y Y ℂ)) * M) i j = Lm * blkL M i j := by
  rw [blkL_mul]; simp [blkL_kron_one]

theorem blkL_mul_kron_one (M : Matrix (K × Y) (K × Y) ℂ) (Lm : Matrix K K ℂ) (i j : Y) :
    blkL (M * (Lm ⊗ₖ (1 : Matrix Y Y ℂ))) i j = blkL M i j * Lm := by
  rw [blkL_mul]; simp [blkL_kron_one]

theorem kron_one_mulVec_vecL (Lm : Matrix K K ℂ) (x : K → ℂ) (j : Y) :
    (Lm ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ vecL x j = vecL (Lm *ᵥ x) j := by
  ext ⟨k, i⟩
  simp only [vecL, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem one_kron_mulVec_vecR (Rm : Matrix K K ℂ) (x : K → ℂ) (j : Y) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Rm) *ᵥ vecR j x = vecR j (Rm *ᵥ x) := by
  ext ⟨i, k⟩
  simp only [vecR, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The vector `P (x ⊗ e_j)` of `X ⊗ N`. -/
theorem mulVec_vecL (P : Matrix (Y × K) (K × Y) ℂ) (x : K → ℂ) (j : Y) (i : Y) (k : K) :
    (P *ᵥ vecL x j) (i, k) = ∑ h, P (i, k) (h, j) * x h := by
  simp [vecL, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- A map of `X ⊗ N` commuting with the right multiplications commutes with the left action. -/
def RightLinear (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) : Prop :=
  ∀ w, A.InNum w → T * rhoPass A P w = rhoPass A P w * T

variable {A}

theorem RightLinear.mul {P : Matrix (Y × K) (K × Y) ℂ} {S T : Matrix (K × Y) (K × Y) ℂ}
    (hS : RightLinear A P S) (hT : RightLinear A P T) : RightLinear A P (S * T) := by
  intro w hw
  rw [Matrix.mul_assoc, hT w hw, ← Matrix.mul_assoc, hS w hw, Matrix.mul_assoc]

section Chart

variable {P : Matrix (Y × K) (K × Y) ℂ} (proj : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * P = P)
  (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coiso : P * Pᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
  (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) = if y' = y then A.u v else 0)
  (hu : A.InNum A.u)

include proj in
theorem projH : Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = Pᴴ := by
  have h := congrArg Matrix.conjTranspose proj
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, A.O_adj] at h

include proj iso coiso in
theorem O_kron_projH : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Pᴴ = Pᴴ := by
  conv_rhs => rw [← projH proj, ← coiso, ← Matrix.mul_assoc, iso]

include proj in
theorem chart_supp_left (T : Matrix (K × Y) (K × Y) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * numChart P T = numChart P T := by
  unfold numChart; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj]

include proj in
theorem chart_supp_right (T : Matrix (K × Y) (K × Y) ℂ) :
    numChart P T * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = numChart P T := by
  unfold numChart; rw [Matrix.mul_assoc, projH proj]

include coiso in
theorem chart_comm {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T) {w : K → ℂ} (hw : A.InNum w) :
    numChart P T * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * numChart P T := by
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * (P * Pᴴ) := by
    rw [coiso, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.rightMulM_O]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) =
      (P * Pᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) := by
    rw [coiso, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_rightMulM]
  have h := hT w hw
  unfold rhoPass at h
  unfold numChart
  calc P * T * Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w)
      = P * (T * (Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * P)) * Pᴴ := by
        conv_lhs => rw [e1]
        simp only [Matrix.mul_assoc]
    _ = P * (Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * P * T) * Pᴴ := by rw [h]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * (P * T * Pᴴ) := by
        conv_rhs => rw [e2]
        simp only [Matrix.mul_assoc]

include proj coiso in
/-- **The blocks of the chart are left multiplications**: `(P T P⁻¹)_{ij} = λ(t_{ij})`. -/
theorem blk_chart {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T) (i j : Y) :
    A.InNum (mateCoef A P T i j) ∧ blkR (numChart P T) i j = leftMulM A.m (mateCoef A P T i j) := by
  rw [mateCoef_eq_blk]
  refine eq_lm_of_commute_rm A _ ?_ ?_ ?_
  · rw [← blkR_one_kron_mul, chart_supp_left proj]
  · rw [← blkR_mul_one_kron, chart_supp_right proj]
  · intro w hw
    rw [← blkR_mul_one_kron, ← blkR_one_kron_mul, chart_comm coiso hT hw]

include unit in
theorem mulVec_unitL (j : Y) : P *ᵥ numUnitL A j = numUnitR A j := by
  ext ⟨i, k⟩
  rw [mulVec_vecL]
  have := unit i k j
  simp only [vecR]
  rw [← this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include iso unit hu in
theorem adj_mulVec_unitR (j : Y) : Pᴴ *ᵥ numUnitR A j = numUnitL A j := by
  rw [← mulVec_unitL unit, Matrix.mulVec_mulVec, iso, kron_one_mulVec_vecL, hu]

include proj iso unit hu in
theorem chart_mul {S T : Matrix (K × Y) (K × Y) ℂ} (hT : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T) :
    numChart P (S * T) = numChart P S * numChart P T := by
  unfold numChart
  rw [show P * S * Pᴴ * (P * T * Pᴴ) = P * S * (Pᴴ * P * T) * Pᴴ by simp only [Matrix.mul_assoc], iso, hT]
  simp only [Matrix.mul_assoc]

include proj iso coiso unit hu in
/-- `t^{ST}_{ij} = ∑_a s_{ia} t_{aj}`. -/
theorem mateCoef_mul {S T : Matrix (K × Y) (K × Y) ℂ} (hS : RightLinear A P S)
    (hT : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T) (i j : Y) :
    mateCoef A P (S * T) i j = ∑ a, A.mul (mateCoef A P S i a) (mateCoef A P T a j) := by
  have h1 : mateCoef A P (S * T) i j = fun k => (numChart P S *ᵥ (numChart P T *ᵥ numUnitR A j)) (i, k) := by
    unfold mateCoef; rw [chart_mul proj iso unit hu hT, Matrix.mulVec_mulVec]
  rw [h1, mulVec_blkR]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(blk_chart proj coiso hS i a).2, lmul_vec]
  rfl

include proj iso coiso unit hu in
/-- **`(ST)^∨ = T^∨ S^∨`** (14.mate). -/
theorem cupMate_mul {S T : Matrix (K × Y) (K × Y) ℂ} (hS : RightLinear A P S)
    (hT : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T) :
    cupMate A P (S * T) = cupMate A P T * cupMate A P S := by
  refine blkL_ext fun i j => ?_
  rw [blkL_mul, blkL_cupMate, mateCoef_mul proj iso coiso unit hu hS hT, rmul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [blkL_cupMate, blkL_cupMate, A.rightMulM_mul]

include iso unit hu in
theorem mateCoef_lact {w : K → ℂ} (hw : A.InNum w) (i j : Y) :
    mateCoef A P (A.lact w) i j = fun k => ∑ h, P (i, k) (h, j) * w h := by
  ext k
  unfold mateCoef numChart
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adj_mulVec_unitR iso unit hu, NumAlg.lact,
    kron_one_mulVec_vecL, lmul_vec, mul_unit_of_inNum A hw, mulVec_vecL]

include iso unit hu in
/-- **The mate of the left action is the right action of the dual**: `λ_X(w)^∨ = ρ_{X^∨}(w)`. -/
theorem cupMate_lact {D : Matrix (Y × K) (K × Y) ℂ} (hD : ∀ j h t i, D (j, h) (t, i) = star (P (j, t) (h, i)))
    {w : K → ℂ} (hw : A.InNum w) : cupMate A P (A.lact w) = A.ract D w := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [cupMate, Matrix.of_apply, mateCoef_lact iso unit hu hw, NumAlg.ract, rightActM, rightMulM,
    Matrix.conjTranspose_apply, hD, star_star]

include proj coiso in
theorem chart_rho (w : K → ℂ) : numChart P (rhoPass A P w) = (1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w := by
  unfold numChart rhoPass
  rw [show P * (Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * P) * Pᴴ =
      (P * Pᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * (P * Pᴴ) by simp only [Matrix.mul_assoc],
    coiso, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    A.O_rightMulM, A.rightMulM_O]

include proj coiso in
theorem mateCoef_rho {w : K → ℂ} (hw : A.InNum w) (i j : Y) :
    mateCoef A P (rhoPass A P w) i j = if i = j then w else 0 := by
  rw [mateCoef_eq_blk, chart_rho proj coiso, blkR_one_kron]
  split_ifs
  · rw [rmul_vec, unit_mul_of_inNum A hw]
  · exact Matrix.zero_mulVec _

include proj coiso in
/-- **The mate of the right action by a central element is the left action of the dual.** -/
theorem cupMate_rho {z : K → ℂ} (hz : A.InNum z) (hc : leftMulM A.m z = rightMulM A.m z) :
    cupMate A P (rhoPass A P z) = A.lact z := by
  refine blkL_ext fun i j => ?_
  rw [blkL_cupMate, mateCoef_rho proj coiso hz, NumAlg.lact, blkL_kron_one]
  by_cases h : i = j
  · subst h; simp [hc]
  · simp [h, Ne.symm h, rmul_zero']

include coiso in
theorem rightLinear_rho {z : K → ℂ} (hc : leftMulM A.m z = rightMulM A.m z) :
    RightLinear A P (rhoPass A P z) := by
  intro w _
  rw [rho_mul coiso, rho_mul coiso]
  congr 1
  rw [← rmul_vec, ← hc, lmul_vec]

theorem rightLinear_lact (hρ : ∀ w, A.InNum w → A.ract P w = rhoPass A P w) (x : K → ℂ) :
    RightLinear A P (A.lact x) := fun _ hw => lact_rho_comm hρ hw

end Chart

/-! ### The mate commutes with both actions -/

theorem isMap_cupMate (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) :
    A.IsMap (cupMate A P T) := by
  constructor
  · refine blkL_ext fun i j => ?_
    rw [blkL_kron_one_mul, blkL_cupMate, A.O_rightMulM]
  · refine blkL_ext fun i j => ?_
    rw [blkL_mul_kron_one, blkL_cupMate, A.rightMulM_O]

theorem cupMate_lact_comm (P : Matrix (Y × K) (K × Y) ℂ) (T : Matrix (K × Y) (K × Y) ℂ) (w : K → ℂ) :
    cupMate A P T * A.lact w = A.lact w * cupMate A P T := by
  refine blkL_ext fun i j => ?_
  rw [NumAlg.lact, blkL_mul_kron_one, blkL_kron_one_mul, blkL_cupMate, A.rmul_lmul_comm]


/-! ### The pairing, the cup and the snake identities -/

variable (A) in
/-- **The pairing** `pair : (N ⊗ X^∨) ⊗_N (N ⊗ X) → N` with the numbering adjoined,
`pair(y, x) = ∑_i y_i (P x)_i`: the coefficient of `x` is passed across `X` and paired with the dual
letter of `y`. It is left `N`-linear in `y` and right `N`-linear in `x`. -/
def dualPair (P : Matrix (Y × K) (K × Y) ℂ) (y x : K × Y → ℂ) : K → ℂ :=
  ∑ i, A.mul (fun k => y (k, i)) (fun k => (P *ᵥ x) (i, k))

theorem mulVec_blkL (M : Matrix (K × Y) (K × Y) ℂ) (v : K × Y → ℂ) (i : Y) :
    (fun k => (M *ᵥ v) (k, i)) = ∑ a, blkL M i a *ᵥ (fun k => v (k, a)) := by
  ext k
  simp only [blkL, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Matrix.of_apply]
  exact Finset.sum_comm

theorem sum_vecL (y : K × Y → ℂ) : ∑ i, vecL (fun k => y (k, i)) i = y := by
  ext ⟨k, j⟩
  simp [vecL, Finset.sum_apply]

theorem sum_vecR (v : Y × K → ℂ) : ∑ i, vecR i (fun k => v (i, k)) = v := by
  ext ⟨j, k⟩
  simp [vecR, Finset.sum_apply]

theorem inNum_slice {y : K × Y → ℂ} (hy : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ y = y) (i : Y) :
    A.InNum (fun k => y (k, i)) := by
  unfold NumAlg.InNum
  ext k
  conv_rhs => rw [← hy]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem inNum_sliceR {v : Y × K → ℂ} (hv : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) *ᵥ v = v) (i : Y) :
    A.InNum (fun k => v (i, k)) := by
  unfold NumAlg.InNum
  ext k
  conv_rhs => rw [← hv]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

section Cups

variable {P : Matrix (Y × K) (K × Y) ℂ} (proj : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * P = P)
  (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coiso : P * Pᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
  (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) = if y' = y then A.u v else 0)
  (hu : A.InNum A.u)

include proj coiso in
/-- **`pair (T^∨ ⊗ 1) = pair (1 ⊗ T)`** (14.mate). -/
theorem pair_cupMate {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T)
    (hO : T * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = T) (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
    (y x : K × Y → ℂ) :
    dualPair A P (cupMate A P T *ᵥ y) x = dualPair A P y (T *ᵥ x) := by
  have hPT : P * T = numChart P T * P := by
    unfold numChart; rw [Matrix.mul_assoc _ Pᴴ, iso, Matrix.mul_assoc, hO]
  simp only [dualPair, mulVec_blkL, blkL_cupMate, rmul_vec, dualMul_sum_left]
  rw [show P *ᵥ (T *ᵥ x) = numChart P T *ᵥ (P *ᵥ x) by rw [Matrix.mulVec_mulVec, hPT, ← Matrix.mulVec_mulVec]]
  simp only [mulVec_blkR]
  simp only [(blk_chart proj coiso hT _ _).2, lmul_vec, dualMul_sum_right, mul_assoc_num]
  exact Finset.sum_comm

theorem dualPair_unitL (y : K × Y → ℂ) (i : Y) (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) =
    if y' = y then A.u v else 0) :
    dualPair A P y (numUnitL A i) = A.mul (fun k => y (k, i)) A.u := by
  unfold dualPair
  rw [mulVec_unitL unit, Finset.sum_eq_single i]
  · simp [vecR]
  · intro a _ ha
    rw [show (fun k => vecR i A.u (a, k)) = 0 by ext k; simp [vecR, ha], ← lmul_vec, Matrix.mulVec_zero]
  · simp

include unit in
/-- **The second snake identity** `(pair ⊗ 1)(1 ⊗ cup) = 1` on `N ⊗ X^∨`, the cup being
`cup(1) = ∑_i (1 ⊗ e_i) ⊗_N (1 ⊗ ē_i)`: `∑_i λ(pair(y, 1 ⊗ e_i)) (1 ⊗ ē_i) = y`. -/
theorem pair_snake_right {y : K × Y → ℂ} (hy : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ y = y) :
    ∑ i, A.lact (dualPair A P y (numUnitL A i)) *ᵥ numUnitL A i = y := by
  conv_rhs => rw [← sum_vecL y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualPair_unitL y i unit, mul_unit_of_inNum A (inNum_slice hy i), NumAlg.lact,
    kron_one_mulVec_vecL, lmul_vec, mul_unit_of_inNum A (inNum_slice hy i)]

include proj iso unit in
/-- **The first snake identity** `(1 ⊗ pair)(cup ⊗ 1) = 1` on `N ⊗ X`:
`∑_i (1 ⊗ e_i) · pair(1 ⊗ ē_i, x) = x`, the right action being read through the passage. -/
theorem pair_snake_left {x : K × Y → ℂ} (hx : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ x = x) :
    ∑ i, rhoPass A P (dualPair A P (numUnitL A i) x) *ᵥ numUnitL A i = x := by
  have hPx : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, proj]
  have hp : ∀ i, dualPair A P (numUnitL A i) x = fun k => (P *ᵥ x) (i, k) := by
    intro i
    unfold dualPair
    rw [Finset.sum_eq_single i]
    · simp only [vecL, ite_true]
      exact unit_mul_of_inNum A (inNum_sliceR hPx i)
    · intro a _ ha
      rw [show (fun k => vecL A.u i (k, a)) = 0 by ext k; simp [vecL, ha], ← rmul_vec, Matrix.mulVec_zero]
    · simp
  conv_rhs => rw [← hx, ← iso, ← Matrix.mulVec_mulVec, ← sum_vecR (P *ᵥ x), Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, rhoPass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_unitL unit,
    one_kron_mulVec_vecR, rmul_vec, unit_mul_of_inNum A (inNum_sliceR hPx i)]

include proj iso coiso unit in
/-- **The mate is given by the cups**: `T^∨ = (pair ⊗ 1)(1 ⊗ T ⊗ 1)(1 ⊗ cup)`, that is
`T^∨ y = ∑_i λ(pair(y, T(1 ⊗ e_i))) (1 ⊗ ē_i)`. -/
theorem cupMate_apply_cups {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T)
    (hO : T * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = T) (y : K × Y → ℂ) :
    cupMate A P T *ᵥ y = ∑ i, A.lact (dualPair A P y (T *ᵥ numUnitL A i)) *ᵥ numUnitL A i := by
  have hs : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (cupMate A P T *ᵥ y) = cupMate A P T *ᵥ y := by
    rw [Matrix.mulVec_mulVec, (isMap_cupMate P T).1]
  conv_lhs => rw [← pair_snake_right unit hs]
  simp only [pair_cupMate proj coiso hT hO iso]

include proj iso coiso unit in
/-- **`(T ⊗ 1) cup = (1 ⊗ T^∨) cup`** (14.mate). An element of `(N ⊗ X) ⊗_N (N ⊗ X^∨)` is written
uniquely as `∑_j v_j ⊗_N (1 ⊗ ē_j)` with `v_j ∈ N ⊗ X`, an element `x ⊗_N (w ⊗ ē_j)` being
`(x · w) ⊗_N (1 ⊗ ē_j)`. Then `(T ⊗ 1) cup = ∑_j T(1 ⊗ e_j) ⊗_N (1 ⊗ ē_j)` and
`(1 ⊗ T^∨) cup = ∑_i (1 ⊗ e_i) ⊗_N T^∨(1 ⊗ ē_i)`, and their components agree. -/
theorem cupMate_cup {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T)
    (hO : T * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = T) (hO' : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T) (j : Y) :
    T *ᵥ numUnitL A j = ∑ i, rhoPass A P (fun k => (cupMate A P T *ᵥ numUnitL A i) (k, j)) *ᵥ numUnitL A i := by
  have hs : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (T *ᵥ numUnitL A j) = T *ᵥ numUnitL A j := by
    rw [Matrix.mulVec_mulVec, hO']
  have hs' : ∀ i, (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (cupMate A P T *ᵥ numUnitL A i) =
      cupMate A P T *ᵥ numUnitL A i := fun i => by rw [Matrix.mulVec_mulVec, (isMap_cupMate P T).1]
  conv_lhs => rw [← pair_snake_left proj iso unit hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pair_cupMate proj coiso hT hO iso, dualPair_unitL _ j unit,
    mul_unit_of_inNum A (inNum_slice (hs' i) j)]

end Cups

/-! ### The formula for the dual of a numbered part -/

theorem dualSum3_rev {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

theorem kron_mulVec_vecL (Rm : Matrix K K ℂ) (Q : Matrix Y Y ℂ) (x : K → ℂ) (i : Y) :
    (Rm ⊗ₖ Q) *ᵥ vecL x i = fun p => Q p.2 i * (Rm *ᵥ x) p.1 := by
  ext ⟨k, b⟩
  simp only [vecL, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem blkL_one_kron (M : Matrix Y Y ℂ) (i j : Y) :
    blkL ((1 : Matrix K K ℂ) ⊗ₖ M) i j = M i j • (1 : Matrix K K ℂ) := by
  ext k k'
  simp [blkL, Matrix.one_apply, mul_comm]

/-- **The formula for the dual of a numbered part**: if `Θ(η ⊗ x) = ∑_g η h_g ⊗ Q_g x` with `h_g ∈ N`
(for a numbered part, `h_g = γ_i(e_g)`), then `Θ^∨(w) = ∑_g (1 ⊗ Q_gᵀ)(w · h_g)`, with the right
action of `N` on `N ⊗ X^∨` through the passage `D` of the dual and the transposed `Q_g`. -/
theorem cupMate_Theta {P D : Matrix (Y × K) (K × Y) ℂ} (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
    (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) = if y' = y then A.u v else 0)
    (hu : A.InNum A.u) (hD : ∀ j h t i, D (j, h) (t, i) = star (P (j, t) (h, i)))
    {G : Type} [Fintype G] (h : G → K → ℂ) (hh : ∀ g, A.InNum (h g)) (Q : G → Matrix Y Y ℂ) :
    cupMate A P (∑ g, rightMulM A.m (h g) ⊗ₖ Q g) =
      ∑ g, ((1 : Matrix K K ℂ) ⊗ₖ (Q g)ᵀ) * A.ract D (h g) := by
  refine blkL_ext fun i j => ?_
  have hc : mateCoef A P (∑ g, rightMulM A.m (h g) ⊗ₖ Q g) j i =
      ∑ g, ∑ a, Q g a i • listPv D a j (h g) := by
    ext k
    unfold mateCoef numChart
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adj_mulVec_unitR iso unit hu, Matrix.sum_mulVec]
    simp only [kron_mulVec_vecL, rmul_vec, unit_mul_of_inNum A (hh _)]
    simp only [listPv, Matrix.conjTranspose_apply, hD, star_star, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [dualSum3_rev]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [blkL_cupMate, hc, blkL_sum, rmul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [blkL_mul, rmul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [blkL_one_kron, Matrix.transpose_apply, rm_smul, smul_mul_assoc, Matrix.one_mul]
  exact congrArg _ (blk_ract A D (h g) a j).symm

section Dual

variable {P D : Matrix (Y × K) (K × Y) ℂ} (proj : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * P = P)
  (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coiso : P * Pᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
  (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) = if y' = y then A.u v else 0)
  (hu : A.InNum A.u) (hρ : ∀ w, A.InNum w → A.ract P w = rhoPass A P w)
  (hD : ∀ j h t i, D (j, h) (t, i) = star (P (j, t) (h, i)))

include proj iso coiso unit hu hρ hD in
/-- **The mate commutes with both actions**: with the left action of `N` on `N ⊗ X^∨`, and with the
right action through the passage `D` of the dual. -/
theorem cupMate_commutes {T : Matrix (K × Y) (K × Y) ℂ} (hT : A.Commutes P P T) :
    A.Commutes D D (cupMate A P T) := by
  refine ⟨isMap_cupMate P T, fun w hw => ⟨cupMate_lact_comm P T w, ?_⟩⟩
  have RT : RightLinear A P T := fun x hx => theta_rho hρ hT hx
  rw [← cupMate_lact iso unit hu hD hw,
    ← cupMate_mul proj iso coiso unit hu (rightLinear_lact hρ w) hT.1.1,
    ← (hT.2 w hw).1, cupMate_mul proj iso coiso unit hu RT (A.O_lact w)]

include proj iso coiso unit hu in
theorem cupMate_idem {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T)
    (hO : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T) (idem : T * T = T) :
    cupMate A P T * cupMate A P T = cupMate A P T := by
  rw [← cupMate_mul proj iso coiso unit hu hT hO, idem]

theorem trace_lm_eq_rm (W : Wedderburn A) {t : K → ℂ} (ht : A.InNum t) :
    (leftMulM A.m t).trace = (rightMulM A.m t).trace := by
  obtain ⟨c, rfl⟩ := W.span t ht
  simp only [lmul_sum, rmul_sum, Matrix.trace_sum, lm_smul, rm_smul, Matrix.trace_smul, trace_lm_e,
    trace_rm_e]

include proj coiso iso in
/-- **The mate keeps the trace**: `tr T^∨ = tr T`. -/
theorem trace_cupMate (W : Wedderburn A) {T : Matrix (K × Y) (K × Y) ℂ} (hT : RightLinear A P T)
    (hO : T * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = T) : (cupMate A P T).trace = T.trace := by
  have e : T.trace = (numChart P T).trace := by
    unfold numChart
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso, Matrix.trace_mul_comm, hO]
  rw [e, trace_blkL, trace_blkR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blkL_cupMate, (blk_chart proj coiso hT i i).2, trace_lm_eq_rm W (blk_chart proj coiso hT i i).1]

variable (W : Wedderburn A)

include proj iso coiso unit hu hρ hD in
/-- **The mate of the projection onto the part of a pair**: `(λ(z_b) ρ(z_c) Θ)^∨ = λ(z_c) ρ^∨(z_b) Θ^∨`. -/
theorem cupMate_pairProj (hρD : ∀ w, A.InNum w → A.ract D w = rhoPass A D w)
    {Θ : Matrix (K × Y) (K × Y) ℂ} (hT : A.Commutes P P Θ) (b c : W.B) :
    cupMate A P (pairProj W P Θ b c) = pairProj W D (cupMate A P Θ) c b := by
  have RT : RightLinear A P Θ := fun x hx => theta_rho hρ hT hx
  have Rc := rightLinear_rho (P := P) coiso (z_central W c)
  have Rb := rightLinear_lact hρ (W.z b)
  have hcD := cupMate_commutes proj iso coiso unit hu hρ hD hT
  have Oρ : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * rhoPass A P (W.z c) = rhoPass A P (W.z c) := by
    unfold rhoPass; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, O_kron_projH proj iso coiso]
  unfold pairProj
  rw [cupMate_mul proj iso coiso unit hu (Rb.mul Rc) hT.1.1,
    cupMate_mul proj iso coiso unit hu Rb Oρ, cupMate_rho proj coiso (z_inN W c) (z_central W c),
    cupMate_lact iso unit hu hD (z_inN W b), hρD _ (z_inN W b), ← Matrix.mul_assoc,
    theta_lact hcD (z_inN W c), Matrix.mul_assoc, theta_rho hρD hcD (z_inN W b), Matrix.mul_assoc]

include proj iso coiso unit hu hρ hD in
/-- **The multiplicities of the dual**: the multiplicity of the pair `(γ', γ)` in the range of `T^∨`
is that of `(γ, γ')` in the range of `T`. -/
theorem pairMult_cupMate (coisoD : D * Dᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
    (hρD : ∀ w, A.InNum w → A.ract D w = rhoPass A D w)
    {Θ : Matrix (K × Y) (K × Y) ℂ} (hT : A.Commutes P P Θ) (idem : Θ * Θ = Θ) (b c : W.B) :
    pairMult A W D (LinearMap.range (cupMate A P Θ).mulVecLin) c b =
      pairMult A W P (LinearMap.range Θ.mulVecLin) b c := by
  have RT : RightLinear A P Θ := fun x hx => theta_rho hρ hT hx
  have hcD := cupMate_commutes proj iso coiso unit hu hρ hD hT
  have idemD := cupMate_idem proj iso coiso unit hu RT hT.1.1 idem
  have fr : ∀ {Pn : Matrix (Y × K) (K × Y) ℂ} (_ : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
      (_ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w) {T : Matrix (K × Y) (K × Y) ℂ}
      (_ : A.Commutes Pn Pn T) (_ : T * T = T) (b c : W.B),
      (Module.finrank ℂ (part A W Pn (LinearMap.range T.mulVecLin) b c) : ℂ) =
        (pairProj W Pn T b c).trace := by
    intro Pn co hr T hc id b c
    rw [← range_pairProj W co hr hc id, SymPlGH.Core.matrixIdempotent_trace_eq_rank _
      (pairProj_idem W co hr hc id b c)]
    rw [Matrix.finrank_range_mulVecLin]
  have Rp : RightLinear A P (pairProj W P Θ b c) :=
    ((rightLinear_lact hρ (W.z b)).mul (rightLinear_rho (P := P) coiso (z_central W c))).mul RT
  have Op : pairProj W P Θ b c * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = pairProj W P Θ b c := by
    unfold pairProj; rw [Matrix.mul_assoc, hT.1.2]
  have key : (Module.finrank ℂ (part A W D (LinearMap.range (cupMate A P Θ).mulVecLin) c b) : ℂ) =
      (Module.finrank ℂ (part A W P (LinearMap.range Θ.mulVecLin) b c) : ℂ) := by
    rw [fr coisoD hρD hcD idemD, fr coiso hρ hT idem, ← cupMate_pairProj proj iso coiso unit hu hρ hD W hρD hT,
      trace_cupMate proj iso coiso W Rp Op]
  have key' := Nat.cast_injective key
  unfold pairMult
  rw [key', mul_comm (W.size c : ℚ)]

include proj iso coiso unit hu hρ hD in
/-- **The dual of a single numbered part** (Lemma 14.33, second half): if the numbered part `Θ` has the
matching `λ` (between `γ` and `γ'` it is zero unless `γ' = λ(γ)` and has the multiplicity one then),
then its dual, the range of `Θ^∨`, is zero between `γ'` and `γ` unless `γ = λ⁻¹(γ')`, and has the
multiplicity one then: it has the inverse matching. -/
theorem dual_matching (coisoD : D * Dᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
    (hρD : ∀ w, A.InNum w → A.ract D w = rhoPass A D w)
    {Θ : Matrix (K × Y) (K × Y) ℂ} (hT : A.Commutes P P Θ) (idem : Θ * Θ = Θ) (lam : W.B ≃ W.B)
    (hlam : ∀ b c, pairMult A W P (LinearMap.range Θ.mulVecLin) b c = if c = lam b then 1 else 0) :
    ∀ c b, pairMult A W D (LinearMap.range (cupMate A P Θ).mulVecLin) c b =
      if b = lam.symm c then 1 else 0 := by
  intro c b
  rw [pairMult_cupMate proj iso coiso unit hu hρ hD W coisoD hρD hT idem, hlam]
  simp only [Equiv.eq_symm_apply, eq_comm]

end Dual

end SymPlGH.Paper.StepsDualParts
