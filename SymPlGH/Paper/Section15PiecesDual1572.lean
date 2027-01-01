module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PiecesEndRealisable
public import SymPlGH.Paper.Section15PiecesChart1572
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tensoring with a piece is faithful (Lemma 15.73, clause T0b)

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for a piece with the projection `G` on
`𝒩 ⊗ Vᵛ V` commuting with the two actions of `𝒩`:

* `exists_idealUnit`: **a two-sided ideal of `𝒩` has a unit, a central projection.** The orthogonal projection onto
  the ideal commutes with the left and the right multiplications, so it is the right multiplication by a central
  projection lying in the ideal.
* `pieceTensor_faithful_elem`: for every `z` with `z sp = z` (`sp` the right end projection), `Gz = 0` forces
  `z = 0`; `pieceTensor_faithful_elem_left`: the same at the left end projection `sp′`.
* `pieceTensor_faithful_right`, `pieceTensor_faithful_left`: **tensoring with a piece is faithful** on the maps of
  bimodules cut by its end projection on the side of the tensor product: `1_Y ⊗ f = 0` with `sp f = f` forces `f = 0`,
  and `f ⊗ 1_Y = 0` with `f sp′ = f` forces `f = 0`; `pieceTensor_faithful_cut_of`, the same for the piece cut by a
  central projection below `sp`.
* `pieceDual`: **the dual piece** `Yᵛ`, the piece read from its other end, with the actions `dualLeft`, `dualRight`;
  `pieceDual_bend`: **bending**, `e Yᵛ = Yᵛ b` exactly when `bY = Ye`.

Paper: Lemma 15.73 (T0), the clause T0b; Lemma 15.74 (the dual piece, bending); Lemma 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Orthogonal projections onto a subspace of `ℂ^X` -/

section Orth

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The orthogonal projection onto a subspace** of `X → ℂ`, for the standard inner product. -/
theorem exists_orthProjMap (J : Submodule ℂ (X → ℂ)) :
    ∃ P : (X → ℂ) →ₗ[ℂ] (X → ℂ), (∀ v, P v ∈ J) ∧ ∀ v, ∀ u ∈ J, u ⬝ᵥ star (v - P v) = 0 := by
  classical
  let e := WithLp.linearEquiv 2 ℂ (X → ℂ)
  let K : Submodule ℂ (EuclideanSpace ℂ X) := J.comap e.toLinearMap
  refine ⟨e.toLinearMap ∘ₗ (K.starProjection : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X).toLinearMap ∘ₗ
    e.symm.toLinearMap, fun v => K.starProjection_apply_mem (e.symm v), fun v u hu => ?_⟩
  have hw : e.symm u ∈ K := by
    change e (e.symm u) ∈ J
    rw [LinearEquiv.apply_symm_apply]
    exact hu
  have h := K.starProjection_inner_eq_zero (e.symm v) (e.symm u) hw
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [e] using h

theorem dot_star_mulVec_eq (T : Matrix X X ℂ) (u a : X → ℂ) :
    u ⬝ᵥ star (T *ᵥ a) = (Tᴴ *ᵥ u) ⬝ᵥ star a := by
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem star_dot_star_eq (a b : X → ℂ) : star (a ⬝ᵥ star b) = b ⬝ᵥ star a := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {J : Submodule ℂ (X → ℂ)} {P : (X → ℂ) →ₗ[ℂ] (X → ℂ)} (hPm : ∀ v, P v ∈ J)
  (hPo : ∀ v, ∀ u ∈ J, u ⬝ᵥ star (v - P v) = 0)
include hPm hPo

theorem orthProj_dot_eq (v u : X → ℂ) (hu : u ∈ J) : u ⬝ᵥ star v = u ⬝ᵥ star (P v) := by
  have := hPo v u hu
  rwa [star_sub, dotProduct_sub, sub_eq_zero] at this

theorem orthProj_of_mem {v : X → ℂ} (hv : v ∈ J) : P v = v := by
  have := hPo v _ (J.sub_mem hv (hPm v))
  exact (sub_eq_zero.mp (dotProduct_self_star_eq_zero.mp this)).symm

theorem orthProj_selfAdj (u v : X → ℂ) : u ⬝ᵥ star (P v) = (P u) ⬝ᵥ star v := by
  rw [← star_dot_star_eq (P v) u, orthProj_dot_eq hPm hPo u (P v) (hPm v), star_dot_star_eq,
    orthProj_dot_eq hPm hPo v (P u) (hPm u)]

/-- **The orthogonal projection commutes with a map preserving the subspace together with its adjoint.** -/
theorem orthProjMap_comm (T : Matrix X X ℂ) (hT : ∀ v ∈ J, T *ᵥ v ∈ J) (hT' : ∀ v ∈ J, Tᴴ *ᵥ v ∈ J)
    (v : X → ℂ) : P (T *ᵥ v) = T *ᵥ P v := by
  set w := T *ᵥ P v - P (T *ᵥ v) with hwdef
  have hw : w ∈ J := J.sub_mem (hT _ (hPm v)) (hPm _)
  have key : ∀ u ∈ J, u ⬝ᵥ star w = 0 := by
    intro u hu
    have h1 : u ⬝ᵥ star (T *ᵥ P v) = u ⬝ᵥ star (T *ᵥ v) := by
      rw [dot_star_mulVec_eq, dot_star_mulVec_eq, ← orthProj_dot_eq hPm hPo v _ (hT' u hu)]
    have h2 : u ⬝ᵥ star (P (T *ᵥ v)) = u ⬝ᵥ star (T *ᵥ v) :=
      (orthProj_dot_eq hPm hPo (T *ᵥ v) u hu).symm
    rw [hwdef, star_sub, dotProduct_sub, h1, h2, sub_self]
  exact (sub_eq_zero.mp (dotProduct_self_star_eq_zero.mp (key w hw))).symm

end Orth

/-! ### A two-sided ideal of a regular algebra has a central unit -/

section Ideal

variable {X : Type} [Fintype X] [DecidableEq X] {A : RegAlgebra X ℂ} {ι : Type}

/-- **The two-sided ideal generated by a family** `b` of a regular algebra: the span of the products `x b_i y`. -/
def idealSpan (A : RegAlgebra X ℂ) (b : ι → X → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (Set.range fun p : (X → ℂ) × ι × (X → ℂ) => regAlgProd A (regAlgProd A p.1 (b p.2.1)) p.2.2)

theorem matrix_eq_of_mulVec_eq {T T' : Matrix X X ℂ} (h : ∀ v, T *ᵥ v = T' *ᵥ v) : T = T' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

/-- A map preserving the generators of the ideal preserves the ideal. -/
theorem idealSpan_mulVec_mem (b : ι → X → ℂ) (T : Matrix X X ℂ)
    (hT : ∀ p : (X → ℂ) × ι × (X → ℂ), T *ᵥ regAlgProd A (regAlgProd A p.1 (b p.2.1)) p.2.2 ∈ idealSpan A b)
    {v : X → ℂ} (hv : v ∈ idealSpan A b) : T *ᵥ v ∈ idealSpan A b := by
  have hle : idealSpan A b ≤ (idealSpan A b).comap T.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    change T.mulVecLin _ ∈ idealSpan A b
    rw [Matrix.mulVecLin_apply]
    exact hT p
  have := hle hv
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at this

/-- A linear condition holding on the generators holds on the ideal. -/
theorem idealSpan_induction (b : ι → X → ℂ) (Q : Submodule ℂ (X → ℂ))
    (hQ : ∀ p : (X → ℂ) × ι × (X → ℂ), regAlgProd A (regAlgProd A p.1 (b p.2.1)) p.2.2 ∈ Q)
    {v : X → ℂ} (hv : v ∈ idealSpan A b) : v ∈ Q := by
  have hle : idealSpan A b ≤ Q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact hQ p
  exact hle hv

variable (hA : A.Assoc) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
  (hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))

include hA hmu in
theorem regAlgProd_assoc_dual (a b c : X → ℂ) :
    regAlgProd A (regAlgProd A a b) c = regAlgProd A a (regAlgProd A b c) := by
  rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A (regAlgProd A a b) c),
    ← eq_leftMulR_mulVec_unit hmu (regAlgProd A a (regAlgProd A b c)), leftMulR_regAlgProd A hA,
    leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA, Matrix.mul_assoc]

theorem regAlgProd_unit_left_dual (x : X → ℂ) : regAlgProd A A.unit x = x := by
  rw [regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]

include hA hmu in
theorem idealSpan_left_mem (b : ι → X → ℂ) (a : X → ℂ) {v : X → ℂ} (hv : v ∈ idealSpan A b) :
    regAlgProd A a v ∈ idealSpan A b := by
  rw [regAlgProd_eq_leftMulR]
  refine idealSpan_mulVec_mem b _ (fun p => ?_) hv
  rw [← regAlgProd_eq_leftMulR, ← regAlgProd_assoc_dual hA hmu, ← regAlgProd_assoc_dual hA hmu]
  exact Submodule.subset_span ⟨(regAlgProd A a p.1, p.2.1, p.2.2), rfl⟩

include hA hmu in
theorem idealSpan_right_mem (b : ι → X → ℂ) (a : X → ℂ) {v : X → ℂ} (hv : v ∈ idealSpan A b) :
    regAlgProd A v a ∈ idealSpan A b := by
  rw [regAlgProd_eq_rightMulR]
  refine idealSpan_mulVec_mem b _ (fun p => ?_) hv
  rw [← regAlgProd_eq_rightMulR, regAlgProd_assoc_dual hA hmu]
  exact Submodule.subset_span ⟨(p.1, p.2.1, regAlgProd A p.2.2 a), rfl⟩

include hA hmu in
theorem idealSpan_gen_mem (b : ι → X → ℂ) (i : ι) : b i ∈ idealSpan A b := by
  have : regAlgProd A (regAlgProd A A.unit (b i)) A.unit = b i := by
    rw [regAlgProd_unit_left_dual, regAlgProd_unit_right hmu]
  rw [← this]
  exact Submodule.subset_span ⟨(A.unit, i, A.unit), rfl⟩

include hA hmu in
theorem leftMulR_rightMulR_comm_dual (x z : X → ℂ) :
    leftMulR A x * rightMulR A z = rightMulR A z * leftMulR A x := by
  refine matrix_eq_of_mulVec_eq fun v => ?_
  simp only [← Matrix.mulVec_mulVec, ← regAlgProd_eq_rightMulR, ← regAlgProd_eq_leftMulR]
  exact (regAlgProd_assoc_dual hA hmu x v z).symm

include hmu in
/-- A map commuting with every left multiplication is the right multiplication by its value at the unit. -/
theorem mulVec_of_comm_leftMulR {T : Matrix X X ℂ} (hT : ∀ c, T * leftMulR A c = leftMulR A c * T) (v : X → ℂ) :
    T *ᵥ v = regAlgProd A v (T *ᵥ A.unit) := by
  conv_lhs => rw [← eq_leftMulR_mulVec_unit hmu v]
  rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, ← regAlgProd_eq_leftMulR]

include hmu hadj in
theorem regAlgStar_star_dual (c : X → ℂ) : regAlgStar A (regAlgStar A c) = c := by
  have h : leftMulR A (regAlgStar A (regAlgStar A c)) = leftMulR A c := by
    rw [← hadj, ← hadj, Matrix.conjTranspose_conjTranspose]
  rw [← eq_leftMulR_mulVec_unit hmu (regAlgStar A (regAlgStar A c)), h, eq_leftMulR_mulVec_unit hmu]

include hA hmu hadj in
/-- The adjoint of a right multiplication commutes with the left multiplications. -/
theorem conjTranspose_rightMulR_comm_leftMulR (a c : X → ℂ) :
    (rightMulR A a)ᴴ * leftMulR A c = leftMulR A c * (rightMulR A a)ᴴ := by
  have h := leftMulR_rightMulR_comm_dual hA hmu (regAlgStar A c) a
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hadj, regAlgStar_star_dual hmu hadj] at h'
  exact h'

include hA hmu hadj in
/-- **A two-sided ideal of a regular algebra has a unit, a central projection lying in it.** -/
theorem exists_idealUnit (b : ι → X → ℂ) :
    ∃ f, IsRegCentralProj A f ∧ f ∈ idealSpan A b ∧ ∀ x ∈ idealSpan A b, regAlgProd A x f = x := by
  obtain ⟨P, hPm, hPo⟩ := exists_orthProjMap (idealSpan A b)
  set J := idealSpan A b
  -- `P` commutes with the left multiplications
  have hPL : ∀ a v, P (leftMulR A a *ᵥ v) = leftMulR A a *ᵥ P v := fun a v =>
    orthProjMap_comm hPm hPo _ (fun w hw => by rw [← regAlgProd_eq_leftMulR]; exact idealSpan_left_mem hA hmu b a hw)
      (fun w hw => by rw [hadj, ← regAlgProd_eq_leftMulR]; exact idealSpan_left_mem hA hmu b _ hw) v
  set f := P A.unit with hfdef
  have hPv : ∀ v, P v = regAlgProd A v f := fun v => by
    conv_lhs => rw [← eq_leftMulR_mulVec_unit hmu v]
    rw [hPL, ← regAlgProd_eq_leftMulR]
  have hfJ : f ∈ J := hPm _
  have hxf : ∀ x ∈ J, regAlgProd A x f = x := fun x hx => by rw [← hPv]; exact orthProj_of_mem hPm hPo hx
  -- `P` commutes with the right multiplications
  have hRadj : ∀ a c, (rightMulR A a)ᴴ * leftMulR A c = leftMulR A c * (rightMulR A a)ᴴ := fun a c => by
    have h := leftMulR_rightMulR_comm_dual hA hmu (regAlgStar A c) a
    have h' := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hadj, regAlgStar_star_dual hmu hadj] at h'
    exact h'
  have hPR : ∀ a v, P (rightMulR A a *ᵥ v) = rightMulR A a *ᵥ P v := fun a v =>
    orthProjMap_comm hPm hPo _ (fun w hw => by rw [← regAlgProd_eq_rightMulR]; exact idealSpan_right_mem hA hmu b a hw)
      (fun w hw => by
        rw [mulVec_of_comm_leftMulR hmu (hRadj a) w]
        exact idealSpan_right_mem hA hmu b _ hw) v
  have hcomm : ∀ a, regAlgProd A a f = regAlgProd A f a := fun a => by
    have h := hPR a A.unit
    rw [← regAlgProd_eq_rightMulR, ← regAlgProd_eq_rightMulR, regAlgProd_unit_left_dual, hPv] at h
    exact h
  have hc : leftMulR A f = rightMulR A f := matrix_eq_of_mulVec_eq fun v => by
    rw [← regAlgProd_eq_leftMulR, ← regAlgProd_eq_rightMulR, hcomm]
  have hff : regAlgProd A f f = f := hxf f hfJ
  have hxx : leftMulR A f * leftMulR A f = leftMulR A f := by rw [← leftMulR_regAlgProd A hA, hff]
  have hxs : (leftMulR A f)ᴴ = leftMulR A f := by
    refine matrix_eq_of_mulVec_eq fun u => ?_
    have key : ∀ v, ((leftMulR A f)ᴴ *ᵥ u - leftMulR A f *ᵥ u) ⬝ᵥ star v = 0 := fun v => by
      rw [sub_dotProduct, ← dot_star_mulVec_eq, ← regAlgProd_eq_leftMulR, ← regAlgProd_eq_leftMulR, ← hcomm,
        ← hcomm, ← hPv, ← hPv, orthProj_selfAdj hPm hPo, sub_self]
    exact sub_eq_zero.mp (dotProduct_self_star_eq_zero.mp (key _))
  exact ⟨f, isRegCentralProj_of_leftMulR hA hmu hadj hc hxx hxs, hfJ, hxf⟩

end Ideal


/-! ### Blocks of operators commuting with one of the two multiplications -/

section Blocks

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {A : RegAlgebra X ℂ}

/-- The block at `(u, v)` of an operator on `W ⊗ X`. -/
def blockR (E : Matrix (W × X) (W × X) ℂ) (u v : W) : Matrix X X ℂ := Matrix.of fun i j => E (u, i) (v, j)

/-- The block at `(u, v)` of an operator on `X ⊗ W`. -/
def blockL (E : Matrix (X × W) (X × W) ℂ) (u v : W) : Matrix X X ℂ := Matrix.of fun i j => E (i, u) (j, v)

theorem blockR_mul_one_kron (E : Matrix (W × X) (W × X) ℂ) (N : Matrix X X ℂ) (u v : W) :
    blockR (E * ((1 : Matrix W W ℂ) ⊗ₖ N)) u v = blockR E u v * N := by
  ext i j
  simp [blockR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

theorem blockR_one_kron_mul (E : Matrix (W × X) (W × X) ℂ) (N : Matrix X X ℂ) (u v : W) :
    blockR (((1 : Matrix W W ℂ) ⊗ₖ N) * E) u v = N * blockR E u v := by
  ext i j
  simp [blockR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

theorem blockL_mul_kron_one (E : Matrix (X × W) (X × W) ℂ) (N : Matrix X X ℂ) (u v : W) :
    blockL (E * (N ⊗ₖ (1 : Matrix W W ℂ))) u v = blockL E u v * N := by
  ext i j
  simp [blockL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite]

theorem blockL_kron_one_mul (E : Matrix (X × W) (X × W) ℂ) (N : Matrix X X ℂ) (u v : W) :
    blockL ((N ⊗ₖ (1 : Matrix W W ℂ)) * E) u v = N * blockL E u v := by
  ext i j
  simp [blockL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

theorem eq_zero_of_blockR (E : Matrix (W × X) (W × X) ℂ) (h : ∀ u v, blockR E u v = 0) : E = 0 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  exact congrFun (congrFun (h u v) i) j

theorem eq_zero_of_blockL (E : Matrix (X × W) (X × W) ℂ) (h : ∀ u v, blockL E u v = 0) : E = 0 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  exact congrFun (congrFun (h u v) i) j

/-- A map commuting with every right multiplication is the left multiplication by its value at the unit. -/
theorem mulVec_of_comm_rightMulR {T : Matrix X X ℂ} (hT : ∀ c, T * rightMulR A c = rightMulR A c * T)
    (v : X → ℂ) : T *ᵥ v = regAlgProd A (T *ᵥ A.unit) v := by
  have hv : rightMulR A v *ᵥ A.unit = v := by rw [← regAlgProd_eq_rightMulR, regAlgProd_unit_left_dual]
  conv_lhs => rw [← hv]
  rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, ← regAlgProd_eq_rightMulR]

theorem eq_leftMulR_of_comm_rightMulR' {T : Matrix X X ℂ} (hT : ∀ c, T * rightMulR A c = rightMulR A c * T) :
    T = leftMulR A (T *ᵥ A.unit) :=
  matrix_eq_of_mulVec_eq fun v => by rw [mulVec_of_comm_rightMulR hT, regAlgProd_eq_leftMulR]

variable (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
include hmu in
theorem eq_rightMulR_of_comm_leftMulR' {T : Matrix X X ℂ} (hT : ∀ c, T * leftMulR A c = leftMulR A c * T) :
    T = rightMulR A (T *ᵥ A.unit) :=
  matrix_eq_of_mulVec_eq fun v => by rw [mulVec_of_comm_leftMulR hmu hT, regAlgProd_eq_rightMulR]

end Blocks


/-! ### Faithfulness from the unit of an ideal -/

section Faithful

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {A : RegAlgebra X ℂ}

/-- The values at the unit of the blocks of an operator on `W ⊗ X`. -/
def blockGensR (A : RegAlgebra X ℂ) (E : Matrix (W × X) (W × X) ℂ) : W × W → X → ℂ :=
  fun p => blockR E p.1 p.2 *ᵥ A.unit

/-- The values at the unit of the blocks of an operator on `X ⊗ W`. -/
def blockGensL (A : RegAlgebra X ℂ) (E : Matrix (X × W) (X × W) ℂ) : W × W → X → ℂ :=
  fun p => blockL E p.1 p.2 *ᵥ A.unit

theorem rightMulR_add_dual (a b : X → ℂ) : rightMulR A (a + b) = rightMulR A a + rightMulR A b := by
  ext i j; simp [rightMulR, mul_add, Finset.sum_add_distrib]

theorem rightMulR_smul_dual (c : ℂ) (a : X → ℂ) : rightMulR A (c • a) = c • rightMulR A a := by
  ext i j; simp only [rightMulR, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_one_mul_dual {T : Type} [Fintype T] [DecidableEq T] (B B' : Matrix X X ℂ) :
    (B * B') ⊗ₖ (1 : Matrix T T ℂ) = (B ⊗ₖ (1 : Matrix T T ℂ)) * (B' ⊗ₖ (1 : Matrix T T ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem regAlgProd_zero_left_dual (y : X → ℂ) : regAlgProd A 0 y = 0 := by
  rw [regAlgProd_eq_rightMulR, Matrix.mulVec_zero]

variable (hA : A.Assoc) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
  (hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
include hA hmu hadj

/-- **The right end and the ideal of the blocks.** For an operator `E` on `W ⊗ 𝒩` commuting with the right
multiplications and a central projection `sp` below which no nonzero central projection annihilates `E` from the
right, the unit `f` of the ideal of the blocks of `E` has `sp f = sp`. -/
theorem rightEnd_idealUnit (E : Matrix (W × X) (W × X) ℂ)
    (hE : ∀ z, E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) = ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A y) = 0 → y = 0) :
    ∃ f, IsRegCentralProj A f ∧ regAlgProd A sp f = sp ∧ f ∈ idealSpan A (blockGensR A E) ∧
      ∀ x ∈ idealSpan A (blockGensR A E), regAlgProd A x f = x := by
  obtain ⟨f, hf, hfJ, hxf⟩ := exists_idealUnit hA hmu hadj (blockGensR A E)
  have hblk : ∀ u v, blockR E u v = leftMulR A (blockGensR A E (u, v)) := fun u v =>
    eq_leftMulR_of_comm_rightMulR' fun c => by rw [← blockR_mul_one_kron, hE, blockR_one_kron_mul]
  have hLf : ∀ p, leftMulR A (blockGensR A E p) * rightMulR A f = leftMulR A (blockGensR A E p) := fun p =>
    matrix_eq_of_mulVec_eq fun w => by
      rw [← Matrix.mulVec_mulVec, ← regAlgProd_eq_rightMulR, ← regAlgProd_eq_leftMulR, ← regAlgProd_eq_leftMulR,
        ← regAlgProd_assoc_dual hA hmu]
      exact hxf _ (idealSpan_right_mem hA hmu _ w (idealSpan_gen_mem hA hmu _ p))
  have hfs : IsRegCentralProj A (regAlgProd A sp f) := isRegCentralProj_prod hA hmu hadj hsp hf
  have hle : regAlgProd A (regAlgProd A sp f) sp = regAlgProd A sp f := by
    rw [regAlgProd_assoc_dual hA hmu, regAlgProd_comm_of_central (z := sp) hf.1, ← regAlgProd_assoc_dual hA hmu,
      hsp.2.1]
  have hy := isRegCentralProj_sub hA hmu hadj hsp hfs hle
  have hysp : regAlgProd A (sp - regAlgProd A sp f) sp = sp - regAlgProd A sp f := by
    rw [regAlgProd_eq_rightMulR, Matrix.mulVec_sub, ← regAlgProd_eq_rightMulR, ← regAlgProd_eq_rightMulR,
      hsp.2.1, hle]
  have hE0 : E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A (sp - regAlgProd A sp f)) = 0 :=
    eq_zero_of_blockR _ fun u v => by
      rw [blockR_mul_one_kron, hblk, rightMulR_sub', Matrix.mul_sub, rightMulR_regAlgProd A hA sp f,
        ← Matrix.mul_assoc, hLf, sub_self]
  exact ⟨f, hf, (sub_eq_zero.mp (hmin _ hy hysp hE0)).symm, hfJ, hxf⟩

/-- **Faithfulness of the right multiplication on an operator**, for elements: if `z sp = z` and
`E (1 ⊗ R_z) = 0` then `z = 0`. -/
theorem faithful_rightMul_elem (E : Matrix (W × X) (W × X) ℂ)
    (hE : ∀ z, E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) = ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A y) = 0 → y = 0)
    {z : X → ℂ} (hz : regAlgProd A z sp = z) (h0 : E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) = 0) : z = 0 := by
  obtain ⟨f, hf, hspf, hfJ, hxf⟩ := rightEnd_idealUnit hA hmu hadj E hE hsp hmin
  have hblk : ∀ u v, blockR E u v = leftMulR A (blockGensR A E (u, v)) := fun u v =>
    eq_leftMulR_of_comm_rightMulR' fun c => by rw [← blockR_mul_one_kron, hE, blockR_one_kron_mul]
  have hLz : ∀ p, leftMulR A (blockGensR A E p) * rightMulR A z = 0 := fun p => by
    rw [← hblk, ← blockR_mul_one_kron, h0]; ext i j; simp [blockR]
  let φ : (X → ℂ) →ₗ[ℂ] Matrix X X ℂ :=
    { toFun := fun v => leftMulR A v * rightMulR A z
      map_add' := fun a b => by simp only [leftMulR_add', Matrix.add_mul]
      map_smul' := fun c a => by simp only [leftMulR_smul', Matrix.smul_mul, RingHom.id_apply] }
  have hfz : leftMulR A f * rightMulR A z = 0 := by
    have := idealSpan_induction (blockGensR A E) (LinearMap.ker φ) (fun p => by
      change leftMulR A _ * rightMulR A z = 0
      rw [leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA]
      simp only [Matrix.mul_assoc]
      rw [leftMulR_rightMulR_comm_dual hA hmu, ← Matrix.mul_assoc (leftMulR A (blockGensR A E p.2.1)), hLz,
        Matrix.zero_mul, Matrix.mul_zero]) hfJ
    exact this
  have hfz' : regAlgProd A f z = 0 := by
    have hzu : rightMulR A z *ᵥ A.unit = z := by rw [← regAlgProd_eq_rightMulR, regAlgProd_unit_left_dual]
    rw [regAlgProd_eq_leftMulR, ← hzu, Matrix.mulVec_mulVec, hfz, Matrix.zero_mulVec]
  calc z = regAlgProd A z sp := hz.symm
    _ = regAlgProd A z (regAlgProd A sp f) := by rw [hspf]
    _ = regAlgProd A (regAlgProd A z sp) f := (regAlgProd_assoc_dual hA hmu _ _ _).symm
    _ = regAlgProd A f z := by rw [hz, regAlgProd_comm_of_central hf.1]
    _ = 0 := hfz'

/-- **The left end and the ideal of the blocks.** For an operator `E` on `𝒩 ⊗ W` commuting with the left
multiplications and a central projection `sp′` below which no nonzero central projection annihilates `E` from the
left, the unit `f` of the ideal of the blocks of `E` has `sp′ f = sp′`. -/
theorem leftEnd_idealUnit (E : Matrix (X × W) (X × W) ℂ)
    (hE : ∀ z, E * (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      (leftMulR A y ⊗ₖ (1 : Matrix W W ℂ)) * E = 0 → y = 0) :
    ∃ f, IsRegCentralProj A f ∧ regAlgProd A sp f = sp ∧ f ∈ idealSpan A (blockGensL A E) ∧
      ∀ x ∈ idealSpan A (blockGensL A E), regAlgProd A x f = x := by
  obtain ⟨f, hf, hfJ, hxf⟩ := exists_idealUnit hA hmu hadj (blockGensL A E)
  have hblk : ∀ u v, blockL E u v = rightMulR A (blockGensL A E (u, v)) := fun u v =>
    eq_rightMulR_of_comm_leftMulR' hmu fun c => by rw [← blockL_mul_kron_one, hE, blockL_kron_one_mul]
  have hLf : ∀ p, leftMulR A f * rightMulR A (blockGensL A E p) = rightMulR A (blockGensL A E p) := fun p =>
    matrix_eq_of_mulVec_eq fun w => by
      rw [← Matrix.mulVec_mulVec, ← regAlgProd_eq_rightMulR, ← regAlgProd_eq_leftMulR,
        regAlgProd_comm_of_central hf.1]
      exact hxf _ (idealSpan_left_mem hA hmu _ w (idealSpan_gen_mem hA hmu _ p))
  have hfs : IsRegCentralProj A (regAlgProd A sp f) := isRegCentralProj_prod hA hmu hadj hsp hf
  have hle : regAlgProd A (regAlgProd A sp f) sp = regAlgProd A sp f := by
    rw [regAlgProd_assoc_dual hA hmu, regAlgProd_comm_of_central (z := sp) hf.1, ← regAlgProd_assoc_dual hA hmu,
      hsp.2.1]
  have hy := isRegCentralProj_sub hA hmu hadj hsp hfs hle
  have hysp : regAlgProd A (sp - regAlgProd A sp f) sp = sp - regAlgProd A sp f := by
    rw [regAlgProd_eq_rightMulR, Matrix.mulVec_sub, ← regAlgProd_eq_rightMulR, ← regAlgProd_eq_rightMulR,
      hsp.2.1, hle]
  have hE0 : (leftMulR A (sp - regAlgProd A sp f) ⊗ₖ (1 : Matrix W W ℂ)) * E = 0 :=
    eq_zero_of_blockL _ fun u v => by
      rw [blockL_kron_one_mul, hblk, leftMulR_sub', Matrix.sub_mul, leftMulR_regAlgProd A hA sp f,
        Matrix.mul_assoc, hLf, sub_self]
  exact ⟨f, hf, (sub_eq_zero.mp (hmin _ hy hysp hE0)).symm, hfJ, hxf⟩

/-- **Faithfulness of the left multiplication on an operator**, for elements: if `z sp′ = z` and
`(L_z ⊗ 1) E = 0` then `z = 0`. -/
theorem faithful_leftMul_elem (E : Matrix (X × W) (X × W) ℂ)
    (hE : ∀ z, E * (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      (leftMulR A y ⊗ₖ (1 : Matrix W W ℂ)) * E = 0 → y = 0)
    {z : X → ℂ} (hz : regAlgProd A z sp = z) (h0 : (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) * E = 0) : z = 0 := by
  obtain ⟨f, hf, hspf, hfJ, hxf⟩ := leftEnd_idealUnit hA hmu hadj E hE hsp hmin
  have hblk : ∀ u v, blockL E u v = rightMulR A (blockGensL A E (u, v)) := fun u v =>
    eq_rightMulR_of_comm_leftMulR' hmu fun c => by rw [← blockL_mul_kron_one, hE, blockL_kron_one_mul]
  have hLz : ∀ p, leftMulR A z * rightMulR A (blockGensL A E p) = 0 := fun p => by
    rw [← hblk, ← blockL_kron_one_mul, h0]; ext i j; simp [blockL]
  have hfz : regAlgProd A z f = 0 := by
    have := idealSpan_induction (blockGensL A E) (LinearMap.ker (leftMulR A z).mulVecLin) (fun p => by
      change (leftMulR A z).mulVecLin _ = 0
      rw [Matrix.mulVecLin_apply, ← regAlgProd_eq_leftMulR, ← regAlgProd_assoc_dual hA hmu,
        regAlgProd_eq_rightMulR p.1, regAlgProd_eq_leftMulR A z, Matrix.mulVec_mulVec, hLz, Matrix.zero_mulVec,
        regAlgProd_zero_left_dual]) hfJ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← regAlgProd_eq_leftMulR] at this
    exact this
  calc z = regAlgProd A z sp := hz.symm
    _ = regAlgProd A z (regAlgProd A sp f) := by rw [hspf]
    _ = regAlgProd A z (regAlgProd A f sp) := by rw [regAlgProd_comm_of_central hf.1]
    _ = regAlgProd A (regAlgProd A z f) sp := (regAlgProd_assoc_dual hA hmu _ _ _).symm
    _ = 0 := by rw [hfz, regAlgProd_zero_left_dual]

omit hA hmu hadj in
theorem blockR_kron_after_apply {T : Type} [Fintype T] [DecidableEq T] (E : Matrix (W × X) (W × X) ℂ)
    (g : Matrix (X × T) (X × T) ℂ) (u v : W) (i j : X) (t t' : T) :
    ((E ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc W X T)
      (Equiv.prodAssoc W X T)) ((u, i), t) ((v, j), t') = ((blockR E u v ⊗ₖ (1 : Matrix T T ℂ)) * g) (i, t) (j, t') := by
  simp [blockR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    mul_ite, Matrix.submatrix_apply]

/-- **Tensoring with an operator on the left is faithful on left module maps** (the operator form): for `E` on
`W ⊗ 𝒩` commuting with the right multiplications, with right end `sp`, and a map `g` of left `𝒩`-modules on
`𝒩 ⊗ T`, `(E ⊗ 1)(1 ⊗ g) = 0` forces `(L_sp ⊗ 1) g = 0`. -/
theorem faithful_rightTensor {T : Type} [Fintype T] [DecidableEq T] (E : Matrix (W × X) (W × X) ℂ)
    (hE : ∀ z, E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) = ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A z) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      E * ((1 : Matrix W W ℂ) ⊗ₖ rightMulR A y) = 0 → y = 0)
    (g : Matrix (X × T) (X × T) ℂ)
    (hg : ∀ a, g * (leftMulR A a ⊗ₖ (1 : Matrix T T ℂ)) = (leftMulR A a ⊗ₖ (1 : Matrix T T ℂ)) * g)
    (h0 : (E ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc W X T)
      (Equiv.prodAssoc W X T) = 0) :
    (leftMulR A sp ⊗ₖ (1 : Matrix T T ℂ)) * g = 0 := by
  obtain ⟨f, hf, hspf, hfJ, hxf⟩ := rightEnd_idealUnit hA hmu hadj E hE hsp hmin
  have hblk : ∀ u v, blockR E u v = leftMulR A (blockGensR A E (u, v)) := fun u v =>
    eq_leftMulR_of_comm_rightMulR' fun c => by rw [← blockR_mul_one_kron, hE, blockR_one_kron_mul]
  have hb0 : ∀ p, (leftMulR A (blockGensR A E p) ⊗ₖ (1 : Matrix T T ℂ)) * g = 0 := fun p => by
    ext ⟨i, t⟩ ⟨j, t'⟩
    rw [← hblk, ← blockR_kron_after_apply, h0]
    rfl
  let φ : (X → ℂ) →ₗ[ℂ] Matrix (X × T) (X × T) ℂ :=
    { toFun := fun v => (leftMulR A v ⊗ₖ (1 : Matrix T T ℂ)) * g
      map_add' := fun a b => by simp only [leftMulR_add', Matrix.add_kronecker, Matrix.add_mul]
      map_smul' := fun c a => by simp only [leftMulR_smul', Matrix.smul_kronecker, Matrix.smul_mul, RingHom.id_apply] }
  have hfg : (leftMulR A f ⊗ₖ (1 : Matrix T T ℂ)) * g = 0 := by
    have := idealSpan_induction (blockGensR A E) (LinearMap.ker φ) (fun p => by
      change (leftMulR A _ ⊗ₖ (1 : Matrix T T ℂ)) * g = 0
      rw [leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA, kron_one_mul_dual, kron_one_mul_dual]
      simp only [Matrix.mul_assoc]
      rw [← hg, ← Matrix.mul_assoc (leftMulR A (blockGensR A E p.2.1) ⊗ₖ (1 : Matrix T T ℂ)), hb0,
        Matrix.zero_mul, Matrix.mul_zero]) hfJ
    exact this
  rw [← hspf, leftMulR_regAlgProd A hA, kron_one_mul_dual, Matrix.mul_assoc, hfg, Matrix.mul_zero]

omit hA hmu hadj in
theorem after_kron_block_apply {T : Type} [Fintype T] [DecidableEq T] (E : Matrix (X × W) (X × W) ℂ)
    (g : Matrix (T × X) (T × X) ℂ) (s s' : T) (i j : X) (u v : W) :
    (((1 : Matrix T T ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc T X W) (Equiv.prodAssoc T X W) *
      (g ⊗ₖ (1 : Matrix W W ℂ))) ((s, i), u) ((s', j), v) = (blockL E u v * blockR g s s') i j := by
  simp [blockL, blockR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, mul_ite, Matrix.submatrix_apply]

/-- **Tensoring with an operator on the right is faithful on right module maps** (the operator form): for `E` on
`𝒩 ⊗ W` commuting with the left multiplications, with left end `sp′`, a unitary passage `c` of `𝒩` through `T`, and
a map `g` of right `𝒩`-modules on `𝒩 ⊗ T` (commuting with `ρ(a) = c^* (1 ⊗ R_a) c`), `(E placed after T)(g ⊗ 1) = 0`
forces `g ρ(sp′) = 0`. -/
theorem faithful_leftTensor {T : Type} [Fintype T] [DecidableEq T] (E : Matrix (X × W) (X × W) ℂ)
    (hE : ∀ z, E * (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix W W ℂ)) * E)
    {sp : X → ℂ} (hsp : IsRegCentralProj A sp)
    (hmin : ∀ y, IsRegCentralProj A y → regAlgProd A y sp = y →
      (leftMulR A y ⊗ₖ (1 : Matrix W W ℂ)) * E = 0 → y = 0)
    (c : Matrix (T × X) (X × T) ℂ) (hc1 : cᴴ * c = 1) (hc2 : c * cᴴ = 1) (g : Matrix (X × T) (X × T) ℂ)
    (hg : ∀ a, g * (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * c) =
      (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * c) * g)
    (h0 : ((cᴴ ⊗ₖ (1 : Matrix W W ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc T X W) (Equiv.prodAssoc T X W) *
        (c ⊗ₖ (1 : Matrix W W ℂ))) * (g ⊗ₖ (1 : Matrix W W ℂ)) = 0) :
    g * (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A sp) * c) = 0 := by
  obtain ⟨f, hf, hspf, hfJ, hxf⟩ := leftEnd_idealUnit hA hmu hadj E hE hsp hmin
  have hblkE : ∀ u v, blockL E u v = rightMulR A (blockGensL A E (u, v)) := fun u v =>
    eq_rightMulR_of_comm_leftMulR' hmu fun c => by rw [← blockL_mul_kron_one, hE, blockL_kron_one_mul]
  set g' := c * g * cᴴ with hg'def
  have hg' : ∀ a, g' * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) = ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * g' := by
    intro a
    have e1 : g' * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) =
        c * (g * (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * c)) * cᴴ := by
      simp only [hg'def, Matrix.mul_assoc]; rw [hc2, Matrix.mul_one]
    have e2 : ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * g' =
        c * ((cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A a) * c) * g) * cᴴ := by
      simp only [hg'def, Matrix.mul_assoc]; rw [← Matrix.mul_assoc c cᴴ, hc2, Matrix.one_mul]
    rw [e1, e2, hg]
  have hblkg : ∀ s s', blockR g' s s' = leftMulR A (blockGensR A g' (s, s')) := fun s s' =>
    eq_leftMulR_of_comm_rightMulR' fun c => by rw [← blockR_mul_one_kron, hg', blockR_one_kron_mul]
  have hcc : (c ⊗ₖ (1 : Matrix W W ℂ)) * (cᴴ ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc2, Matrix.one_mul, Matrix.one_kronecker_one]
  have h0' : ((1 : Matrix T T ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc T X W) (Equiv.prodAssoc T X W) *
      (g' ⊗ₖ (1 : Matrix W W ℂ)) = 0 := by
    have : (c ⊗ₖ (1 : Matrix W W ℂ)) * (((cᴴ ⊗ₖ (1 : Matrix W W ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc T X W) (Equiv.prodAssoc T X W) *
        (c ⊗ₖ (1 : Matrix W W ℂ))) * (g ⊗ₖ (1 : Matrix W W ℂ))) * (cᴴ ⊗ₖ (1 : Matrix W W ℂ)) =
        ((1 : Matrix T T ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc T X W) (Equiv.prodAssoc T X W) *
          (g' ⊗ₖ (1 : Matrix W W ℂ)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (c ⊗ₖ (1 : Matrix W W ℂ)) (cᴴ ⊗ₖ (1 : Matrix W W ℂ)), hcc, Matrix.one_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hg'def,
        Matrix.mul_assoc]
    rw [← this, h0, Matrix.mul_zero, Matrix.zero_mul]
  have hb : ∀ p q, leftMulR A (blockGensR A g' p) * rightMulR A (blockGensL A E q) = 0 := by
    rintro ⟨s, s'⟩ ⟨u, v⟩
    rw [leftMulR_rightMulR_comm_dual hA hmu, ← hblkE, ← hblkg]
    ext i j
    rw [← after_kron_block_apply E g' s s' i j u v, h0']
    rfl
  have hLf : ∀ p, leftMulR A (blockGensR A g' p) * rightMulR A f = 0 := fun p => by
    let ψ : (X → ℂ) →ₗ[ℂ] Matrix X X ℂ :=
      { toFun := fun v => leftMulR A (blockGensR A g' p) * rightMulR A v
        map_add' := fun a b => by simp only [rightMulR_add_dual, Matrix.mul_add]
        map_smul' := fun c a => by simp only [rightMulR_smul_dual, Matrix.mul_smul, RingHom.id_apply] }
    have := idealSpan_induction (blockGensL A E) (LinearMap.ker ψ) (fun q => by
      change leftMulR A (blockGensR A g' p) * rightMulR A _ = 0
      rw [rightMulR_regAlgProd A hA, rightMulR_regAlgProd A hA, ← Matrix.mul_assoc,
        leftMulR_rightMulR_comm_dual hA hmu, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulR A (blockGensR A g' p)),
        hb, Matrix.zero_mul, Matrix.mul_zero]) hfJ
    exact this
  have hLs : ∀ p, leftMulR A (blockGensR A g' p) * rightMulR A sp = 0 := fun p => by
    rw [← hspf, rightMulR_regAlgProd A hA, ← Matrix.mul_assoc, hLf, Matrix.zero_mul]
  have hg0 : g' * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A sp) = 0 :=
    eq_zero_of_blockR _ fun s s' => by rw [blockR_mul_one_kron, hblkg, hLs]
  have e3 : g * (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A sp) * c) =
      cᴴ * (g' * ((1 : Matrix T T ℂ) ⊗ₖ rightMulR A sp)) * c := by
    simp only [hg'def, Matrix.mul_assoc]; rw [← Matrix.mul_assoc cᴴ c, hc1, Matrix.one_mul]
  rw [e3, hg0, Matrix.mul_zero, Matrix.zero_mul]

end Faithful


/-! ### At the pieces of the family of Lemma 15.67(a) -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

section Piece

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cDW" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

theorem conj_numRight (G : Matrix (Fin k × DW) (Fin k × DW) ℂ) (z : Fin k → ℂ) :
    cDW * (G * numRight M xfer roots conj keep positive d lxfer hpc R z) * (cDW)ᴴ =
      (cDW * G * (cDW)ᴴ) * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  rw [numRight_eq_carrierConj]
  simp only [Matrix.mul_assoc]
  rw [hu, Matrix.mul_one]

theorem conj_numRight' (G : Matrix (Fin k × DW) (Fin k × DW) ℂ) (z : Fin k → ℂ) :
    cDW * (numRight M xfer roots conj keep positive d lxfer hpc R z * G) * (cDW)ᴴ =
      ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * (cDW * G * (cDW)ᴴ) := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  rw [numRight_eq_carrierConj]
  simp only [← Matrix.mul_assoc]
  rw [hu, Matrix.one_mul]

theorem eq_zero_of_conj_cDW (T : Matrix (Fin k × DW) (Fin k × DW) ℂ) (h : cDW * T * (cDW)ᴴ = 0) : T = 0 := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).1
  have : (cDW)ᴴ * (cDW * T * (cDW)ᴴ) * cDW = T := by
    simp only [← Matrix.mul_assoc]; rw [hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece is faithful, for elements at the right end** (Lemma 15.73, T0b): for a projection `G`
commuting with the right action, with right end projection `sp`, and `z` with `z sp = z`, the cut `Gz = 0` forces
`z = 0`. -/
theorem pieceTensor_faithful_elem (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {z : Fin k → ℂ} (hz : regAlgProd (frobRegAlg R) z sp = z)
    (h0 : rightCut M xfer roots conj keep positive d lxfer hpc R z G = 0) : z = 0 := by
  refine faithful_rightMul_elem (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (cDW * G * (cDW)ᴴ) (fun z => by rw [← conj_numRight, ← conj_numRight', hGr]) hsp.1
    (fun y hy hysp hy0 => hsp.2.2 y hy hysp (eq_zero_of_conj_cDW M xfer roots conj keep positive d lxfer hpc R _
      (by rw [rightCut, conj_numRight, hy0]))) hz ?_
  rw [← conj_numRight]
  simp only [rightCut] at h0
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece is faithful, for elements at the left end** (Lemma 15.73, T0b): for a projection `G`
commuting with the left action, with left end projection `sp′`, and `z` with `z sp′ = z`, the cut `zG = 0` forces
`z = 0`. -/
theorem pieceTensor_faithful_elem_left (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGl : ∀ z, G * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {z : Fin k → ℂ} (hz : regAlgProd (frobRegAlg R) z sp = z)
    (h0 : leftCut M xfer roots conj keep positive d lxfer hpc R z G = 0) : z = 0 :=
  faithful_leftMul_elem (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) G hGl hsp.1
    (fun y hy hysp hy0 => hsp.2.2 y hy hysp hy0) hz h0

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Faithfulness at a cut piece** `eY = Yẽ`, for elements: if `z = zẽ` with `ẽ ≤ sp` and `ρ(z) (eG) = 0`, then
`z = 0`. -/
theorem pieceTensor_faithful_elem_cut (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {e e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e G = rightCut M xfer roots conj keep positive d lxfer hpc R e' G)
    {z : Fin k → ℂ} (hz : regAlgProd (frobRegAlg R) z e' = z)
    (h0 : numRight M xfer roots conj keep positive d lxfer hpc R z * leftCut M xfer roots conj keep positive d lxfer hpc R e G = 0) :
    z = 0 := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hzsp : regAlgProd (frobRegAlg R) z sp = z := by
    rw [← hz, regAlgProd_assoc_dual hA hmu, he'sp]
  refine pieceTensor_faithful_elem R G hGr hsp hzsp ?_
  rw [hee] at h0
  simp only [rightCut] at h0 ⊢
  rw [← Matrix.mul_assoc, ← hGr, Matrix.mul_assoc, ← numRight_prod, regAlgProd_comm_of_central he'.1, hz] at h0
  exact h0

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Faithfulness at a cut piece** `eY = Yẽ`, for elements, on the right: if `z = zẽ` with `ẽ ≤ sp` and
`(eG) ρ(z) = 0`, then `z = 0`. -/
theorem pieceTensor_faithful_elem_cut' (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {e e' : Fin k → ℂ} (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e G = rightCut M xfer roots conj keep positive d lxfer hpc R e' G)
    {z : Fin k → ℂ} (hz : regAlgProd (frobRegAlg R) z e' = z)
    (h0 : leftCut M xfer roots conj keep positive d lxfer hpc R e G * numRight M xfer roots conj keep positive d lxfer hpc R z = 0) :
    z = 0 := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hzsp : regAlgProd (frobRegAlg R) z sp = z := by
    rw [← hz, regAlgProd_assoc_dual hA hmu, he'sp]
  refine pieceTensor_faithful_elem R G hGr hsp hzsp ?_
  rw [hee] at h0
  simp only [rightCut] at h0 ⊢
  rw [Matrix.mul_assoc, ← numRight_prod, hz] at h0
  exact h0

theorem kron_one_mul_gen {a b c T : Type} [Fintype b] [DecidableEq T] [Fintype T] (B : Matrix a b ℂ) (B' : Matrix b c ℂ) :
    (B * B') ⊗ₖ (1 : Matrix T T ℂ) = (B ⊗ₖ (1 : Matrix T T ℂ)) * (B' ⊗ₖ (1 : Matrix T T ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem one_kron_kron_mul_after {U X T : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] (B : Matrix X X ℂ) (g : Matrix (X × T) (X × T) ℂ) :
    (((1 : Matrix U U ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc U X T) (Equiv.prodAssoc U X T) =
      ((1 : Matrix U U ℂ) ⊗ₖ ((B ⊗ₖ (1 : Matrix T T ℂ)) * g)).submatrix (Equiv.prodAssoc U X T)
        (Equiv.prodAssoc U X T) := by
  ext ⟨⟨u, i⟩, t⟩ ⟨⟨v, j⟩, t'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    mul_ite, Matrix.submatrix_apply]

theorem numRight_afterDoubled {T : Type} [Fintype T] [DecidableEq T] (z : Fin k → ℂ)
    (g : Matrix (Fin k × T) (Fin k × T) ℂ) :
    (numRight M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix T T ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R g =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R
        ((rightMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * g) := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  have hcc : (cDW ⊗ₖ (1 : Matrix T T ℂ)) * ((cDW)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]
  unfold afterDoubled
  rw [numRight_eq_carrierConj, kron_one_mul_gen, kron_one_mul_gen, ← one_kron_kron_mul_after]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cDW ⊗ₖ (1 : Matrix T T ℂ)), hcc, Matrix.one_mul]

theorem conj_afterDoubled {T : Type} [Fintype T] [DecidableEq T] (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (g : Matrix (Fin k × T) (Fin k × T) ℂ) :
    (cDW ⊗ₖ (1 : Matrix T T ℂ)) * ((G ⊗ₖ (1 : Matrix T T ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R g) *
        ((cDW)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) =
      ((cDW * G * (cDW)ᴴ) ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  have hcc : (cDW ⊗ₖ (1 : Matrix T T ℂ)) * ((cDW)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]
  calc (cDW ⊗ₖ (1 : Matrix T T ℂ)) * ((G ⊗ₖ (1 : Matrix T T ℂ)) *
          afterDoubled M xfer roots conj keep positive d lxfer hpc R g) * ((cDW)ᴴ ⊗ₖ (1 : Matrix T T ℂ))
      = (cDW ⊗ₖ (1 : Matrix T T ℂ)) * (G ⊗ₖ (1 : Matrix T T ℂ)) * ((cDW)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
          ((1 : Matrix DW DW ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
        unfold afterDoubled
        simp only [Matrix.mul_assoc]
        rw [hcc, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece is faithful** (Lemma 15.73, T0b): for a projection `G` commuting with the right action,
with right end projection `sp`, and a map `g` of left `𝒩`-modules on `𝒩 ⊗ T`, `1_Y ⊗_𝒩 g = 0`, that is
`(G ⊗ 1) (g placed after the doubled wire) = 0`, forces `sp g = 0`. -/
theorem pieceTensor_faithful_of {T : Type} [Fintype T] [DecidableEq T] (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    (g : Matrix (Fin k × T) (Fin k × T) ℂ)
    (hg : ∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) * g)
    (h0 : (G ⊗ₖ (1 : Matrix T T ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R g = 0) :
    (leftMulR (frobRegAlg R) sp ⊗ₖ (1 : Matrix T T ℂ)) * g = 0 :=
  faithful_rightTensor (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (cDW * G * (cDW)ᴴ) (fun z => by rw [← conj_numRight, ← conj_numRight', hGr]) hsp.1
    (fun y hy hysp hy0 => hsp.2.2 y hy hysp (eq_zero_of_conj_cDW M xfer roots conj keep positive d lxfer hpc R _
      (by rw [rightCut, conj_numRight, hy0]))) g hg
    (by rw [← conj_afterDoubled, h0, Matrix.mul_zero, Matrix.zero_mul])

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a cut piece is faithful** (Lemma 15.73, T0b, as printed): for a central projection `z ≤ sp`
and a map `g` of left `𝒩`-modules cut by `z` (`zg = g`), `1_{Yz} ⊗_𝒩 g = 0` forces `g = 0`. -/
theorem pieceTensor_faithful_cut_of {T : Type} [Fintype T] [DecidableEq T] (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {z : Fin k → ℂ} (hz : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z)
    (hzsp : regAlgProd (frobRegAlg R) z sp = z)
    (g : Matrix (Fin k × T) (Fin k × T) ℂ)
    (hg : ∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) * g)
    (hgz : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * g = g)
    (h0 : (rightCut M xfer roots conj keep positive d lxfer hpc R z G ⊗ₖ (1 : Matrix T T ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R g = 0) : g = 0 := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hcut : (rightCut M xfer roots conj keep positive d lxfer hpc R z G ⊗ₖ (1 : Matrix T T ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R g =
      (G ⊗ₖ (1 : Matrix T T ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * g) := by
    rw [rightCut, kron_one_mul_gen, Matrix.mul_assoc, numRight_afterDoubled, hz.1]
  rw [hcut, hgz] at h0
  have h := pieceTensor_faithful_of R G hGr hsp g hg h0
  rw [← hgz, ← hzsp, leftMulR_regAlgProd _ hA, kron_one_mul_dual, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- **The right action of `𝒩` on a numbered carrier through the passage**: `ρ(z) = c^* (1 ⊗ R_z) c`. -/
theorem numberedRightAct_eq_passConj {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U)
    (z : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      (R.carrierPass V)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass V := by
  have hP := frobRefPass_productLaw R V
  have hU := frobRefPass_unit R V
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU z]
  rfl

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece on the left is faithful** (Lemma 15.73, T0b): for a projection `G` commuting with the
right action, with right end projection `sp`, and a map `f` of left `𝒩`-modules on `𝒩 ⊗ T` with `sp f = f`,
`1_Y ⊗_𝒩 f = 0` forces `f = 0`. -/
theorem pieceTensor_faithful_right_of {T : Type} [Fintype T] [DecidableEq T]
    (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    (f : Matrix (Fin k × T) (Fin k × T) ℂ)
    (hfl : ∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix T T ℂ)) * f)
    (hfsp : (leftMulR (frobRegAlg R) sp ⊗ₖ (1 : Matrix T T ℂ)) * f = f)
    (h0 : (G ⊗ₖ (1 : Matrix T T ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0) : f = 0 := by
  rw [← hfsp]
  exact pieceTensor_faithful_of R G hGr hsp f hfl h0

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with a piece on the right is faithful** (Lemma 15.73, T0b, the mirror): for a projection `G`
commuting with the left action, with left end projection `sp′`, a numbered carrier `V` and a map `f` of right
`𝒩`-modules on `𝒩 ⊗ U` with `f sp′ = f`, `f ⊗_𝒩 1_Y = 0` (the piece placed after the carrier) forces `f = 0`. -/
theorem pieceTensor_faithful_left_of {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U)
    (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGl : ∀ z, G * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * G)
    {sp : Fin k → ℂ} (hsp : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    (f : Matrix (Fin k × U) (Fin k × U) ℂ)
    (hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f)
    (hfsp : f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) sp = f)
    (h0 : (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0) : f = 0 := by
  rw [← hfsp, numberedRightAct_eq_passConj]
  exact faithful_leftTensor (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) G hGl hsp.1
    (fun y hy hysp hy0 => hsp.2.2 y hy hysp hy0) (R.carrierPass V) (R.carrierPass_unitary V).1
    (R.carrierPass_unitary V).2 f (fun a => by rw [← numberedRightAct_eq_passConj]; exact hfr a) h0

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with the piece of a label on the left is faithful** (Lemma 15.73, T0b), at the right end
projection `sp` of the piece: for a map `f` of bimodules on a numbered carrier with `sp f = f`, `1_Y ⊗_𝒩 f = 0`
forces `f = 0`. -/
theorem pieceTensor_faithful_right
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U)
    {sp : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    (f : Matrix (Fin k × U) (Fin k × U) ℂ)
    (hfl : ∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f)
    (hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f)
    (hfsp : (leftMulR (frobRegAlg R) sp ⊗ₖ (1 : Matrix U U ℂ)) * f = f)
    (h0 : (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix U U ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0) : f = 0 :=
  pieceTensor_faithful_right_of R _ (pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x) hsp f
    hfl hfsp h0

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Tensoring with the piece of a label on the right is faithful** (Lemma 15.73, T0b, the mirror), at the left end
projection `sp′` of the piece: for a map `f` of bimodules on a numbered carrier with `f sp′ = f`, `f ⊗_𝒩 1_Y = 0`
forces `f = 0`. -/
theorem pieceTensor_faithful_left (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U]
    (V : (Fp).Carrier U) {sp : Fin k → ℂ}
    (hsp : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    (f : Matrix (Fin k × U) (Fin k × U) ℂ)
    (hfl : ∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f)
    (hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f)
    (hfsp : f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) sp = f)
    (h0 : (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ pieceProj M xfer roots conj keep positive d lxfer hpc R x).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0) : f = 0 :=
  pieceTensor_faithful_left_of R V _ (fun z => (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm)
    hsp f hfr hfsp h0

/-! ### The dual piece -/

/-- **The dual piece** `Yᵛ` (the piece read from its other end): the projection `G` carried by the passage `c` of
`𝒩` through the doubled wire to `Vᵛ V ⊗ 𝒩` and read on `𝒩 ⊗ Vᵛ V`, where the right action of `𝒩` on `Y` becomes
the left action of `𝒩ᵒᵖ` and the left action of `𝒩` on `Y` the right action of `𝒩ᵒᵖ`. -/
def pieceDual (G : Matrix (Fin k × DW) (Fin k × DW) ℂ) : Matrix (Fin k × DW) (Fin k × DW) ℂ :=
  (cDW * G * (cDW)ᴴ).submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW)

/-- **The left action on the dual piece**: `R_z ⊗ 1`, the right action of `𝒩` on the piece read at its other end. -/
def dualLeft (z : Fin k → ℂ) : Matrix (Fin k × DW) (Fin k × DW) ℂ :=
  rightMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix DW DW ℂ)

/-- **The right action on the dual piece**: the left action of `𝒩` on the piece read at its other end. -/
def dualRight (z : Fin k → ℂ) : Matrix (Fin k × DW) (Fin k × DW) ℂ :=
  (cDW * numLeft M xfer roots conj keep positive d lxfer hpc R z * (cDW)ᴴ).submatrix (Equiv.prodComm (Fin k) DW)
    (Equiv.prodComm (Fin k) DW)

theorem dualLeft_eq (z : Fin k → ℂ) :
    dualLeft M xfer roots conj keep positive d lxfer hpc R z = (cDW * numRight M xfer roots conj keep positive d lxfer hpc R z * (cDW)ᴴ).submatrix
      (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  have e : cDW * numRight M xfer roots conj keep positive d lxfer hpc R z * (cDW)ᴴ =
      (1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z := by
    rw [numRight_eq_carrierConj]
    simp only [← Matrix.mul_assoc]
    rw [hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [e, dualLeft]
  ext ⟨a, u⟩ ⟨b, v⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

theorem submatrix_prodComm_mul (X Y : Matrix (DW × Fin k) (DW × Fin k) ℂ) :
    X.submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) *
        Y.submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) =
      (X * Y).submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) :=
  Matrix.submatrix_mul_equiv X Y _ _ _

theorem conj_cDW_mul (X Y : Matrix (Fin k × DW) (Fin k × DW) ℂ) :
    (cDW * X * (cDW)ᴴ) * (cDW * Y * (cDW)ᴴ) = cDW * (X * Y) * (cDW)ᴴ := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cDW)ᴴ cDW, hu, Matrix.one_mul]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Bending through the cups of the doubled wire** (Lemma 15.74, proof): for a piece `G` commuting with the two
actions, `e Yᵛ = Yᵛ b` exactly when `bY = Ye`. -/
theorem pieceDual_bend (G : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hGl : ∀ z, G * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * G)
    (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G) (e b : Fin k → ℂ) :
    dualLeft M xfer roots conj keep positive d lxfer hpc R e * pieceDual M xfer roots conj keep positive d lxfer hpc R G =
        pieceDual M xfer roots conj keep positive d lxfer hpc R G *
          dualRight M xfer roots conj keep positive d lxfer hpc R b ↔
      leftCut M xfer roots conj keep positive d lxfer hpc R b G = rightCut M xfer roots conj keep positive d lxfer hpc R e G := by
  have key : ∀ X Y : Matrix (Fin k × DW) (Fin k × DW) ℂ,
      (cDW * X * (cDW)ᴴ).submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) =
        (cDW * Y * (cDW)ᴴ).submatrix (Equiv.prodComm (Fin k) DW) (Equiv.prodComm (Fin k) DW) ↔ X = Y := by
    intro X Y
    constructor
    · intro h
      have h1 : cDW * X * (cDW)ᴴ = cDW * Y * (cDW)ᴴ := by
        have := congrArg (fun Z : Matrix (Fin k × DW) (Fin k × DW) ℂ =>
          Z.submatrix (Equiv.prodComm (Fin k) DW).symm (Equiv.prodComm (Fin k) DW).symm) h
        simpa [Matrix.submatrix_submatrix] using this
      have h2 := eq_zero_of_conj_cDW M xfer roots conj keep positive d lxfer hpc R (X - Y)
        (by rw [Matrix.mul_sub, Matrix.sub_mul, h1, sub_self])
      exact sub_eq_zero.mp h2
    · rintro rfl; rfl
  rw [dualLeft_eq, pieceDual, dualRight, submatrix_prodComm_mul, submatrix_prodComm_mul, conj_cDW_mul, conj_cDW_mul,
    key, leftCut, rightCut, hGl b, ← hGr e]
  exact eq_comm

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Bending the piece of a label** (Lemma 15.74, proof): `e Yᵛ = Yᵛ b` exactly when `bY = Ye`. -/
theorem pieceDual_bend_pieceProj
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (x : Cs.X pieceSort) (e b : Fin k → ℂ) :
    dualLeft M xfer roots conj keep positive d lxfer hpc R e *
        pieceDual M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        pieceDual M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
          dualRight M xfer roots conj keep positive d lxfer hpc R b ↔
      leftCut M xfer roots conj keep positive d lxfer hpc R b (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  pieceDual_bend R _ (fun z => (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm)
    (pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x) e b

end Piece

end SymPlGH.Paper.Section15Steps
