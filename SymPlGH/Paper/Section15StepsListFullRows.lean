module

public import SymPlGH.Paper.Section15StepsRowFunctions
public import SymPlGH.Paper.Section15StepsStandard
public import SymPlGH.Paper.Section15StepsListFullAlgebra
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural

/-!
# Lemma 15.15 for lists: the functions on the rows with lists

In the groups D5 to D10 the algebra `𝒩` is a list algebra (head of Part D, *Lists and numberings*):
the frame `F.Tup sort` of the code family with the frame product `m_𝒩 = F.frameMul sort` and the
constant unit. Let `A` be a wire of functions with the entrywise product `μ = copyᴴ` and the unit `𝟙`,
passed by the label wires by passages that are natural for the copying (`CarrierMagic`,
`CarrierRowUnit`; for the leg `L_0` of the functions on the rows `M.AL`, for the leg of the functions
on the columns `M.AR`). The passage `P : 𝒩 ⊗ A → A ⊗ 𝒩` is the passage of the list wire through `A`,
the cable of the passages of the codes of the numbers (`F.framePassage A sort`). On
`M_L = A ⊗ 𝒩` the product is

  `m = (μ ⊗ m_𝒩) (1 ⊗ P ⊗ 1)`, `(f ⊗ η) (f' ⊗ η') = ∑_j f f'_j ⊗ η_j η'` where `P (η ⊗ f') = ∑_j f'_j ⊗ η_j`.

The proofs are made once for any passage `P` and any special dagger Frobenius `𝒩` with the laws
used (`rowList*`), and read at lists.

* `rowListMul`, `rowListUnit`: the product and the unit of `A ⊗ 𝒩`.
* `rowList_sdf`, `rowList_standardForm`: `M_L` is special dagger Frobenius, and in standard form
  (`IsStandardForm`).
* `rowList_leftMul_function`, `rowList_rightMul_list`, `rowList_leftMul_list`,
  `rowList_rightMul_function`: (15.fourmult).
* `rowList_homs`: `f ↦ f ⊗ 1` and `η ↦ 𝟙 ⊗ η` are homomorphisms.
* `listPass_unitary`, `listPass_mulNatural`, `listPass_unitNatural`, `listPass_carrierMagic`,
  `listPass_carrierRowUnit`: the laws of the passage of the list wire through `A`.
* `row_functions_lists`: **Lemma 15.15 for lists**; `row_functions_lists_rows`,
  `row_functions_lists_columns`: at the matrices of the shores, for the functions on the rows
  (`M_L = L_0 ⊗ 𝒩`) and on the columns (`M_R = R_0 ⊗ 𝒩`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-! ### The algebra `A ⊗ 𝒩` for a passage `P` -/

section Opened

variable {R G : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
  (P : Matrix (R × G) (G × R) ℂ) (mN : Matrix G (G × G) ℂ) (uN : Matrix G Unit ℂ)

/-- **The product of `A ⊗ 𝒩`**: `m = (μ ⊗ m_𝒩) (1 ⊗ P ⊗ 1)`. -/
abbrev rowListMul : Matrix (R × G) ((R × G) × (R × G)) ℂ :=
  openedMul (coordinateCopy (C := R))ᴴ P mN

/-- The unit `𝟙 ⊗ 1_𝒩` of `A ⊗ 𝒩`. -/
abbrev rowListUnit : Matrix (R × G) Unit ℂ := columnTensor (onesCol R) uN

variable (lN : SpecialDaggerFrobeniusMatrix mN uN 1) (u1 : Pᴴ * P = 1) (u2 : P * Pᴴ = 1)
  (prod : MatrixPassNatural (successiveCablePassage P P) P mN)
  (unitN : MatrixPassNatural unitCarrierPassage P uN)
  (cm : CarrierMagic P) (cru : CarrierRowUnit P)
  (normN : (uNᴴ * uN) () () = (Fintype.card G : ℂ))

include lN u1 u2 prod unitN cm cru in
/-- **`A ⊗ 𝒩` is a special dagger Frobenius algebra** with the unit `𝟙 ⊗ 1_𝒩`. -/
theorem rowList_sdf : SpecialDaggerFrobeniusMatrix (rowListMul P mN) (rowListUnit (R := R) uN) 1 := by
  have natA := prod.adjoint (successiveCablePassage_unitary _ _ u1 u2 u1 u2).2 u1
  have h := opened_specialDaggerFrobenius (coordinateCopy (C := R))ᴴ Pᴴ mN (onesCol R) uN
    coordinateCopy_specialDaggerFrobenius lN
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u1)
    (by rw [Matrix.conjTranspose_conjTranspose]
        exact copyNatural_of_columnProduct _ ((columnProduct_adjoint_iff P).mpr cm))
    (by rw [Matrix.conjTranspose_conjTranspose]; exact natA)
    (unitNatural_of_rowUnit _ ((rowUnit_adjoint_iff P).mpr cru))
    (by rw [Matrix.conjTranspose_conjTranspose]; exact unitN)
  rwa [Matrix.conjTranspose_conjTranspose] at h

include lN u1 u2 prod unitN cm cru normN in
/-- **`A ⊗ 𝒩` is an algebra in standard form**: the three hypotheses of the step *An algebra in
standard form*, `m m^* = 1`, the adjoint of every left multiplication is a left multiplication,
`‖1‖² = dim (A ⊗ 𝒩)`. -/
theorem rowList_standardForm : IsStandardForm (rowListMul P mN) (rowListUnit (R := R) uN) := by
  have laws := rowList_sdf P mN uN lN u1 u2 prod unitN cm cru
  refine ⟨laws.assoc, laws.leftUnit, laws.rightUnit, laws.special, fun a =>
    ⟨frobeniusPointAdjoint (rowListMul P mN) (rowListUnit (R := R) uN) a,
      (frobeniusLeftAction_adjoint_point a laws Matrix.conjTranspose_one (Matrix.one_mul _)
        (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
        (by rw [Matrix.one_kronecker_one, Matrix.mul_one])).symm⟩, ?_⟩
  rw [columnTensor_unitNormSq, normN, Fintype.card_prod]
  simp [Matrix.mul_apply, onesCol]

include unitN in
/-- `P` carries `1_𝒩` across, in entries. -/
theorem rowList_unit_apply (s r' : R) (y' : G) :
    ∑ g, uN g () * P (s, y') (g, r') = if s = r' then uN y' () else 0 := by
  have h := congrFun (congrFun unitN (s, y')) ((), r')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit,
    Finset.sum_singleton] at h
  rw [← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

include u2 cru in
/-- `P` carries `𝟙` across: `∑_{r'} P((s, y'), (g, r')) = [y' = g]`. -/
theorem rowList_ones_apply (s : R) (y' g : G) :
    ∑ r', P (s, y') (g, r') = if y' = g then 1 else 0 := by
  have hU : RowUnit Pᴴ := (rowUnit_adjoint_iff P).mpr cru
  have back : Pᴴ *ᵥ (fun q : R × G => if q.2 = g then (1 : ℂ) else 0) =
      fun q : G × R => if q.1 = g then (1 : ℂ) else 0 := by
    funext ⟨y, r⟩
    have h := congrFun (congrFun (hU r) y) g
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← h]
  have fwd := congrArg (fun v => P *ᵥ v) back
  simp only [Matrix.mulVec_mulVec, u2, Matrix.one_mulVec] at fwd
  have e := congrFun fwd (s, y')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e.symm

include lN in
theorem rowList_left_apply (g₀ g' : G) :
    ∑ y', mN g₀ (y', g') * uN y' () = if g₀ = g' then 1 else 0 := by
  have h := congrFun (congrFun lN.leftUnit g₀) g'
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]

include lN in
theorem rowList_right_apply (g₀ y' : G) :
    ∑ g', mN g₀ (y', g') * uN g' () = if g₀ = y' then 1 else 0 := by
  have h := congrFun (congrFun lN.rightUnit g₀) y'
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [← h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

include lN unitN in
/-- **(15.fourmult), first**: `L_{f ⊗ 1} = M_f ⊗ 1`. -/
theorem rowList_leftMul_function (f : Matrix R Unit ℂ) :
    frobeniusLeftAction (rowListMul P mN) (columnTensor f uN) =
      frobeniusLeftAction (coordinateCopy (C := R))ᴴ f ⊗ₖ (1 : Matrix G G ℂ) := by
  have hU := rowList_unit_apply P uN unitN
  have hL := rowList_left_apply mN uN lN
  unfold rowListMul frobeniusLeftAction
  ext ⟨r₀, g₀⟩ ⟨r', g'⟩
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ g, (∑ y', P (r₀, y') (g, r') * mN g₀ (y', g')) * (f r₀ () * uN g ()) =
      f r₀ () * ∑ y', mN g₀ (y', g') * ∑ g, uN g () * P (r₀, y') (g, r') := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  simp only [hU]
  by_cases h : r₀ = r'
  · subst h
    simp only [ite_true, hL]
    split_ifs <;> simp
  · simp [h, Ne.symm h]

include u2 cru in
/-- **(15.fourmult), second**: `R_{𝟙 ⊗ η} = 1 ⊗ R_η`. -/
theorem rowList_rightMul_list (η : Matrix G Unit ℂ) :
    rowListMul P mN * insertRightUnit (columnTensor (onesCol R) η) =
      (1 : Matrix R R ℂ) ⊗ₖ (mN * insertRightUnit η) := by
  have hO := rowList_ones_apply P u2 cru
  unfold rowListMul
  ext ⟨r₀, g₀⟩ ⟨r, g⟩
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply, onesCol,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ x, ∑ x₁, (∑ x₂, P (r₀, x₂) (g, x) * mN g₀ (x₂, x₁)) * η x₁ () = ∑ x₁, mN g₀ (g, x₁) * η x₁ () := by
    have h1 : ∀ x₁, ∑ x, (∑ x₂, P (r₀, x₂) (g, x) * mN g₀ (x₂, x₁)) * η x₁ () = mN g₀ (g, x₁) * η x₁ () := by
      intro x₁
      calc ∑ x, (∑ x₂, P (r₀, x₂) (g, x) * mN g₀ (x₂, x₁)) * η x₁ ()
          = ∑ x₂, (∑ x, P (r₀, x₂) (g, x)) * (mN g₀ (x₂, x₁) * η x₁ ()) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x _ => by ring
        _ = mN g₀ (g, x₁) * η x₁ () := by
            simp only [hO, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₁ _ => h1 x₁
  rw [e]
  by_cases h : r = r₀
  · subst h; simp
  · simp [h, Ne.symm h]

include u2 prod in
/-- **(15.fourmult), third**: `L_{𝟙 ⊗ η} = P (L_η ⊗ 1) P^*`. -/
theorem rowList_leftMul_list (η : Matrix G Unit ℂ) :
    frobeniusLeftAction (rowListMul P mN) (columnTensor (onesCol R) η) =
      P * (frobeniusLeftAction mN η ⊗ₖ (1 : Matrix R R ℂ)) * Pᴴ := by
  suffices key : frobeniusLeftAction (rowListMul P mN) (columnTensor (onesCol R) η) * P =
      P * (frobeniusLeftAction mN η ⊗ₖ (1 : Matrix R R ℂ)) by
    rw [← key, Matrix.mul_assoc, u2, Matrix.mul_one]
  have hM := prod
  unfold rowListMul frobeniusLeftAction
  unfold MatrixPassNatural at hM
  ext ⟨r₀, g₀⟩ ⟨b, r'⟩
  have h : ∀ g, (P * (mN ⊗ₖ (1 : Matrix R R ℂ))) (r₀, g₀) ((g, b), r') =
      (((1 : Matrix R R ℂ) ⊗ₖ mN) * successiveCablePassage P P) (r₀, g₀) ((g, b), r') :=
    fun g => congrFun (congrFun hM (r₀, g₀)) ((g, b), r')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    successiveCablePassage, passageBlock, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply, onesCol,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have rhs : ∑ x, P (r₀, g₀) (x, r') * ∑ x₁, mN x (x₁, b) * η x₁ () =
      ∑ g, η g () * ∑ x, P (r₀, g₀) (x, r') * mN x (g, b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
  rw [rhs]
  simp only [h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum4_reorder]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y₁ _ =>
    Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
  ring

include lN u2 cm in
/-- **(15.fourmult), fourth**: `R_{f ⊗ 1} = P (1 ⊗ M_f) P^*`. -/
theorem rowList_rightMul_function (f : Matrix R Unit ℂ) :
    rowListMul P mN * insertRightUnit (columnTensor f uN) =
      P * ((1 : Matrix G G ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) * Pᴴ := by
  have hR := rowList_right_apply mN uN lN
  suffices key : rowListMul P mN * insertRightUnit (columnTensor f uN) * P =
      P * ((1 : Matrix G G ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) by
    rw [← key, Matrix.mul_assoc, u2, Matrix.mul_one]
  unfold rowListMul frobeniusLeftAction
  ext ⟨r₀, g₀⟩ ⟨b, r'⟩
  have h := fun r'' => cm b g₀ r₀ r' r''
  simp only [Matrix.mul_apply, insertRightUnit, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [passageBlock] at h
  have inner : ∀ g r'', ∑ g'', (∑ y', P (r₀, y') (g, r'') * mN g₀ (y', g'')) * (f r'' () * uN g'' ()) =
      P (r₀, g₀) (g, r'') * f r'' () := by
    intro g r''
    calc ∑ g'', (∑ y', P (r₀, y') (g, r'') * mN g₀ (y', g'')) * (f r'' () * uN g'' ())
        = ∑ y', P (r₀, y') (g, r'') * f r'' () * ∑ g'', mN g₀ (y', g'') * uN g'' () := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun g'' _ => by ring
      _ = _ := by
          simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [inner]
  calc ∑ g, (∑ r'', P (r₀, g₀) (g, r'') * f r'' ()) * P (r₀, g) (b, r')
      = ∑ r'', f r'' () * ∑ g, P (r₀, g) (b, r') * P (r₀, g₀) (g, r'') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r'' _ => Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
        simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

include u1 u2 cru in
/-- The inverse of `P` carries `𝟙 ⊗ x` to `x ⊗ 𝟙`, and `P` carries `x ⊗ 𝟙` to `𝟙 ⊗ x`. -/
theorem rowList_ones_vector (x : Matrix G Unit ℂ) :
    Pᴴ * columnTensor (onesCol R) x = columnTensor x (onesCol R) ∧
      P * columnTensor x (onesCol R) = columnTensor (onesCol R) x := by
  have hU : RowUnit Pᴴ := (rowUnit_adjoint_iff P).mpr cru
  have back : Pᴴ * columnTensor (onesCol R) x = columnTensor x (onesCol R) := by
    ext ⟨y, r⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, onesCol, Matrix.of_apply, one_mul,
      mul_one]
    have e : ∀ g, ∑ r', Pᴴ (y, r) (r', g) = if y = g then 1 else 0 := by
      intro g
      have h := congrFun (congrFun (hU r) y) g
      simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨back, ?_⟩
  rw [← back, ← Matrix.mul_assoc, u2, Matrix.one_mul]

include lN u1 u2 prod unitN cru in
/-- **The maps `f ↦ f ⊗ 1_𝒩` and `η ↦ 𝟙 ⊗ η` are homomorphisms.** -/
theorem rowList_homs (f f' : Matrix R Unit ℂ) (η η' : Matrix G Unit ℂ) :
    rowListMul P mN * columnTensor (columnTensor f uN) (columnTensor f' uN) =
      columnTensor ((coordinateCopy (C := R))ᴴ * columnTensor f f') uN ∧
    rowListMul P mN * columnTensor (columnTensor (onesCol R) η) (columnTensor (onesCol R) η') =
      columnTensor (onesCol R) (mN * columnTensor η η') := by
  constructor
  · rw [mul_columnTensor_eq_leftAction, rowList_leftMul_function P mN uN lN unitN,
      kronecker_mul_columnTensor, Matrix.one_mul, ← mul_columnTensor_eq_leftAction]
  · have hv := rowList_ones_vector P u1 u2 cru
    rw [mul_columnTensor_eq_leftAction, rowList_leftMul_list P mN u2 prod,
      Matrix.mul_assoc, (hv η').1, Matrix.mul_assoc, kronecker_mul_columnTensor, Matrix.one_mul,
      (hv _).2, ← mul_columnTensor_eq_leftAction]

include lN u1 u2 prod unitN cm cru normN in
/-- **Lemma 15.15 for `A ⊗ 𝒩`**: the product is associative with the unit `𝟙 ⊗ 1_𝒩`; `f ↦ f ⊗ 1_𝒩`
and `η ↦ 𝟙 ⊗ η` are homomorphisms; the multiplications by these elements are (15.fourmult); and
`A ⊗ 𝒩` is an algebra in standard form. -/
theorem rowList_lemma :
    (rowListMul P mN * multiplyFirstPair (rowListMul P mN) =
        rowListMul P mN * ((1 : Matrix (R × G) (R × G) ℂ) ⊗ₖ rowListMul P mN) ∧
      rowListMul P mN * insertLeftUnit (rowListUnit (R := R) uN) = 1 ∧
      rowListMul P mN * insertRightUnit (rowListUnit (R := R) uN) = 1) ∧
    (∀ (f f' : Matrix R Unit ℂ) (η η' : Matrix G Unit ℂ),
      rowListMul P mN * columnTensor (columnTensor f uN) (columnTensor f' uN) =
        columnTensor ((coordinateCopy (C := R))ᴴ * columnTensor f f') uN ∧
      rowListMul P mN * columnTensor (columnTensor (onesCol R) η) (columnTensor (onesCol R) η') =
        columnTensor (onesCol R) (mN * columnTensor η η')) ∧
    (∀ f : Matrix R Unit ℂ,
      frobeniusLeftAction (rowListMul P mN) (columnTensor f uN) =
        frobeniusLeftAction (coordinateCopy (C := R))ᴴ f ⊗ₖ (1 : Matrix G G ℂ)) ∧
    (∀ η : Matrix G Unit ℂ,
      rowListMul P mN * insertRightUnit (columnTensor (onesCol R) η) =
        (1 : Matrix R R ℂ) ⊗ₖ (mN * insertRightUnit η)) ∧
    (∀ η : Matrix G Unit ℂ,
      frobeniusLeftAction (rowListMul P mN) (columnTensor (onesCol R) η) =
        P * (frobeniusLeftAction mN η ⊗ₖ (1 : Matrix R R ℂ)) * Pᴴ) ∧
    (∀ f : Matrix R Unit ℂ,
      rowListMul P mN * insertRightUnit (columnTensor f uN) =
        P * ((1 : Matrix G G ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) * Pᴴ) ∧
    IsStandardForm (rowListMul P mN) (rowListUnit (R := R) uN) := by
  have laws := rowList_sdf P mN uN lN u1 u2 prod unitN cm cru
  exact ⟨⟨laws.assoc, laws.leftUnit, laws.rightUnit⟩,
    fun f f' η η' => rowList_homs P mN uN lN u1 u2 prod unitN cru f f' η η',
    rowList_leftMul_function P mN uN lN unitN,
    rowList_rightMul_list P mN u2 cru,
    rowList_leftMul_list P mN u2 prod,
    rowList_rightMul_function P mN uN lN u2 cm,
    rowList_standardForm P mN uN lN u1 u2 prod unitN cm cru normN⟩

end Opened

/-! ### The passage of the list wire through a wire of functions -/

section Lists

variable (F : CodeFamily Bool) {R : Type} [Fintype R] [DecidableEq R] (A : F.Carrier R)

/-- The passage of the list wire through `A` is unitary. -/
theorem listPass_unitary {N : ℕ} (sort : Fin N → Bool) :
    (F.framePassage A sort)ᴴ * F.framePassage A sort = 1 ∧
      F.framePassage A sort * (F.framePassage A sort)ᴴ = 1 :=
  have hu := CodeFamily.cablePass_unitary (fun i => A.pass (sort i)) (fun i => A.magic (sort i))
  ⟨hu.2, hu.1⟩

/-- **The passage of the list wire through `A` is natural for the product of `𝒩`.** -/
theorem listPass_mulNatural {N : ℕ} (sort : Fin N → Bool) :
    MatrixPassNatural (successiveCablePassage (F.framePassage A sort) (F.framePassage A sort))
      (F.framePassage A sort) (F.frameMul sort) := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨⟨x, y''⟩, y⟩
  have h := Evaluation.Odd.Codes.FrameChain.framePassage_productLaw F sort A y' v x y'' y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [h]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have rot : ∀ (f : R → F.Tup sort → F.Tup sort → ℂ), ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
    intro f
    calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [rot]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₁ _ => ?_
  ring

/-- **The passage of the list wire through `A` carries the unit of `𝒩` across.** -/
theorem listPass_unitNatural {n : ℕ} (sort : Fin (n + 2) → Bool) :
    MatrixPassNatural unitCarrierPassage (F.framePassage A sort) (listUnitCol F sort) := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨⟨⟩, y⟩
  have h := congrFun (Evaluation.Odd.Codes.FrameChain.framePassage_elem_unit F A sort y' y) v
  simp only [Matrix.mulVec, dotProduct, Evaluation.Odd.Codes.strandBlock] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, listUnitCol, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit,
    Finset.sum_singleton, CodeFamily.frameUnit] at h ⊢
  rw [h]
  by_cases hy : y' = y <;> simp [hy, CodeFamily.frameUnit]

/-- **The coproduct of `A` passes the passage of the list wire** (the carrier column law). -/
theorem listPass_carrierMagic (magic : ∀ t, CarrierMagic (A.pass t)) {N : ℕ} (sort : Fin N → Bool) :
    CarrierMagic (F.framePassage A sort) := by
  intro u w x a c
  have h := SymPlGH.Evaluation.Frames.carrierCopy_cableBlocks (fun i => A.pass (sort i))
    (fun i e' x' z y t => by rw [magic (sort i) x' e' z y t]; simp only [eq_comm]) w u x a c
  by_cases hac : a = c
  · subst hac
    simp only [eq_self_iff_true, ite_true] at h ⊢
    exact h
  · simp only [hac, Ne.symm hac, ite_false] at h ⊢
    exact h

/-- The columns of the entries of a cable of passages with the row law sum to the unit. -/
theorem cableBlocks_carrierRowUnit : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (R × D i) (D i × R) ℂ), (∀ i, CarrierRowUnit (P i)) →
    ∀ (w u : ∀ i, D i) (a : R), ∑ x, Evaluation.Odd.Opened.cableBlocks P w u x a = if u = w then 1 else 0
  | 0, D, _, _, P, _, w, u, a => by
    have uniq : u = w := funext fun i => i.elim0
    simp [Evaluation.Odd.Opened.cableBlocks, uniq, Matrix.one_apply]
  | k + 1, D, _, _, P, h, w, u, a => by
    have ih := cableBlocks_carrierRowUnit (fun i => P i.succ) (fun i => h i.succ)
    rw [show (∑ x, Evaluation.Odd.Opened.cableBlocks P w u x a) =
        ∑ x, (passageBlock (P 0) (w 0) (u 0) *
          Evaluation.Odd.Opened.cableBlocks (fun i => P i.succ) (fun i => w i.succ) (fun i => u i.succ)) x a from
      Finset.sum_congr rfl fun x _ => by rw [Evaluation.Odd.Opened.cableBlocks_succ]]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h 0 (u 0) (w 0), ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [show (∑ x, Evaluation.Odd.Opened.cableBlocks (fun i => P i.succ) (fun i => w i.succ)
        (fun i => u i.succ) x a) = _ from ih _ _ a]
    have e : u = w ↔ u 0 = w 0 ∧ (fun i : Fin k => u i.succ) = (fun i : Fin k => w i.succ) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · exact congrFun ht j
    by_cases h0 : u 0 = w 0 <;> by_cases ht : (fun i : Fin k => u i.succ) = (fun i : Fin k => w i.succ) <;>
      simp [e, h0, ht]

/-- **The passage of the list wire through `A` has the row law.** -/
theorem listPass_carrierRowUnit (rowU : ∀ t, CarrierRowUnit (A.pass t)) {N : ℕ} (sort : Fin N → Bool) :
    CarrierRowUnit (F.framePassage A sort) := by
  intro u w a
  exact cableBlocks_carrierRowUnit (fun i => A.pass (sort i)) (fun i => rowU (sort i)) w u a

/-- `‖1_𝒩‖² = dim 𝒩`. -/
theorem listUnitCol_normSq {n : ℕ} (sort : Fin (n + 2) → Bool) :
    ((listUnitCol F sort)ᴴ * listUnitCol F sort) () () = (Fintype.card (F.Tup sort) : ℂ) := by
  simp [Matrix.mul_apply, listUnitCol, CodeFamily.frameUnit]

variable (magic : ∀ t, CarrierMagic (A.pass t)) (rowU : ∀ t, CarrierRowUnit (A.pass t))

include magic rowU in
/-- **Lemma 15.15 for lists (row functions with lists)**: on `M_L = A ⊗ 𝒩`, `𝒩` the list algebra
and `P` the passage of the list wire through `A`, the product `m = (μ ⊗ m_𝒩)(1 ⊗ P ⊗ 1)` is
associative with the unit `𝟙 ⊗ 1_𝒩`; the maps `f ↦ f ⊗ 1_𝒩` and `η ↦ 𝟙 ⊗ η` are homomorphisms; the
multiplications by these elements are (15.fourmult),
`L_{f ⊗ 1} = M_f ⊗ 1`, `R_{𝟙 ⊗ η} = 1 ⊗ R_η`, `L_{𝟙 ⊗ η} = P (L_η ⊗ 1) P^*`, `R_{f ⊗ 1} = P (1 ⊗ M_f) P^*`;
and `M_L` satisfies the three hypotheses of an algebra in standard form. -/
theorem row_functions_lists {n : ℕ} (sort : Fin (n + 2) → Bool) :
    type_of% (rowList_lemma (F.framePassage A sort) (F.frameMul sort) (listUnitCol F sort)
      (list_specialDaggerFrobenius F sort) (listPass_unitary F A sort).1 (listPass_unitary F A sort).2
      (listPass_mulNatural F A sort) (listPass_unitNatural F A sort) (listPass_carrierMagic F A magic sort)
      (listPass_carrierRowUnit F A rowU sort) (listUnitCol_normSq F sort)) :=
  rowList_lemma _ _ _ (list_specialDaggerFrobenius F sort) (listPass_unitary F A sort).1
    (listPass_unitary F A sort).2 (listPass_mulNatural F A sort) (listPass_unitNatural F A sort)
    (listPass_carrierMagic F A magic sort) (listPass_carrierRowUnit F A rowU sort) (listUnitCol_normSq F sort)

end Lists

/-! ### At the matrices of the shores -/

section Shores

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **Lemma 15.15 for lists at the matrices of the shores, the rows**: for the leg `L_0` of the
functions on the rows (`M.AL`) and the list algebra of every list of at least two numbers, the algebra
`M_L = L_0 ⊗ 𝒩` has the properties of Lemma 15.15. -/
theorem row_functions_lists_rows (M : pair.ShoreMatrices C finite charts) {n : ℕ}
    (sort : Fin (n + 2) → Bool) :
    type_of% (row_functions_lists (outerCodeFamily _ _ M.hL M.hR) M.AL M.AL_magic M.AL_rowUnit sort) :=
  row_functions_lists _ M.AL M.AL_magic M.AL_rowUnit sort

/-- **Lemma 15.15 for lists at the matrices of the shores, the columns** (the mirror image): for the
leg `R_0` of the functions on the columns (`M.AR`), the algebra `M_R = R_0 ⊗ 𝒩` has the properties
of Lemma 15.15. -/
theorem row_functions_lists_columns (M : pair.ShoreMatrices C finite charts) {n : ℕ}
    (sort : Fin (n + 2) → Bool) :
    type_of% (row_functions_lists (outerCodeFamily _ _ M.hL M.hR) M.AR M.AR_magic M.AR_rowUnit sort) :=
  row_functions_lists _ M.AR M.AR_magic M.AR_rowUnit sort

end Shores

end SymPlGH.Paper.Section15Steps
