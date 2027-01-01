module

public import SymPlGH.Evaluation.Odd.Structure.OuterChart
public import SymPlGH.Evaluation.Odd.Positions.OfSForm
public import SymPlGH.Core.Native.NativeSameClassProduct

/-!
# The transition `T = G_R^* G_L` of the S-host (Lemma 15.16)

Lemma 15.16 (`T := G_R^* G_L : D_L ⊗ A_R → A_R ⊗ D_L` is unitary, `G_L = G_R
T`, and composition reads, in the chart `G_L`, as `a^(1/2) m` with
`m := (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`; the product naturality of `T` on both strands and the sums of the `P_λ` and
of the `Q_y` give its unit flips).

For a class numbering `C` of a Hadamard matrix `H` with its double Hadamard form, the S-form of
Corollary 15.10 is a flat form (`sFlat`), whose transition (`Positions.FlatForm.transit`) is read in the
coordinates of `H` (`transitS`). The two charts `outerChartL`, `outerChartR` are the charts
`chartL`, `chartR` of the flat form up to one common scalar (`outerChartL_apply_eq`,
`outerChartR_apply_eq`), so `G_L = G_R T` (`outerChartR_mul_transitS`) and `T = G_Rᴴ G_L`
(`transitS_eq`). The laws of `T` (`transitS_isometry`, `transitS_coisometry`, `transitS_mul_fine`,
`transitS_mul_outer`) are those of `FlatForm.transit` read through the column numbering.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Positions
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Kronecker ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- The class incidence of the fine row classes in the original rows. -/
abbrev fineIncidence : Matrix I S ℂ :=
  (hadamardClassIncidence : Matrix (Fin (Fintype.card I / S.card) × S) S ℂ).submatrix C.row
    (Equiv.refl _)

/-- The order of `I` is the product of the class count and the class size. -/
theorem card_eq_card_mul (e : I ≃ Fin (Fintype.card I / S.card) × S) : (Fintype.card I : ℂ) =
    (Fintype.card (Fin (Fintype.card I / S.card)) : ℂ) * (Fintype.card S : ℂ) := by
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  exact congrArg _ (Fintype.card_congr e)

/-- The Hadamard class scale is nonzero. -/
theorem hadamardClassScale_ne_zero' (J : Type) [Fintype J] [Nonempty J] :
    hadamardClassScale J ≠ 0 := by
  intro h
  have e := hadamardClassScale_mul_self (D := J)
  rw [h, zero_mul] at e
  exact absurd e.symm (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **The S-form of Corollary 15.10 as a flat form**, normalized by `q^(-1/2)`. -/
def sFlat : FlatForm ((((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) •
    H.submatrix (rowIndex C).symm C.column.symm) :=
  FlatForm.ofSForm (F.sForm hadamard) _ (F.sForm_K_unit hadamard) (F.sForm_A_unit hadamard)
    (fun J => Positions.SForm.colA_square (F.sForm hadamard) J) rfl rfl (by
      have h := hadamardClassScale_mul_self (D := I)
      unfold hadamardClassScale at h
      rw [pow_two, h, ← card_eq_card_mul C.column]
      have : Nonempty I := ⟨(Classical.arbitrary S).val⟩
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **The transition `T`** in the coordinates of `H`: rows `(y', κ)` of `A_R ⊗ D_L`, columns
`(λ, y)` of `D_L ⊗ A_R`. -/
def transitS : Matrix (I × S) (S × I) ℂ :=
  Matrix.of fun yκ ty => (sFlat C F hadamard).transit (C.column yκ.1, yκ.2) (ty.1, C.column ty.2)

/-- The common scalar between the charts and those of the flat form. -/
abbrev chartRatio (I : Type) [Fintype I] (S : Finset I) : ℂ :=
  hadamardClassScale (Fin (Fintype.card I / S.card)) * (hadamardClassScale I)⁻¹

/-- The first coordinate of the row index of `i` is the second coordinate of the chart row of `i`. -/
theorem rowIndex_fst (i : I) : (rowIndex C i).1 = (C.row i).2 := rfl

/-- The entries of the normalized Hadamard matrix read in the row and column charts are the class
    scale times the Hadamard entries. -/
theorem flat_entry (i y : I) :
    ((((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) • H.submatrix (rowIndex C).symm C.column.symm)
      (rowIndex C i) (C.column y) = hadamardClassScale I * H i y := by
  simp [hadamardClassScale]

/-- Entries of the outer left chart through the flat left chart. -/
theorem outerChartL_apply_eq (i j : I) (l : S) (y : I) :
    outerChartL H (fineIncidence C) (i, j) (l, y) = chartRatio I S *
      chartL ((((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) •
        H.submatrix (rowIndex C).symm C.column.symm) l (C.column y) (rowIndex C i) (rowIndex C j) := by
  have : Nonempty I := ⟨(Classical.arbitrary S).val⟩
  rw [chartL_apply, rowIndex_fst, flat_entry, flat_entry]
  simp only [outerChartL, of_apply, fineIncidence, submatrix_apply, hadamardClassIncidence,
    Equiv.refl_apply]
  have hs := hadamardClassScale_ne_zero' I
  have hconj : conj (hadamardClassScale I) = hadamardClassScale I := hadamardClassScale_adjoint
  split_ifs
  · rw [map_mul, hconj]
    field_simp
    try rfl
  · simp

/-- Entries of the outer right chart are the chart ratio times entries of the right chart of the
    normalized Hadamard matrix. -/
theorem outerChartR_apply_eq (i j : I) (y : I) (l : S) :
    outerChartR H (fineIncidence C) (i, j) (y, l) = chartRatio I S *
      chartR ((((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) •
        H.submatrix (rowIndex C).symm C.column.symm) (C.column y) l (rowIndex C i) (rowIndex C j) := by
  have : Nonempty I := ⟨(Classical.arbitrary S).val⟩
  rw [chartR_apply, rowIndex_fst, flat_entry, flat_entry]
  simp only [outerChartR, of_apply, fineIncidence, submatrix_apply, hadamardClassIncidence,
    Equiv.refl_apply]
  have hs := hadamardClassScale_ne_zero' I
  have hconj : conj (hadamardClassScale I) = hadamardClassScale I := hadamardClassScale_adjoint
  split_ifs
  · rw [map_mul, hconj]
    field_simp
    change H i y * star (H j y) * _ = H i y * _ * star (H j y)
    ring
  · simp

/-- **`G_L = G_R T`** (Lemma 15.16). -/
theorem outerChartR_mul_transitS :
    outerChartR H (fineIncidence C) * transitS C F hadamard = outerChartL H (fineIncidence C) := by
  ext ⟨i, j⟩ ⟨l, y⟩
  rw [outerChartL_apply_eq]
  have e := congrFun (congrFun ((sFlat C F hadamard).chartL_eq_transit l (C.column y))
    (rowIndex C i)) (rowIndex C j)
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [← C.column.symm.sum_comp (fun y' => ∑ κ : S, outerChartR H (fineIncidence C) (i, j) (y', κ) *
    transitS C F hadamard (y', κ) (l, y))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, outerChartR_apply_eq,
    transitS, of_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun κ _ => ?_
  ring

/-- The fine incidence matrix is an isometry. -/
theorem fineIncidence_isometry : (fineIncidence C)ᴴ * fineIncidence C = 1 := by
  have : Nonempty (Fin (Fintype.card I / S.card)) := ⟨C.referenceClass⟩
  have h := hadamardClassIncidence_isometry (D := Fin (Fintype.card I / S.card)) (L := S)
  rw [fineIncidence, conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ C.row, h]
  simp

/-- **`T = G_R^* G_L`.** -/
theorem transitS_eq :
    transitS C F hadamard = (outerChartR H (fineIncidence C))ᴴ * outerChartL H (fineIncidence C) := by
  rw [← outerChartR_mul_transitS C F hadamard, ← Matrix.mul_assoc,
    outerChartR_isometry hadamard (fineIncidence_isometry C), Matrix.one_mul]

section Laws

/-- The entry of the transit of the S-host at `((y', κ), (t, y))` is the entry of the flat transit
    at the corresponding column indices. -/
theorem transitS_apply (y' : I) (κ t : S) (y : I) :
    transitS C F hadamard (y', κ) (t, y) =
      (sFlat C F hadamard).transit (C.column y', κ) (t, C.column y) := rfl

/-- **`T` is an isometry.** -/
theorem transitS_isometry : (transitS C F hadamard)ᴴ * transitS C F hadamard = 1 := by
  ext ⟨t, y⟩ ⟨t', y''⟩
  have h := (sFlat C F hadamard).transit_inner t t' (C.column y) (C.column y'')
  rw [Fintype.sum_prod_type, ← C.column.sum_comp] at h
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, transitS_apply]
  have e : (if (t, y) = (t', y'') then (1 : ℂ) else 0) =
      if t = t' ∧ C.column y = C.column y'' then 1 else 0 := by
    simp only [C.column.injective.eq_iff, Prod.mk.injEq]
  rw [e]
  exact h

/-- **`T` is a coisometry.** -/
theorem transitS_coisometry : transitS C F hadamard * (transitS C F hadamard)ᴴ = 1 := by
  ext ⟨z, κ⟩ ⟨z', κ'⟩
  have h := (sFlat C F hadamard).transit_outer (C.column z) (C.column z') κ κ'
  rw [Fintype.sum_prod_type] at h
  have h' : ∑ t : S, ∑ y : I, (sFlat C F hadamard).transit (C.column z, κ) (t, C.column y) *
      conj ((sFlat C F hadamard).transit (C.column z', κ') (t, C.column y)) =
      if C.column z = C.column z' ∧ κ = κ' then 1 else 0 := by
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => C.column.sum_comp (fun w =>
      (sFlat C F hadamard).transit (C.column z, κ) (t, w) *
        conj ((sFlat C F hadamard).transit (C.column z', κ') (t, w)))
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, transitS_apply]
  have e : (if (z, κ) = (z', κ') then (1 : ℂ) else 0) =
      if C.column z = C.column z' ∧ κ = κ' then 1 else 0 := by
    simp only [C.column.injective.eq_iff, Prod.mk.injEq]
  rw [e]
  exact h'

/-- **Product naturality of `T` on the fine strand**: the blocks of `T` at a fixed output fine
label multiply as the COPY of `D_L`. -/
theorem transitS_mul_fine (k b c : S) :
    passageBlock (transitS C F hadamard) k b * passageBlock (transitS C F hadamard) k c =
      if b = c then passageBlock (transitS C F hadamard) k b else 0 := by
  ext y' y
  have h := (sFlat C F hadamard).transit_mul_fine (C.column y') (C.column y) k b c
  rw [← C.column.sum_comp] at h
  rw [Matrix.mul_apply]
  simp only [passageBlock, transitS_apply]
  rw [h]
  split_ifs <;> simp [passageBlock, transitS_apply]

/-- Multiplying by the adjoint of the coordinate copy reads a matrix on the diagonal and is zero
    off it. -/
theorem mul_copyAdj_apply {V : Type} (M : Matrix V I ℂ) (v : V) (y₁ y₂ : I) :
    (M * (coordinateCopy (C := I))ᴴ) v (y₁, y₂) = if y₁ = y₂ then M v y₁ else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : y₁ = y₂
  · subst e
    rw [Finset.sum_eq_single y₁]
    · simp [coordinateCopy]
    · intro w _ hw; simp [coordinateCopy, Ne.symm hw]
    · simp
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero fun w _ => by
      by_cases h : (y₁, y₂) = (w, w)
      · exact absurd ((Prod.mk.injEq _ _ _ _).mp h |>.1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp [coordinateCopy, h]

/-- **Product naturality of `T` on the outer strand**, in carrier form: the COPY product of `A_R`
is natural for the successive passage of `D_L` through two copies of `A_R`. -/
theorem transitS_mul_outer :
    transitS C F hadamard * ((1 : Matrix S S ℂ) ⊗ₖ (coordinateCopy (C := I))ᴴ) =
      ((coordinateCopy (C := I))ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (transitS C F hadamard) (transitS C F hadamard) := by
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  ext y' ⟨y₁, y₂⟩
  rw [mul_copyAdj_apply, coordinateCopy_adjoint_mul_apply, passageBlock_successiveCarrierPassage]
  have h := (sFlat C F hadamard).transit_mul_outer (C.column y') (C.column y₁) (C.column y₂) b a
  simp only [Matrix.sum_apply, kroneckerMap_apply, passageBlock, transitS_apply]
  rw [h]
  simp only [C.column.injective.eq_iff]

end Laws

end SymPlGH.Evaluation.Odd
