module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorLaws
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorSource
public import SymPlGH.Evaluation.Odd.Structure.ShoreSide

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrices of the mirror shore (Lemma 15.16)

Lemma 15.16 (the same steps on the other shore: the T-form of Corollary 15.10, the chart
`G_R'(e_μ ⊗ e_x) := b^(1/2) Q'_μ P_x`, the four-cycle `S'` and the self-passage `R_R`, and the source identification of
`W` with `F(V_(R,-1))`), Theorem 15.11.

The facts of the mirror shore at the level of matrices, the fields of `ShoreMatrices.rightSide`. The mirror chart
`G'` is the entrywise conjugate of the T-form chart, so its identities are the conjugates of those of the T-form
(the class numbering of `Hᵀ` on `T`), read through `fourCycleS = transitS.map star`:

* `conjHostMul_specialDaggerFrobenius`, `conjChart_mul_hostMul`, `conjChart_mul_onesCol`: the product of the mirror
  host, twisted by the T-form four-cycle, is a special dagger Frobenius algebra, and `G'` carries it and its unit to
  `b^(-1/2)` times the composition and `b^(1/2)` times the identity;
* `OuterOpening.trace_mirrorBlock`, `trace_mirrorTensor_block`, `leftSupport_card_mul`, `ShoreMatrices.leftPosition_diag`:
  the blocks of `O_L` through `V_(R,-1)` at its copied point are the transposes of the blocks at grade one, so they
  have the trace `|T|`, those through `V_(R,-1) ⊗ V_(R,1)` the trace `|T| q`, and the diagonal `h_L⁻¹`;
* `ShoreMatrices.DR_rightBlock`, `AR_rightBlock`: `O_R` passes `D_R` and `A_R` literally at its copied point;
* the seed: the conjugate `seedT` of the mirror seed is the seed of the T-form, in the range of the left masked source
  (`seedT_masked`); the T-form proof of the left shore (`chart_seedHostT`, `seedHostT_keep`, with the corner keep of
  the transposed palette) conjugates to the mirror host vector `seedHostR = G'^*(wR ⊗ w̄R)` with `G' t' = wR ⊗ w̄R`
  (`chart_seedHostR`), passed literally by the mirror S-host matrix (`seedHostR_keep`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder Classical

section Conj

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- Entrywise conjugation commutes with forming the opened product matrix. -/
theorem openedMul_map_star (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (μ : Matrix Y (Y × Y) ℂ) :
    (Structure.openedMul m c' μ).map star = Structure.openedMul (m.map star) (c'.map star) (μ.map star) := by
  ext p r
  simp [Structure.openedMul]

/-- The chart unit scale is real. -/
theorem chartUnitScale_star (I : Type) [Fintype I] (S : Finset I) :
    star (chartUnitScale I S) = chartUnitScale I S := by
  simp [chartUnitScale, star_mul', hadamardClassScale_adjoint]

end Conj

section FourCycle

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- The four-cycle exchange `S` of the mirror shore is natural for the successive cable passage
    against the fine coordinate copy. -/
theorem fourCycleS_natFine :
    MatrixPassNatural (fourCycleS C F hadamard)
      (successiveCablePassage (fourCycleS C F hadamard) (fourCycleS C F hadamard))
      ((coordinateCopy (C := S))ᴴ)ᴴ := by
  have h := Fine.MatrixPassNatural.map_star (transitS_natFine C F hadamard)
    (by rw [starMap_conjTranspose, starMap_conjTranspose, coordinateCopy_map_star])
  rw [successiveCablePassage_map_star] at h
  exact h

/-- The adjoint of the four-cycle exchange `S` of the mirror shore is natural for its successive
    cable passage against the outer coordinate copy. -/
theorem fourCycleS_natOuter :
    MatrixPassNatural (fourCycleS C F hadamard)ᴴ
      (successiveCablePassage (fourCycleS C F hadamard)ᴴ (fourCycleS C F hadamard)ᴴ)
      ((coordinateCopy (C := I))ᴴ)ᴴ := by
  have h := Fine.MatrixPassNatural.map_star (transitS_natOuter C F hadamard)
    (by rw [starMap_conjTranspose, starMap_conjTranspose, coordinateCopy_map_star])
  rw [successiveCablePassage_map_star, starMap_conjTranspose] at h
  exact h

/-- The four-cycle is natural for the unit carrier with the fine all-ones column. -/
theorem fourCycleS_unitFine :
    MatrixPassNatural unitCarrierPassage (fourCycleS C F hadamard) (onesCol S) := by
  have h := Fine.MatrixPassNatural.map_star (transitS_unitFine C F hadamard) onesCol_map_star
  rwa [unitCarrierPassage_map_star] at h

/-- The adjoint four-cycle is natural for the unit carrier with the outer all-ones column. -/
theorem fourCycleS_unitOuter :
    MatrixPassNatural unitCarrierPassage (fourCycleS C F hadamard)ᴴ (onesCol I) := by
  have h := Fine.MatrixPassNatural.map_star (transitS_unitOuter C F hadamard) onesCol_map_star
  rwa [unitCarrierPassage_map_star, starMap_conjTranspose] at h

/-- **The product twisted by the four-cycle is a special dagger Frobenius algebra** with the unit of ones. -/
theorem conjHostMul_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix
      (Structure.openedMul (coordinateCopy (C := S))ᴴ (fourCycleS C F hadamard)ᴴ (coordinateCopy (C := I))ᴴ)
      (onesCol (S × I)) 1 := by
  rw [onesCol_eq_columnTensor]
  exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ coordinateCopy_specialDaggerFrobenius
    coordinateCopy_specialDaggerFrobenius (fourCycleS_isometry C F hadamard) (fourCycleS_coisometry C F hadamard)
    (fourCycleS_natFine C F hadamard) (fourCycleS_natOuter C F hadamard) (fourCycleS_unitFine C F hadamard)
    (fourCycleS_unitOuter C F hadamard)

/-- **The conjugate chart sends the twisted product to the composition**, the conjugate of
`outerChartL_mul_hostMul`. -/
theorem conjChart_mul_hostMul :
    outerChartL (H.map star) (fineIncidence C) *
        Structure.openedMul (coordinateCopy (C := S))ᴴ (fourCycleS C F hadamard)ᴴ (coordinateCopy (C := I))ᴴ =
      (chartUnitScale I S)⁻¹ • (((1 : Matrix I I ℂ) ⊗ₖ Carrier.leftUnitorMat I) *
        (((1 : Matrix I I ℂ) ⊗ₖ ((Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) ⊗ₖ
          (1 : Matrix I I ℂ))) *
          (((1 : Matrix I I ℂ) ⊗ₖ Carrier.assocMat I I I) * (Carrier.assocMat I I (I × I))ᴴ)) *
        (outerChartL (H.map star) (fineIncidence C) ⊗ₖ outerChartL (H.map star) (fineIncidence C))) := by
  have h := congrArg (Matrix.map · star) (outerChartL_mul_hostMul C F hadamard)
  have hrow : (Carrier.onesRow I).map star = Carrier.onesRow I := by
    ext a b
    simp [Carrier.onesRow]
  simp only [starMap_mul, smul_map_star, kron_map_star, one_map_star, starMap_conjTranspose,
    coordinateCopy_map_star, leftUnitorMat_map_star, assocMat_map_star, hrow,
    outerChartL_map_star _ _ (fineIncidence_real C), hostMul, openedMul_map_star, star_inv₀,
    chartUnitScale_star] at h
  exact h

include hadamard in
/-- **The conjugate chart sends the unit to a multiple of the identity**, the conjugate of
`outerChartL_mul_onesCol`. -/
theorem conjChart_mul_onesCol :
    outerChartL (H.map star) (fineIncidence C) * onesCol (S × I) =
      chartUnitScale I S • (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ) := by
  have h := congrArg (Matrix.map · star) (outerChartL_mul_onesCol C hadamard)
  have hrow : (Carrier.onesRow I).map star = Carrier.onesRow I := by
    ext a b
    simp [Carrier.onesRow]
  simp only [starMap_mul, smul_map_star, starMap_conjTranspose, coordinateCopy_map_star, onesCol_map_star, hrow,
    outerChartL_map_star _ _ (fineIncidence_real C), chartUnitScale_star] at h
  exact h

end FourCycle

namespace OuterOpening

section SupportPair

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

/-- **The blocks of `O_L` through `V_(R,-1)` have trace `|T|`**: they are the transposes of the blocks at grade one. -/
theorem trace_mirrorBlock (hadamard : (core Pr).IsHadamard) {N : ℕ} (hN : 1 ≤ N)
    (laws : ChargedDualLaws (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ)
      charts.left.chargedPassage) N)
    (b x : Fin (Fintype.card (Fin q) / T.card)) :
    (passageBlock (carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ) charts.left.chargedPassage) ((N - 1) * 1)) b x).trace =
      (T.card : ℂ) := by
  rw [passageBlock_mate_of_add hN laws (x := 1) (y := (N - 1) * 1)
    (by rw [Nat.mul_one, Nat.add_sub_cancel' hN, Nat.mod_self]) b x, Matrix.trace_transpose]
  exact MaskedDoubleHadamardForm.trace_transportedBlock charts.leftForm hadamard.transpose x b

/-- **The blocks of `O_L` through `V_(R,-1) ⊗ V_(R,1)` have trace `|T| q`.** -/
theorem trace_mirrorTensor_block (hadamard : (core Pr).IsHadamard) {N : ℕ} (hN : 1 ≤ N)
    (laws : ChargedDualLaws (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ)
      charts.left.chargedPassage) N)
    (b x : Fin (Fintype.card (Fin q) / T.card)) :
    (passageBlock (successiveCarrierPassage
        (carrierPowerPassage (transportCodePassage
          (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ) charts.left.chargedPassage) ((N - 1) * 1))
        (carrierPowerPassage (transportCodePassage
          (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ) charts.left.chargedPassage) ((N - 1) * (N - 1))))
        b x).trace = (T.card : ℂ) * Fintype.card (Fin q) := by
  rw [passageBlock_successiveCarrierPassage, Matrix.trace_sum]
  have hterm : ∀ h : Fin (Fintype.card (Fin q) / T.card),
      (passageBlock (carrierPowerPassage (transportCodePassage
          (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ) charts.left.chargedPassage) ((N - 1) * 1)) h x ⊗ₖ
        passageBlock (carrierPowerPassage (transportCodePassage
          (MaskedDoubleHadamardForm.normalizedSource (core Pr)ᵀ) charts.left.chargedPassage) ((N - 1) * (N - 1)))
          b h).trace = (T.card : ℂ) * T.card := by
    intro h
    rw [Matrix.trace_kronecker, passageBlock_mate_of_add hN laws (x := (N - 1) * 1) (y := (N - 1) * (N - 1))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' hN, Nat.mul_mod_left]) b h, Matrix.trace_transpose,
      trace_mirrorBlock charts hadamard hN laws, trace_mirrorBlock charts hadamard hN laws]
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h' : (T.card : ℂ) * ((Fintype.card (Fin q) / T.card : ℕ) : ℂ) = Fintype.card (Fin q) := by
    rw [← Nat.cast_mul, MaskedDoubleHadamardForm.card_mul_classCount charts.left]
  rw [← h']
  ring

include charts in
/-- **`b = q / h_L`**: `|T| h_L = q` with `h_L = q / |T|` the number of left outer classes. -/
theorem leftSupport_card_mul :
    (T.card : ℂ) * ((Fintype.card (Fin q) / T.card : ℕ) : ℂ) = q := by
  have h := MaskedDoubleHadamardForm.card_mul_classCount charts.left
  rw [Fintype.card_fin] at h ⊢
  exact_mod_cast h


end SupportPair

end OuterOpening

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- The left flat field read on the reference class of the left chart. -/
abbrev fieldRefL (t : pair.leftSupport) : ℂ :=
  M.X.presentation.field.complexEmbedding
    (M.X.fieldL (charts.left.column.symm (charts.left.referenceClass, t)))

/-- The left reference field values have modulus one: `star (fieldRefL t) * fieldRefL t = 1`. -/
theorem fieldRefL_unit (t : pair.leftSupport) : star (M.fieldRefL t) * M.fieldRefL t = 1 := by
  apply M.X.unitL
  apply (charts.left.maskClass _).mp
  rw [Equiv.apply_symm_apply]

/-- The conjugate left field as a column of the left masked carrier. -/
abbrev seedColL : Matrix pair.leftSupport Unit ℂ := Matrix.of fun t _ => star (M.fieldRefL t)

/-- **The seed of the T-form**: the conjugate of the mirror seed. -/
def seedT : Matrix (Fin q) Unit ℂ := M.wR.map star

/-- **The T-form seed lies in the range of the left masked source**: `seedT = a U'_m f̄_L`. -/
theorem seedT_masked : ∃ a : ℂ, M.seedT = a • (charts.left.maskedSource * M.seedColL) := by
  have off : ∀ x, x ∉ pair.leftSupport → star ((core D.presentation *ᵥ M.w₀) x) = 0 := by
    intro x hx
    have z : (core D.presentation *ᵥ M.w₀) x = 0 := by
      by_contra h
      exact hx ((M.w₀_image x).mp h)
    rw [z, star_zero]
  have hs := charts.left.source_mulVec_eq (fun x => star ((core D.presentation *ᵥ M.w₀) x))
    (fun j => M.X.presentation.field.complexEmbedding (M.X.fieldL j)) off M.κL M.κL_ne
    (fun j => by rw [M.fieldL_seed, star_star])
  obtain ⟨ρ, hρr, hwρ⟩ : ∃ ρ : ℂ, star ρ = ρ ∧ M.w = ρ • Matrix.of fun b (_ : Unit) =>
      hadamardClassScale (Fin q) * (core D.presentation *ᵥ M.w₀) b := by
    refine ⟨(((Real.sqrt (∑ b, Complex.normSq ((Matrix.of fun b (_ : Unit) =>
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b) b ())))⁻¹ : ℝ) : ℂ),
      by rw [Complex.star_def, Complex.conj_ofReal], ?_⟩
    rw [M.w_eq, normalizedColumn]
    congr 1
    ext b u
    rw [Matrix.of_apply, Matrix.of_apply, MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have e1 : M.seedT = (hadamardClassScale (Fin q) * ρ) • Matrix.of fun i (_ : Unit) =>
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ *ᵥ
        fun x => star ((core D.presentation *ᵥ M.w₀) x)) i := by
    unfold seedT wR
    rw [hwρ]
    generalize core D.presentation *ᵥ M.w₀ = y
    ext i x
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, MaskedDoubleHadamardForm.normalizedSource, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, star_mul', star_sum, star_star, hρr, hadamardClassScale_adjoint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  refine ⟨hadamardClassScale (Fin q) * ρ * (star M.κL)⁻¹, ?_⟩
  rw [e1, mul_smul (hadamardClassScale (Fin q) * ρ)]
  congr 1
  ext b u
  rw [Matrix.of_apply, hs]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]

/-- **The host vector of the T-form seed**: `t^T = G^T* (seedT ⊗ conj seedT)` in `D_R ⊗ A_L`. -/
def seedHostT : Matrix (pair.leftSupport × Fin q) Unit ℂ :=
  (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
    ((M.seedT ⊗ₖ M.seedT.map star) * (Carrier.rightUnitorMat Unit)ᴴ)

/-- The T-form seed and its conjugate in the coordinates of the left masked source. -/
theorem seedT_kron_masked :
    ∃ μ : ℂ, M.seedT ⊗ₖ M.seedT.map star = μ • ((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star) *
      (M.seedColL ⊗ₖ M.seedColL.map star)) := by
  obtain ⟨a, ha⟩ := M.seedT_masked
  refine ⟨a * star a, ?_⟩
  have hb : M.seedT.map star = star a • (charts.left.maskedSource.map star * M.seedColL.map star) := by
    rw [ha, ← conjMap_mul]
    ext i u
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [hb, ha, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul]

/-- **The T-form chart carries the seed host vector to the seed**: `G^T t^T = seedT ⊗ conj seedT`. -/
theorem chart_seedHostT :
    outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) * M.seedHostT =
      (M.seedT ⊗ₖ M.seedT.map star) * (Carrier.rightUnitorMat Unit)ᴴ := by
  obtain ⟨μ, hμ⟩ := M.seedT_kron_masked
  have hU := charts.left.maskedSource_isometry M.hadamard.transpose
  have hA : (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
      (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
      conjMap_isometry _ hU, Matrix.one_kronecker_one]
  have hK := M.X.transpose.hostChart_coisometry charts.left charts.leftForm
  simp only at hK
  have hiso : (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
      outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) = 1 :=
    outerChartL_isometry M.hadamard.transpose (fineIncidence_isometry charts.left)
  have hr := chart_range_of_coisometry _ _ hiso hA hK
  unfold seedHostT
  rw [← Matrix.mul_assoc, hμ, Matrix.smul_mul, Matrix.mul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) *
      (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
      (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star *
        M.seedColL ⊗ₖ M.seedColL.map star * (Carrier.rightUnitorMat Unit)ᴴ) =
      outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) *
        ((outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
          (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)) *
        (M.seedColL ⊗ₖ M.seedColL.map star) * (Carrier.rightUnitorMat Unit)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, hr]

/-- **The left corner passage passes the conjugate left field literally**: `c~ (1 ⊗ f̄_L) = (f̄_L ⊗ 1) ·swap`. -/
theorem cornerPassage_seedColL :
    charts.leftForm.chargedFineCrossing (star M.fieldRefL) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.seedColL) =
      (M.seedColL ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        ((Carrier.leftUnitorMat pair.leftSupport)ᴴ * Carrier.rightUnitorMat pair.leftSupport) := by
  have unit' : ∀ t, star ((star M.fieldRefL) t) * (star M.fieldRefL) t = 1 := by
    intro t
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]
    exact M.fieldRefL_unit t
  have hfix := (charts.leftForm.chargedFineCrossing_units (star M.fieldRefL) unit').1
  ext ⟨y, d'⟩ ⟨d, u⟩
  cases u
  have h := congrFun (hfix d' d) y
  simp only [passageBlock, Matrix.mulVec, dotProduct, Pi.star_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
    Carrier.leftUnitorMat, Carrier.rightUnitorMat, Fintype.univ_punit, Finset.sum_singleton]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_ite, mul_one, mul_zero, star_one, star_zero, apply_ite (star : ℂ → ℂ)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h]
  split_ifs <;> rfl

/-- **The T-form seed host vector is a multiple of the corner curry at the conjugate left field.** -/
theorem seedHostT_eq_curry : ∃ μ : ℂ, M.seedHostT =
    μ • (((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
      outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL *
        M.seedColL) := by
  obtain ⟨μ, hμ⟩ := M.seedT_kron_masked
  refine ⟨μ, ?_⟩
  have hcol : M.seedColL.map star = Matrix.of fun (b : pair.leftSupport) (_ : Unit) => M.fieldRefL b := by
    ext b u
    simp [Matrix.map_apply]
  unfold seedHostT
  rw [Matrix.mul_assoc _ (seedColumns M.fieldRefL), seedColumns_mul_col, ← hcol, conjTranspose_mul,
    conjTranspose_conjTranspose, hμ, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- **The T-form S-host matrix passes the T-form seed host vector literally** (Lemma 15.16: the construction
(a)-(e) on the transposed palette). -/
theorem seedHostT_keep :
    Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          fourCycleS charts.left charts.leftForm M.hadamard.transpose) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
        ((M.family.exchange true true).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.seedHostT) =
      (M.seedHostT ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        ((Carrier.leftUnitorMat pair.leftSupport)ᴴ * Carrier.rightUnitorMat pair.leftSupport) := by
  obtain ⟨μ, hμ⟩ := M.seedHostT_eq_curry
  have hk : Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        fourCycleS charts.left charts.leftForm M.hadamard.transpose) *
      (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
      (restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ)) *
      Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        (((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL)) =
      ((((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL) ⊗ₖ
        (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        charts.leftForm.chargedFineCrossing (star M.fieldRefL) :=
    M.X.transpose.hostCorner_keep_assoc charts.left charts.leftForm
  have hc := M.cornerPassage_seedColL
  rw [M.family_RR, hμ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.smul_mul]
  congr 1
  rw [show (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
      ((((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
        outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL) *
        M.seedColL) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        (((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL)) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.seedColL) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hk, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **The host vector of the mirror seed**: `t' = G'^* (wR ⊗ w̄R)` in `D_R ⊗ A_L`. -/
def seedHostR : Matrix (pair.leftSupport × Fin q) Unit ℂ :=
  (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left))ᴴ *
    ((M.wR ⊗ₖ M.wR.map star) * (Carrier.rightUnitorMat Unit)ᴴ)

/-- The conjugate seed matrix is the mirror seed. -/
theorem seedT_map_star : M.seedT.map star = M.wR := by
  unfold seedT
  ext i u
  simp

/-- The mirror seed host vector is the conjugate of the T-form one. -/
theorem seedHostT_map_star : M.seedHostT.map star = M.seedHostR := by
  unfold seedHostT seedHostR
  rw [starMap_mul, starMap_conjTranspose, outerChartL_map_star _ _ (fineIncidence_real charts.left), starMap_mul,
    kron_map_star, starMap_conjTranspose, rightUnitorMat_map_star, seedT_map_star]
  rfl

/-- **The conjugate chart carries the mirror seed host vector to the mirror seed**: `G' t' = wR ⊗ w̄R`. -/
theorem chart_seedHostR :
    outerChartL (core D.presentation)ᴴ (fineIncidence charts.left) * M.seedHostR =
      (M.wR ⊗ₖ M.wR.map star) * (Carrier.rightUnitorMat Unit)ᴴ := by
  have h := congrArg (Matrix.map · star) M.chart_seedHostT
  simp only [starMap_mul, kron_map_star, starMap_conjTranspose, rightUnitorMat_map_star,
    outerChartL_map_star _ _ (fineIncidence_real charts.left), seedT_map_star] at h
  rw [seedHostT_map_star] at h
  exact h

/-- **The mirror S-host matrix passes the mirror seed host vector literally** (Lemma 15.16), the
conjugate of `seedHostT_keep`. -/
theorem seedHostR_keep :
    Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          transitS charts.left charts.leftForm M.hadamard.transpose) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
        ((M.family.exchange true true).exchange.map star ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.seedHostR) =
      (M.seedHostR ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        ((Carrier.leftUnitorMat pair.leftSupport)ᴴ * Carrier.rightUnitorMat pair.leftSupport) := by
  have h := congrArg (Matrix.map · star) M.seedHostT_keep
  simp only [starMap_mul, kron_map_star, one_map_star, assocMat_map_star, starMap_conjTranspose,
    leftUnitorMat_map_star, rightUnitorMat_map_star, fourCycleS_map_star] at h
  rw [seedHostT_map_star] at h
  exact h

/-- **The bra `w̄R` of the mirror seed is natural for the outer codes.** -/
theorem seedBraR_hom : Carrier.Hom (Carrier.unitC _) M.Rv (M.wR.map star) := by
  have h := (M.cupR_hom.comp ((OuterOpening.hom_unitC_of_literal M.R1 M.wR_literal).adjoint.kron
    (Carrier.Hom.id M.Rv))).comp (Carrier.hom_unitor M.Rv)
  rwa [leftUnitor_bra_cup] at h

/-- The right host seed is a carrier map. -/
theorem seedHostR_hom : Carrier.Hom (Carrier.unitC _) (M.DR.tensor M.AL) M.seedHostR :=
  hostCurry_hom (OuterOpening.hom_unitC_of_literal M.R1 M.wR_literal) M.seedBraR_hom M.chartR_hom

/-- **`O_R` passes `D_R` literally at its copied point** (Lemma 15.16): the blocks of the passage of `O_R` through `D_R`
at the copied point are `[x' = x] 1`. -/
theorem DR_rightBlock (x' : (outerCodeFamily _ _ M.hL M.hR).X true) :
    passageBlock (M.DR.pass true) x' charts.right.referenceClass =
      if x' = charts.right.referenceClass then 1 else 0 := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  have hb : passageBlock (carrierPowerPassage charts.right.chargedPassage 0) x'
      charts.right.referenceClass = if x' = charts.right.referenceClass then 1 else 0 := by
    rw [charts.right.carrierPowerPassage_zero_eq_neutral']
    exact (entR.transparent x').trans (by split_ifs <;> first | rfl | contradiction)
  rw [M.DR_true]
  show (fineIncidence charts.left)ᴴ * passageBlock (carrierPowerPassage charts.right.chargedPassage 0) x'
    charts.right.referenceClass * fineIncidence charts.left = _
  rw [hb]
  split_ifs
  · rw [Matrix.mul_one, fineIncidence_isometry]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **`O_R` passes `A_R` literally at its copied point** (Theorem 15.11). -/
theorem AR_rightBlock (x' : (outerCodeFamily _ _ M.hL M.hR).X true) :
    passageBlock (M.AR.pass true) x' charts.right.referenceClass =
      if x' = charts.right.referenceClass then 1 else 0 := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  rw [M.AR_true, charts.right.carrierPowerPassage_zero_eq_neutral']
  exact (entR.transparent x').trans (by split_ifs <;> first | rfl | contradiction)

include M in
/-- **The scale of the mirror chart unit is nonzero**: `b^(1/2) = |T|^(1/2)`. -/
theorem shoreScaleR_ne : chartUnitScale (Fin q) pair.leftSupport ≠ 0 := by
  rw [chartUnitScale_eq charts.left]
  have : (0 : ℝ) < pair.leftSupport.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

include M in
/-- **`c̄ c = b = |T|`** for the scale `c = |T|^(1/2)` of the mirror chart unit. -/
theorem shoreScaleR_normSq :
    star (chartUnitScale (Fin q) pair.leftSupport) * chartUnitScale (Fin q) pair.leftSupport =
      (pair.leftSupport.card : ℂ) := by
  rw [chartUnitScale_eq charts.left, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **The diagonal of the blocks of `O_L` through `V_(R,-1)` at its copied point is `h_L⁻¹`** (Section 15): they
are the transposes of the blocks at grade one. -/
theorem leftPosition_diag :
    ∀ b y, passageBlock (M.R1.pass false) b charts.left.referenceClass y y =
      ((Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) : ℕ) : ℂ)⁻¹ := by
  intro b y
  have pos := C.entryPositive
  have h := passageBlock_mate_of_add pos (pair.outerChargedPassage_dualLaws C finite charts).2.2.2
    (x := 1) (y := (period - 1) * 1) (by rw [Nat.mul_one, Nat.add_sub_cancel' pos, Nat.mod_self])
    b charts.left.referenceClass
  rw [M.R1_false]
  refine (congrFun (congrFun h y) y).trans ?_
  rw [transpose_apply]
  exact (MaskedDoubleHadamardForm.transportedBlock_diag charts.leftForm M.hadamard.transpose
    charts.left.referenceClass b y).trans (charts.left.support_inv_eq ⟨charts.left.anchor.val, charts.left.anchor.2⟩)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
