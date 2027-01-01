module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSide

/-!
# The left shore as side data (Lemma 15.16)

Lemma 15.16, at the matrices `M : ShoreMatrices` of the left shore:
the copied point of `O_R`, `D_L`, `A_R`, `V = V_(L,1)`, `Vᵛ`, `N = F(A_L)`, the S-host `R_L`, `S`, `T^*` with the
chart `G_L`, and the seed `w = U w₀ / |U w₀|` of `V`.

* `ShoreMatrices.seed_masked`, …, `ShoreMatrices.seedHost_keep`: the seed lies in the range of the masked source,
  its host vector `t = G_L^*(w ⊗ w̄)` is natural with `G_L t = w ⊗ w̄`, and the S-host matrix passes `t` literally
  (Lemma 15.16: `t` is a multiple of the curry of the corner at the conjugate field);
* `ShoreMatrices.DL_leftBlock`, `ShoreMatrices.AL_leftBlock`: `O_L` passes `D_L` and `A_L` literally at its point;
* `ShoreMatrices.leftSide`: **the left shore** as side data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder Classical

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The field of the right mask read on the reference class: `f(s) = κ w̄₀(s)` (Lemma 15.16). -/
abbrev fieldRef (s : pair.rightSupport) : ℂ :=
  M.X.presentation.field.complexEmbedding
    (M.X.fieldR (charts.right.column.symm (charts.right.referenceClass, s)))

/-- The reference field values are unimodular. -/
theorem fieldRef_unit (s : pair.rightSupport) : star (M.fieldRef s) * M.fieldRef s = 1 := by
  apply M.X.unitR
  apply (charts.right.maskClass _).mp
  rw [Equiv.apply_symm_apply]

/-- The conjugate field as a column of the masked carrier: the seed in masked coordinates. -/
abbrev seedCol : Matrix pair.rightSupport Unit ℂ := Matrix.of fun s _ => star (M.fieldRef s)

/-- **The seed lies in the range of the masked source** (Lemma 15.16): `w = a U_m f̄`. -/
theorem seed_masked : ∃ a : ℂ, M.w = a • (charts.right.maskedSource * M.seedCol) := by
  have off : ∀ x, x ∉ pair.rightSupport → M.w₀ x = 0 := by
    intro x hx
    by_contra h
    exact hx ((M.w₀_support x).mp h)
  have hs := charts.right.source_mulVec_eq M.w₀
    (fun j => M.X.presentation.field.complexEmbedding (M.X.fieldR j)) off M.κ M.κ_ne M.field
  refine ⟨(((Real.sqrt (∑ b, Complex.normSq ((Matrix.of fun b (_ : Unit) =>
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b) b ())))⁻¹ : ℝ) : ℂ) *
      (star M.κ)⁻¹, ?_⟩
  rw [M.w_eq, normalizedColumn, mul_smul]
  congr 1
  ext b u
  rw [Matrix.of_apply, hs]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]

/-- **The bra `w̄` of the seed is natural for the outer codes.** -/
theorem seedBra_hom : Carrier.Hom (Carrier.unitC _) M.Lv (M.w.map star) := by
  have h := (M.cup_hom.comp ((OuterOpening.hom_unitC_of_literal M.L1 M.w_literal).adjoint.kron
    (Carrier.Hom.id M.Lv))).comp (Carrier.hom_unitor M.Lv)
  rwa [leftUnitor_bra_cup] at h

/-- **The host vector of the seed**: `t = G_L^* (w ⊗ w̄)` in `D_L ⊗ A_R`. -/
abbrev seedHost : Matrix (pair.rightSupport × Fin q) Unit ℂ :=
  (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
    ((M.w ⊗ₖ M.w.map star) * (Carrier.rightUnitorMat Unit)ᴴ)

/-- The seed of the S-host is a map of carriers from the unit to `D_L ⊗ A_R`. -/
theorem seedHost_hom : Carrier.Hom (Carrier.unitC _) (M.DL.tensor M.AR) M.seedHost :=
  hostCurry_hom (OuterOpening.hom_unitC_of_literal M.L1 M.w_literal) M.seedBra_hom M.chart_hom

/-- The seed and its bra in the coordinates of the masked source. -/
theorem seed_kron_masked :
    ∃ μ : ℂ, M.w ⊗ₖ M.w.map star = μ • ((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star) *
      (M.seedCol ⊗ₖ M.seedCol.map star)) := by
  obtain ⟨a, ha⟩ := M.seed_masked
  refine ⟨a * star a, ?_⟩
  have hb : M.w.map star = star a • (charts.right.maskedSource.map star * M.seedCol.map star) := by
    rw [ha, ← conjMap_mul]
    ext i u
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [hb, ha, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul]

/-- **The chart carries the seed host vector to the seed**: `G_L t = w ⊗ w̄` (Lemma 15.16; `End(U Y)`
lies in the range of the chart, `K K^* = 1`). -/
theorem chart_seedHost :
    outerChartL (core D.presentation) (fineIncidence charts.right) * M.seedHost =
      (M.w ⊗ₖ M.w.map star) * (Carrier.rightUnitorMat Unit)ᴴ := by
  obtain ⟨μ, hμ⟩ := M.seed_kron_masked
  have hU := charts.right.maskedSource_isometry M.hadamard
  have hA : (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
      (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
      conjMap_isometry _ hU, Matrix.one_kronecker_one]
  have hK := M.X.hostChart_coisometry charts.right charts.rightForm
  simp only at hK
  have hr := chart_range_of_coisometry _ _ M.chart_iso hA hK
  rw [← Matrix.mul_assoc, hμ, Matrix.smul_mul, Matrix.mul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : outerChartL (core D.presentation) (fineIncidence charts.right) *
      (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
      (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star *
        M.seedCol ⊗ₖ M.seedCol.map star * (Carrier.rightUnitorMat Unit)ᴴ) =
      outerChartL (core D.presentation) (fineIncidence charts.right) *
        ((outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
          (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)) *
        (M.seedCol ⊗ₖ M.seedCol.map star) * (Carrier.rightUnitorMat Unit)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, hr]

/-- **The corner passage passes the conjugate field literally** (Lemma 15.16, read on `c~`):
`c~ (1 ⊗ f̄) = (f̄ ⊗ 1) ·swap`. -/
theorem cornerPassage_seedCol :
    charts.rightForm.chargedFineCrossing (star M.fieldRef) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ M.seedCol) =
      (M.seedCol ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        ((Carrier.leftUnitorMat pair.rightSupport)ᴴ * Carrier.rightUnitorMat pair.rightSupport) := by
  have unit' : ∀ s, star ((star M.fieldRef) s) * (star M.fieldRef) s = 1 := by
    intro s
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]
    exact M.fieldRef_unit s
  have hfix := (charts.rightForm.chargedFineCrossing_units (star M.fieldRef) unit').1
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

/-- **The seed host vector is a multiple of the corner curry at the conjugate field**:
`t = μ K^* T_f f̄`, `K = (U_m ⊗ Ū_m)^* G_L`. -/
theorem seedHost_eq_curry : ∃ μ : ℂ, M.seedHost =
    μ • (((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
      outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ * seedColumns M.fieldRef *
        M.seedCol) := by
  obtain ⟨μ, hμ⟩ := M.seed_kron_masked
  refine ⟨μ, ?_⟩
  have hcol : M.seedCol.map star = Matrix.of fun (b : pair.rightSupport) (_ : Unit) => M.fieldRef b := by
    ext b u
    simp [Matrix.map_apply]
  unfold seedHost
  rw [Matrix.mul_assoc _ (seedColumns M.fieldRef), seedColumns_mul_col, ← hcol, conjTranspose_mul,
    conjTranspose_conjTranspose, hμ, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- **The S-host matrix passes the seed host vector literally** (Lemma 15.16):
`a (1 ⊗ S) a^* (R_L ⊗ 1) a (1 ⊗ t) = (t ⊗ 1) ·swap`: the curry of the corner at `f̄`, on which the
S-host acts as the corner passage `c~`, which passes `f̄` literally. -/
theorem seedHost_keep :
    Carrier.assocMat pair.rightSupport (Fin q) pair.rightSupport *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
          fourCycleS charts.right charts.rightForm M.hadamard) *
        (Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q))ᴴ *
        ((M.family.exchange false false).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ M.seedHost) =
      (M.seedHost ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        ((Carrier.leftUnitorMat pair.rightSupport)ᴴ * Carrier.rightUnitorMat pair.rightSupport) := by
  obtain ⟨μ, hμ⟩ := M.seedHost_eq_curry
  have hk := M.X.hostCorner_keep_assoc charts.right charts.rightForm
  simp only at hk
  have hc := M.cornerPassage_seedCol
  rw [M.family_RL, hμ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.smul_mul]
  congr 1
  rw [show (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
      ((((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
        outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ * seedColumns M.fieldRef) *
        M.seedCol) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
        (((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ * seedColumns M.fieldRef)) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ M.seedCol) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hk, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **`O_L` passes `D_L` literally at its copied point** (Lemma 15.16): the blocks of the passage of `O_L`
through `D_L` at the copied point are `[x' = x] 1`. -/
theorem DL_leftBlock (x' : (outerCodeFamily _ _ M.hL M.hR).X false) :
    passageBlock (M.DL.pass false) x' charts.left.referenceClass =
      if x' = charts.left.referenceClass then 1 else 0 := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  have hb : passageBlock (carrierPowerPassage charts.left.chargedPassage ((period - 1) * 0)) x'
      charts.left.referenceClass = if x' = charts.left.referenceClass then 1 else 0 := by
    rw [mul_zero, charts.left.carrierPowerPassage_zero_eq_neutral']
    exact (entL.transparent x').trans (by split_ifs <;> first | rfl | contradiction)
  rw [M.DL_false]
  show (fineIncidence charts.right)ᴴ * passageBlock (carrierPowerPassage charts.left.chargedPassage
    ((period - 1) * 0)) x' charts.left.referenceClass * fineIncidence charts.right = _
  rw [hb]
  split_ifs
  · rw [Matrix.mul_one, fineIncidence_isometry]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **`O_L` passes `A_L` literally at its copied point** (Theorem 15.11). -/
theorem AL_leftBlock (x' : (outerCodeFamily _ _ M.hL M.hR).X false) :
    passageBlock (M.AL.pass false) x' charts.left.referenceClass =
      if x' = charts.left.referenceClass then 1 else 0 := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  rw [M.AL_false, mul_zero, charts.left.carrierPowerPassage_zero_eq_neutral']
  exact (entL.transparent x').trans (by split_ifs <;> first | rfl | contradiction)

include M in
/-- **The scale of the chart unit is nonzero**: `c = |S|^(1/2)`. -/
theorem shoreScale_ne : chartUnitScale (Fin q) pair.rightSupport ≠ 0 := by
  rw [chartUnitScale_eq charts.right]
  have : (0 : ℝ) < pair.rightSupport.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

include M in
/-- **`c̄ c = a = |S|`** for the scale `c = |S|^(1/2)` of the chart unit. -/
theorem shoreScale_normSq :
    star (chartUnitScale (Fin q) pair.rightSupport) * chartUnitScale (Fin q) pair.rightSupport =
      (pair.rightSupport.card : ℂ) := by
  rw [chartUnitScale_eq charts.right, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **The left shore** (Lemma 15.16) as side data: the point of `O_R`, the fine carrier `D_L`, the host factor
`A_R`, the wire `V`, its dual and `N = F(A_L)`, the S-host `R_L`, `S`, `T^*` with the chart `G_L`, and the seed. -/
abbrev leftSide : M.Side where
  flips := M.flips_pt
  s := true
  S := pair.rightSupport
  classes := ⟨charts.right.referenceClass⟩
  card_mul := OuterOpening.rightSupport_card_mul charts
  D := M.DL
  A := M.AR
  W := M.L1
  Wv := M.Lv
  N := M.AL
  D_magic := M.DL_magic
  D_rowUnit := M.DL_rowUnit
  A_magic := M.AR_magic
  A_rowUnit := M.AR_rowUnit
  N_magic := M.AL_magic
  N_rowUnit := M.AL_rowUnit
  D_lit a b := by
    rw [M.DL_true]
    exact coordinateCodeExchange_block a b
  D_opp y := (M.DL_leftBlock y).trans
    (by rw [show M.pt (!true) = charts.left.referenceClass from rfl]; split_ifs <;> rfl)
  N_opp y := (M.AL_leftBlock y).trans
    (by rw [show M.pt (!true) = charts.left.referenceClass from rfl]; split_ifs <;> rfl)
  r := (M.family.exchange false false).exchange
  sm := fourCycleS charts.right charts.rightForm M.hadamard
  u := (transitS charts.right charts.rightForm M.hadamard)ᴴ
  r_hom := M.RL_hom
  s_hom := M.fourCycle_hom
  u_hom := M.transit_hom.adjoint
  laws := M.shostLaws
  hostMul_hom := M.hostMul_hom
  host_sdf := hostMul_specialDaggerFrobenius charts.right charts.rightForm M.hadamard
  host_rowUnit := M.host_rowUnit
  host_point y := (M.host_point y).trans
    (by rw [show M.pt true = charts.right.referenceClass from rfl]; split_ifs <;> rfl)
  g := outerChartL (core D.presentation) (fineIncidence charts.right)
  chart_hom := M.chart_hom
  chart_iso := M.chart_iso
  chart_mul := outerChartL_mul_hostMul charts.right charts.rightForm M.hadamard
  chart_unit := outerChartL_mul_onesCol charts.right M.hadamard
  scale_ne := M.shoreScale_ne
  scale_normSq := M.shoreScale_normSq
  cap_hom := M.cap_hom
  cup_hom := M.cup_hom
  trace_W b := by
    rw [M.L1_true]
    exact MaskedDoubleHadamardForm.trace_transportedBlock charts.rightForm M.hadamard b _
  trace_E b := by
    have h : (passageBlock ((M.L1.tensor M.Lv).pass true) b charts.right.referenceClass).trace =
        (pair.rightSupport.card : ℂ) * Fintype.card (Fin q) := by
      rw [CodeFamily.Carrier.tensor_pass, M.L1_true, M.Lv_true]
      exact charts.rightForm.trace_tensorMate_block M.hadamard C.entryPositive
        (pair.outerChargedPassage_dualLaws C finite charts).2.2.1 b _
    exact h.trans (by simp [Fintype.card_prod, Fintype.card_coe])
  diag_W := OuterOpening.rightPosition_diag charts M.hadamard M.L1 M.L1_true
  diag_N b y := by
    rw [M.AL_true]
    exact (congrArg star (MaskedDoubleHadamardForm.neutralBlock_diag charts.rightForm M.hadamard
      charts.right.referenceClass b y)).trans (by simp)
  rightAct_hom := M.rightAct_hom
  leftAct_hom := M.leftAct_hom
  w := M.w
  w_literal := M.w_literal
  w_norm := M.w_norm
  t := M.seedHost
  t_hom := M.seedHost_hom
  chart_t := M.chart_seedHost
  t_keep := M.seedHost_keep

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
