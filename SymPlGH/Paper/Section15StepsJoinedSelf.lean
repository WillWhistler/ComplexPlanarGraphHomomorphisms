module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-passage of the right fine wire is natural for the coarse classes (Lemma 15.25)

The fine family of the shore matrices carries at the right fine wire the self-passage `R_R` of the
second form at the left flat field `H w₀` (Lemma 15.25: "the passage of `F_R` through itself is
obtained in the same way from the second form, the vector `H w`"). It is natural for both coarse
classes on `D_R ⊗ D_R`, as its conjugate is (`ShoreMatrices.RR_hom`): by the cable formula of the second
form, `R_R` is the compression of the cable of `c = (D ⊗ 1) S (1 ⊗ D^*)`, with `D` the diagonal of
the flat field, which `V` passes literally, and `S` the four-cycle of the second form, through the
chart `(H ⊗ H̄) G (1 ⊗ v)` with `G : D_R ⊗ A_L → V_(R,-1) ⊗ V_(R,1)`; every factor is natural.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **`R_R` is natural for both coarse classes** on `D_R ⊗ D_R` (Lemma 15.25). -/
theorem RR_hom_plain :
    Carrier.Hom (M.DR.tensor M.DR) (M.DR.tensor M.DR) (M.family.exchange true true).exchange := by
  have pos := C.entryPositive
  obtain ⟨a₀, -⟩ := pair.right.rightSupport_nonempty
  have : Nonempty (Fin q) := ⟨a₀⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨lawsPR, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  -- `V` and `Vᵛ` are mates
  have mateL1 : ∀ s a b, passageBlock (M.L1.pass s) a b = (passageBlock (M.Lv.pass s) b a)ᵀ := by
    intro s a b
    cases s
    · rw [M.L1_false, M.Lv_false]
      exact passageBlock_mate_of_add pos lawsQL (x := (period - 1) * (period - 1)) (y := (period - 1) * 1)
        (by rw [← Nat.mul_add, Nat.sub_add_cancel pos, Nat.mul_mod_left]) a b
    · rw [M.L1_true, M.Lv_true]
      exact passageBlock_mate_of_add pos lawsPL (x := period - 1) (y := 1)
        (by rw [Nat.sub_add_cancel pos, Nat.mod_self]) a b
  have mateLv : ∀ s a b, passageBlock (M.Lv.pass s) a b = (passageBlock (M.L1.pass s) b a)ᵀ := by
    intro s a b
    rw [mateL1 s b a, transpose_transpose]
  -- the left flat field is passed literally by `V`
  have hS : ∀ a, a ∉ pair.rightSupport → M.w₀ a = 0 := fun a ha => by
    by_contra h
    exact ha ((M.w₀_support a).1 h)
  have hT : ∀ b, b ∉ pair.leftSupport →
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b = 0 := fun b hb => by
    have z : (core D.presentation *ᵥ M.w₀) b = 0 := by
      by_contra h
      exact hb ((M.w₀_image b).1 h)
    rw [MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec, Pi.smul_apply, z, smul_zero]
  have litu : Carrier.Literal M.L1 (Matrix.of fun b (_ : Unit) =>
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b) :=
    pair.leftCarrier_transparent_of_cyclic C finite charts M.w₀ hS hT M.hL M.hR M.L1 M.L1_true M.L1_false
  have hu : ∀ i, (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) i =
      hadamardClassScale (Fin q) * (core D.presentation *ᵥ M.w₀) i := fun i => by
    rw [MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  let w : Fin q → ℂ := fun i => M.X.presentation.field.complexEmbedding (M.X.fieldL i)
  have litw : Carrier.Literal M.L1 (Matrix.of fun i (_ : Unit) => w i) := by
    have e : (Matrix.of fun i (_ : Unit) => w i) =
        (M.κL * (hadamardClassScale (Fin q))⁻¹) • (Matrix.of fun b (_ : Unit) =>
          (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b) := by
      ext i x
      simp only [w, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hu, M.fieldL_seed]
      rw [mul_assoc, inv_mul_cancel_left₀ (hadamardClassScale_ne_zero' (Fin q))]
    rw [e]
    exact litu.smul _
  have hDw : Carrier.Hom M.AL M.L1 (diagonal w) := Carrier.hom_diagonal M.leftAct_hom litw
  have hc : Carrier.Hom (M.DR.tensor M.L1) (M.L1.tensor M.DR)
      (transportCodePassage (diagonal w) (fourCycleS charts.left charts.leftForm M.hadamard.transpose)) := by
    rw [transportCodePassage, Matrix.mul_assoc]
    exact (((Carrier.Hom.id M.DR).kron hDw.adjoint).comp M.transitR_hom).comp (hDw.kron (Carrier.Hom.id M.DR))
  -- `D_R` is self-mate, so the genuine mate of `c` and the cable are natural
  have fineT : (fineIncidence charts.left)ᴴ = (fineIncidence charts.left)ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    exact congrFun (congrFun (fineIncidence_real charts.left) j) i
  have fineTT : ((fineIncidence charts.left)ᴴ)ᵀ = fineIncidence charts.left := by
    rw [fineT, transpose_transpose]
  have keyF : ∀ a b, passageBlock (Carrier.restrictPass (carrierPowerPassage charts.right.chargedPassage 0)
      (fineIncidence charts.left)) a b = (passageBlock (Carrier.restrictPass
        (carrierPowerPassage charts.right.chargedPassage 0) (fineIncidence charts.left)) b a)ᵀ := by
    intro a b
    rw [Carrier.passageBlock_restrictPass, Carrier.passageBlock_restrictPass,
      passageBlock_mate_of_add pos lawsPR (x := 0) (y := 0) (by simp) a b, transpose_mul, transpose_mul, fineTT,
      ← fineT, Matrix.mul_assoc]
  have keyT : ∀ a b, passageBlock (coordinateCodeExchange
      (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (X := pair.leftSupport)) a b =
      (passageBlock (coordinateCodeExchange
        (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (X := pair.leftSupport)) b a)ᵀ := by
    intro a b
    rw [coordinateCodeExchange_block, coordinateCodeExchange_block]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  have self : ∀ s a b, passageBlock (M.DR.pass s) a b = (passageBlock (M.DR.pass s) b a)ᵀ := by
    intro s a b
    cases s
    · rw [M.DR_false]
      exact keyT a b
    · rw [M.DR_true]
      exact keyF a b
  have hT' := Carrier.Hom.successive hc (Carrier.Hom.mate self mateLv hc)
  -- the composite chart `D_R → V ⊗ Vᵛ`
  let v : Fin q → ℂ := fun i => star (w i) * w i
  have hv : Carrier.Hom (Carrier.unitC _) M.AL (Matrix.of fun i (_ : Unit) => v i) := by
    have h := ((Carrier.hom_state_iff M.L1 _).mpr litw).comp hDw.adjoint
    have e : (diagonal w)ᴴ * (Matrix.of fun i (_ : Unit) => w i) =
        Matrix.of fun i (_ : Unit) => v i := by
      ext i u
      simp [v, diagonal_conjTranspose]
    rwa [e] at h
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℂ, κ = hadamardClassScale (Fin q) * Fintype.card (Fin q) *
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) *
        Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) * Fintype.card pair.leftSupport :=
    ⟨_, rfl⟩
  have hκ : κ ≠ 0 := by
    rw [hκdef]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hadamardClassScale_ne_zero' _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (mul_ne_zero (hadamardClassScale_ne_zero' _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hj := ((((Carrier.hom_rightUnitor M.DR).adjoint.comp ((Carrier.Hom.id M.DR).kron hv)).comp
    M.chartR_hom).comp (M.srcR1_hom.kron M.srcRv_hom)).smul κ⁻¹
  have hR := (((Carrier.Hom.id M.DR).kron hj).comp hT').comp (hj.adjoint.kron (Carrier.Hom.id M.DR))
  -- the cable formula of the second form
  have off : ∀ i, (charts.left.column i).1 ≠ charts.left.referenceClass → w i = 0 := by
    intro i h
    have hi : i ∉ pair.leftSupport := fun m => h ((charts.left.maskClass i).2 m)
    simp [w, M.X.offL i hi]
  have unit : ∀ s, v (charts.left.column.symm (charts.left.referenceClass, s)) = 1 := by
    intro s
    exact M.X.unitL _ ((charts.left.maskClass _).1 (by simp))
  have hH1 : ((core D.presentation)ᵀ)ᵀ = core D.presentation := transpose_transpose _
  have hH2 : ((core D.presentation)ᵀ)ᴴ = (core D.presentation).map star := by
    ext i j
    simp
  have hH3 : ((core D.presentation)ᵀ).map star = (core D.presentation)ᴴ := by
    ext i j
    simp
  rw [M.family_RR, fineSelfPassage_eq_cable charts.left charts.leftForm M.hadamard.transpose w off v unit κ hκ hκdef]
  rw [hH1, hH2, hH3, restrictProbePassage_eq_mul, Matrix.mul_assoc]
  exact hR

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
