module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.FineTransposePalette
public import SymPlGH.Evaluation.Odd.Fine.SHostLawsStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-passage and the S-host laws of the mirror shore (Lemma 15.16)

Lemma 15.16.

The fine family carries at the right fine strand the library self-passage of the T-form at the left flat field
(`ShoreMatrices.family_RR`); the self-passage `R_R` of the text, for the core `H^*`, is its entrywise conjugate. On the
mirror wire `F(V_(R,-1))` the S-host is the conjugate of the S-host of the T-form:

* `ShoreMatrices.shostLawsR`: the matrix laws of the S-host for `R_R`, the T-form transit `S'` (the four-cycle of
  `H^*`) and `T'^*`: the conjugates (`SHostMatrixLaws.map_star`) of the laws of the T-form, whose braid is that of
  `R_L` on the transposed palette (`SupportFinePalette.braid_right`);
* `ShoreMatrices.RR_hom`: `R_R` is natural for both outer codes on `D_R ⊗ D_R`. By the conjugate of the cable formula
  of the T-form (`fineSelfPassage_eq_cable`), `R_R` is the compression of the cable of `c = (D ⊗ I) S' (I ⊗ D^*)`
  through `(conj H ⊗ H) G (I ⊗ v)`, with `D` the diagonal of the conjugate left flat field, which `Vᵛ` passes
  literally (it is a multiple of the conjugate of the seed `H w₀` of `V`, and `Vᵛ` is the mate of `V`:
  `Carrier.Literal.map_star_of_mate`), `G` the T-form chart into `V_(R,1) ⊗ V_(R,-1)` and the sources into `Vᵛ ⊗ V`.
  Every factor is natural, as for `R_L` (`OddSupportPair.fineSelfPassage_natural_of_cyclic`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The mate carrier passes the conjugate of a literal state literally.** -/
theorem Literal.map_star_of_mate {Q Q' : F.Carrier Y}
    (hQ : ∀ s a b, passageBlock (Q'.pass s) a b = (passageBlock (Q.pass s) b a)ᵀ) {w : Matrix Y Unit ℂ}
    (h : Literal Q w) : Literal Q' (w.map star) := fun s a b => by
  have h' := ((hom_state_iff Q w).mpr h).adjoint
  have e := congrArg Matrix.transpose (h' s b a)
  rw [unitC_block, Matrix.transpose_mul, Matrix.transpose_mul] at e
  have hw : (wᴴ)ᵀ = w.map star := by
    ext i u
    simp
  rw [hw] at e
  rw [hQ s a b, ← e]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab]
    simp

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

section Conj

variable {X Y D P : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D]
  [DecidableEq D] [Fintype P] [DecidableEq P]

/-- Entrywise conjugation of a scalar multiple. -/
theorem smul_map_star (c : ℂ) (A : Matrix X Y ℂ) : (c • A).map star = star c • A.map star := by
  ext i j
  simp

/-- Entrywise conjugation commutes with transporting a code passage. -/
theorem transportCodePassage_map_star (U : Matrix Y X ℂ) (word : Matrix (X × D) (D × X) ℂ) :
    (transportCodePassage U word).map star = transportCodePassage (U.map star) (word.map star) := by
  simp only [transportCodePassage, starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose]

/-- Entrywise conjugation commutes with forming the checkerboard mate passage. -/
theorem checkerboardMatePassage_map_star (pass : Matrix (X × D) (D × X) ℂ) :
    (checkerboardMatePassage pass).map star = checkerboardMatePassage (pass.map star) := by
  ext ⟨i, a⟩ ⟨b, j⟩
  simp [checkerboardMatePassage, passageBlock]

/-- Entrywise conjugation commutes with restricting a probe passage. -/
theorem restrictProbePassage_map_star (J : Matrix X Y ℂ) (R : Matrix (X × P) (P × X) ℂ) :
    (restrictProbePassage J R).map star = restrictProbePassage (J.map star) (R.map star) := by
  rw [restrictProbePassage_eq_mul, restrictProbePassage_eq_mul]
  simp only [starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose]

end Conj

section FourCycle

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- The conjugate of the four-cycle is the transit. -/
theorem fourCycleS_map_star : (fourCycleS C F hadamard).map star = transitS C F hadamard := by
  ext a b
  simp [fourCycleS]

end FourCycle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The matrix laws of the mirror S-host** (Lemma 15.16): `R_R`, the conjugate of the
right fine self-passage of the family, with its unitarity, COPY and unit laws, the T-form transit `S'` (the four-cycle
of `H^*`), `T'^*` with the T-form four-cycle `T'`, and the braid. -/
theorem shostLawsR :
    SHostMatrixLaws (coordinateCopy (C := pair.leftSupport))ᴴ (coordinateCopy (C := Fin q))ᴴ
      (onesCol pair.leftSupport) (onesCol (Fin q)) ((M.family.exchange true true).exchange.map star)
      (transitS charts.left charts.leftForm M.hadamard.transpose)
      (fourCycleS charts.left charts.leftForm M.hadamard.transpose)ᴴ := by
  have braid := M.X.braid_right charts.right charts.rightForm charts.left charts.leftForm M.hadamard
  rw [← M.family_RR] at braid
  have h := (shostMatrixLaws_of charts.left charts.leftForm M.hadamard.transpose
    (M.family.exchange true true).exchange (M.family.exchange true true).iso
    (M.family.exchange true true).coiso (M.family.exchange true true).copyLeft
    (M.family.exchange true true).copyRight (M.family.exchange true true).units braid).map_star
    (by rw [starMap_conjTranspose, coordinateCopy_map_star])
    (by rw [starMap_conjTranspose, coordinateCopy_map_star]) onesCol_map_star onesCol_map_star
  have e : (transitS charts.left charts.leftForm M.hadamard.transpose).map star =
      fourCycleS charts.left charts.leftForm M.hadamard.transpose := rfl
  rwa [fourCycleS_map_star, starMap_conjTranspose, e] at h

/-- **`R_R` is natural for both outer codes** on `D_R ⊗ D_R` (Lemma 15.16): the mirror of
`OddSupportPair.fineSelfPassage_natural_of_cyclic`, through the conjugate of the cable formula of the T-form. -/
theorem RR_hom :
    Carrier.Hom (M.DR.tensor M.DR) (M.DR.tensor M.DR) ((M.family.exchange true true).exchange.map star) := by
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
  -- the conjugate of the left flat field is passed literally by `Vᵛ`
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
  have scale : star (hadamardClassScale (Fin q)) ≠ 0 := star_ne_zero.mpr (hadamardClassScale_ne_zero' (Fin q))
  let w : Fin q → ℂ := fun i => M.X.presentation.field.complexEmbedding (M.X.fieldL i)
  have litv : Carrier.Literal M.Lv (Matrix.of fun i (_ : Unit) => star (w i)) := by
    have e : (Matrix.of fun i (_ : Unit) => star (w i)) =
        (star M.κL * (star (hadamardClassScale (Fin q)))⁻¹) • (Matrix.of fun b (_ : Unit) =>
          (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b).map star := by
      ext i x
      simp only [w, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hu, M.fieldL_seed,
        star_mul']
      rw [mul_assoc, inv_mul_cancel_left₀ scale]
    rw [e]
    exact (Carrier.Literal.map_star_of_mate mateLv litu).smul _
  -- the product of `A_L` on `Vᵛ`, the diagonal `D` and the cable `c`
  have μv : Carrier.Hom (M.AL.tensor M.Lv) M.Lv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, M.AL_false, M.Lv_false]
      have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
        ((period - 1) * 0) ((period - 1) * (period - 1))
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
      exact e
    · rw [Carrier.tensor_pass, M.AL_true, M.Lv_true]
      have e := carrierPowerPassage_copyProduct _ normalPL gramPL 0 (period - 1)
      dsimp only at e
      rw [zero_add] at e
      exact e
  have hDw : Carrier.Hom M.AL M.Lv (diagonal fun i => star (w i)) := by
    have h := Carrier.hom_diagonal μv litv
    try simp only [Matrix.of_apply] at h
    exact h
  have hc : Carrier.Hom (M.DR.tensor M.Lv) (M.Lv.tensor M.DR)
      (transportCodePassage (diagonal fun i => star (w i))
        (transitS charts.left charts.leftForm M.hadamard.transpose)) := by
    rw [transportCodePassage, Matrix.mul_assoc]
    exact (((Carrier.Hom.id M.DR).kron hDw.adjoint).comp M.fourCycleR_hom).comp (hDw.kron (Carrier.Hom.id M.DR))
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
  have hT' := Carrier.Hom.successive hc (Carrier.Hom.mate self mateL1 hc)
  -- the composite chart `D_R → Vᵛ ⊗ V`
  let v : Fin q → ℂ := fun i => star (w i) * w i
  have hv : Carrier.Hom (Carrier.unitC _) M.AL (Matrix.of fun i (_ : Unit) => v i) := by
    have h := ((Carrier.hom_state_iff M.Lv _).mpr litv).comp hDw.adjoint
    have e : (diagonal fun i => star (w i))ᴴ * (Matrix.of fun i (_ : Unit) => star (w i)) =
        Matrix.of fun i (_ : Unit) => v i := by
      ext i u
      simp [v, diagonal_conjTranspose, mul_comm]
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
    M.chartTR_hom).comp (M.srcRv_hom.kron M.srcR1_hom)).smul (star κ⁻¹)
  have hR := (((Carrier.Hom.id M.DR).kron hj).comp hT').comp (hj.adjoint.kron (Carrier.Hom.id M.DR))
  -- the conjugate of the cable formula of the T-form
  have off : ∀ i, (charts.left.column i).1 ≠ charts.left.referenceClass → w i = 0 := by
    intro i h
    have hi : i ∉ pair.leftSupport := fun m => h ((charts.left.maskClass i).2 m)
    simp [w, M.X.offL i hi]
  have unit : ∀ s, v (charts.left.column.symm (charts.left.referenceClass, s)) = 1 := by
    intro s
    exact M.X.unitL _ ((charts.left.maskClass _).1 (by simp))
  have hvr : (Matrix.of fun i (_ : Unit) => v i).map star = Matrix.of fun i (_ : Unit) => v i := by
    ext i u
    simp [v, mul_comm]
  have hH1 : (((core D.presentation)ᵀ)ᵀ).map star = (core D.presentation).map star := by
    rw [transpose_transpose]
  have hH2 : (((core D.presentation)ᵀ).map star)ᴴ = core D.presentation := by
    ext i j
    simp
  have hH3 : (((core D.presentation)ᵀ).map star).map star = (core D.presentation)ᵀ := by
    ext i j
    simp
  have hd : (diagonal w).map star = diagonal fun i => star (w i) := Matrix.diagonal_map (by simp)
  rw [M.family_RR, fineSelfPassage_eq_cable charts.left charts.leftForm M.hadamard.transpose w off v unit κ hκ hκdef]
  simp only [restrictProbePassage_map_star, successiveCarrierPassage_map_star, checkerboardMatePassage_map_star,
    transportCodePassage_map_star, smul_map_star, starMap_mul, kron_map_star, one_map_star,
    outerChartL_map_star _ _ (fineIncidence_real charts.left), starMap_conjTranspose, rightUnitorMat_map_star,
    hd, fourCycleS_map_star, hvr, hH1, hH2, hH3]
  rw [restrictProbePassage_eq_mul, Matrix.mul_assoc]
  exact hR

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
