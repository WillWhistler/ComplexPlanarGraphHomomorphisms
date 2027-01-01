module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSquaresAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left square of the compressed action at the left shore (Lemma 15.16)

The host passage maps `D ⊗ A` onto `A ⊗ D` by the opened `R_L`: `A` sits in `E_p` as the left action of the
opened fine algebra, `G_L(e_λ ⊗ η) = a^(1/2) P_λ`, so `χ` intertwines the left `A`-action twisted by the opened `R_L`
with the plain one. On `A`, `χ` restricted to `pWp` is `F(U c U^*)`, which satisfies the right `A`-square with the
twist `F(R_L)`; `pWp` is an invertible `A`-bimodule, so `pWp ⊗_A -` is faithful, and the uniqueness of `b` on
`D ⊗ pWp ⊗ A` gives `b = F(R_L)` on `A` (Lemma 15.16).

At the matrices `M : ShoreMatrices` of the left shore and the right position `p` of a right slot, the instance
`M.leftCorner : M.leftSide.Corner` of `ShoreSideCorner`:

* the corner data at the matrices: the fine incidence `J_L` as the scaled class indicator (`fine_c`, with
  `classIndicator_iso`, `copy_classIndicator_classIndicator`, `classIndicator_onesCol`), the corner carrier
  `Y_S = U Y` (`Ys`), the right action `act'` (`familyActHom`, `copy_source_classIndicator`), the corner passage
  `c~` at the conjugate field (`crossingHom`, `crossing_unitary`, `cornerRightSquare_RL`) and the curries of the
  corner against the seed (`cornerT`, `cornerT_chart`, `cornerT_keep`);
* `ShoreMatrices.shoreGam_eq`, `cornerCurry_host`, the corner `pWp` of the wire (`cornerιp_iso`, `cornerιp_range`),
  `cornerRS_restrict`, `cornerCurry_keep`, `cornerCS_square`, `shoreIA_mul`, `shoreIA_unit`: the instances at the
  left shore;
* `ShoreMatrices.hΓ_holds`: **the left square of the compressed action with the twist `b`** (Step 6), and
  `shoreSquares'` assembling the squares from `HcPi` and `OppFixed`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-! ### The corner data at the left shore -/

/-- **The fine incidence `J_L` as the scaled class indicator** of the right fine classes. -/
theorem fine_c : Carrier.Hom M.DL M.AL (classIndicator (fun x => (charts.right.row x).2)
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))) := by
  have h := M.fine_hom
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-- **The corner carrier `Y_S = U Y` of the wire** (Lemma 15.16). -/
abbrev Ys := pair.cornerCarrier C finite charts M.L1 M.L1_true M.L1_false

include M in
/-- Merging the masked source with the class indicator by the coordinate copy gives a multiple of
    the masked source. -/
theorem copy_source_classIndicator :
    (coordinateCopy (C := Fin q))ᴴ * (charts.right.maskedSource ⊗ₖ classIndicator (fun x => (charts.right.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (charts.right.maskedSource * familyAct charts.rightForm.referenceSourceEndInclusion) := by
  have h := copy_maskedSource_fine charts.rightForm M.hadamard
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-- The bra `w̄` of the seed is `ā` times the conjugate masked source at the field. -/
theorem wbar_eq : ∃ a : ℂ, a ≠ 0 ∧
    M.w.map star = star a • (charts.right.maskedSource.map star * seedStateCol M.fieldRef) := by
  obtain ⟨a, ha⟩ := M.seed_masked
  refine ⟨a, ?_, ?_⟩
  · rintro rfl
    have h := M.w_norm
    rw [ha, zero_smul] at h
    simp at h
  · rw [ha]
    ext b u
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, star_mul', star_sum,
      seedStateCol, seedCol, Matrix.of_apply, star_star]

/-- **The curries of the corner against the seed in the host**: `t = G_L^* (U ⊗ w̄) r⁻¹`. -/
abbrev cornerT : Matrix (pair.rightSupport × Fin q) pair.rightSupport ℂ :=
  (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
    ((charts.right.maskedSource ⊗ₖ M.w.map star) * (Carrier.rightUnitorMat pair.rightSupport)ᴴ)

/-- **The chart carries the curries of the corner to `(U ⊗ w̄) r⁻¹`**: `G_L t = (U ⊗ w̄) r⁻¹`. -/
theorem cornerT_chart :
    outerChartL (core D.presentation) (fineIncidence charts.right) * M.cornerT =
      (charts.right.maskedSource ⊗ₖ M.w.map star) * (Carrier.rightUnitorMat pair.rightSupport)ᴴ := by
  obtain ⟨a, -, hb⟩ := M.wbar_eq
  have hU := charts.right.maskedSource_isometry M.hadamard
  have hA : (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
      (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, conjMap_isometry _ hU,
      Matrix.one_kronecker_one]
  have hK := M.X.hostChart_coisometry charts.right charts.rightForm
  simp only at hK
  have hr := chart_range_of_coisometry _ _ M.chart_iso hA hK
  have e : (charts.right.maskedSource ⊗ₖ M.w.map star) * (Carrier.rightUnitorMat pair.rightSupport)ᴴ =
      star a • ((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star) *
        (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ seedStateCol M.fieldRef) *
          (Carrier.rightUnitorMat pair.rightSupport)ᴴ)) := by
    rw [hb, Matrix.kronecker_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  unfold cornerT
  rw [e, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc _ (charts.right.maskedSource ⊗ₖ
    charts.right.maskedSource.map star), ← Matrix.mul_assoc (outerChartL (core D.presentation)
      (fineIncidence charts.right)), hr]

/-- The curries of the corner are a multiple of `K^* T_f`, `K = (U ⊗ Ū)^* G_L`. -/
theorem cornerT_eq : ∃ μ : ℂ, M.cornerT =
    μ • (((charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
      outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ * seedColumns M.fieldRef) := by
  obtain ⟨a, -, hb⟩ := M.wbar_eq
  refine ⟨star a, ?_⟩
  unfold cornerT
  rw [hb, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, ← seedColumns_through,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The S-host keeps the curries of the corner** and acts on them as `c~` (Lemma 15.16). -/
theorem cornerT_keep :
    Carrier.assocMat pair.rightSupport (Fin q) pair.rightSupport *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ fourCycleS charts.right charts.rightForm M.hadamard) *
        (Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q))ᴴ *
        ((M.family.exchange false false).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ M.cornerT) =
      (M.cornerT ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        charts.rightForm.chargedFineCrossing (star M.fieldRef) := by
  obtain ⟨μ, hμ⟩ := M.cornerT_eq
  have hk := M.X.hostCorner_keep_assoc charts.right charts.rightForm
  simp only at hk
  rw [M.family_RL, hμ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.smul_mul]
  congr 1

/-- The right square of the corner passage in the carrier form, with the twist of the S-host. -/
theorem cornerRightSquare_RL :
    charts.rightForm.chargedFineCrossing (star M.fieldRef) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ familyAct charts.rightForm.referenceSourceEndInclusion) =
      (familyAct charts.rightForm.referenceSourceEndInclusion ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        Carrier.assocMat pair.rightSupport pair.rightSupport pair.rightSupport *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (M.family.exchange false false).exchange) *
        (Carrier.assocMat pair.rightSupport pair.rightSupport pair.rightSupport)ᴴ *
        (charts.rightForm.chargedFineCrossing (star M.fieldRef) ⊗ₖ
          (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        Carrier.assocMat pair.rightSupport pair.rightSupport pair.rightSupport := by
  have h := M.X.cornerRightSquare_assoc charts.right charts.rightForm
  simp only at h
  rw [M.family_RL]
  exact h

include M in
/-- The scaled class indicator of the right support is an isometry. -/
theorem classIndicator_iso :
    (classIndicator (fun x => (charts.right.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))))ᴴ *
      classIndicator (fun x => (charts.right.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) = 1 := by
  have h := fineIncidence_isometry charts.right
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

include M in
/-- Merging two copies of the class indicator by the coordinate copy gives a multiple of the class
    indicator. -/
theorem copy_classIndicator_classIndicator :
    (coordinateCopy (C := Fin q))ᴴ * (classIndicator (fun x => (charts.right.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) ⊗ₖ
        classIndicator (fun x => (charts.right.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (classIndicator (fun x => (charts.right.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) *
          (coordinateCopy (C := pair.rightSupport))ᴴ) := by
  have h := copy_fine_fine charts.right
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

include M in
/-- The class indicator applied to the all-ones column is the class scale times the all-ones
    column. -/
theorem classIndicator_onesCol :
    classIndicator (fun x => (charts.right.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) * onesCol pair.rightSupport =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) • onesCol (Fin q) := by
  have h := fine_onesCol charts.right
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-- **The corner data of the left shore** (Lemma 15.16): the right fine classes with `J_L`, the chart `G_L` on
the unit (`outerChartL_unitSlice`), the masked source `U_m` of the corner `Y_S = U Y`, the right action `act'` of
Lemma 15.16, the corner passage `c~` at the conjugate field and the curries of the corner against the seed. -/
def leftCorner : M.leftSide.Corner where
  cls := fun x => (charts.right.row x).2
  j_hom := M.fine_c
  j_iso := M.classIndicator_iso
  j_block := OuterOpening.fine_mul_adj_eq_block charts M.hadamard M.AL M.AL_true
  j_copy := M.copy_classIndicator_classIndicator
  j_ones := M.classIndicator_onesCol
  unit_slice := outerChartL_unitSlice charts.right M.hadamard
  um := charts.right.maskedSource
  um_iso := charts.right.maskedSource_isometry M.hadamard
  um_keep := pair.cornerCarrier_keep C finite charts M.hL M.hR M.L1 M.L1_true M.L1_false
  W_pt := pair.L1_pointBlock C finite charts M.L1 M.L1_true
  W_off := pair.L1_pointBlock_off C finite charts M.L1 M.L1_true
  act := familyAct charts.rightForm.referenceSourceEndInclusion
  copy_source := M.copy_source_classIndicator
  cm := charts.rightForm.chargedFineCrossing (star M.fieldRef)
  cm_square := M.cornerRightSquare_RL
  ct_chart := M.cornerT_chart
  ct_keep := M.cornerT_keep

include M in
/-- The Hadamard class scale of the shore is nonzero. -/
theorem classScale_ne : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ 0 :=
  M.leftSide.classScale_ne

/-- **The class action of the right fine classes is natural** from `D_L ⊗ V` to `V` (Lemma 15.16): the
pointwise product of `A_L` after `J_L`, up to the class scale. -/
theorem classActHom : Carrier.Hom (M.DL.tensor M.L1) M.L1 (classAct fun x => (charts.right.row x).2) :=
  M.leftCorner.classActHom

/-- The corner matrix `cornerT` is a carrier map. -/
theorem cornerT_hom : Carrier.Hom M.Ys (M.DL.tensor M.AR) M.cornerT :=
  M.leftCorner.cornerT_hom

/-- The charged fine crossing is unitary. -/
theorem crossing_unitary :
    (charts.rightForm.chargedFineCrossing (star M.fieldRef))ᴴ *
        charts.rightForm.chargedFineCrossing (star M.fieldRef) = 1 ∧
      charts.rightForm.chargedFineCrossing (star M.fieldRef) *
        (charts.rightForm.chargedFineCrossing (star M.fieldRef))ᴴ = 1 :=
  ⟨M.leftCorner.cm_iso, M.leftCorner.cm_coiso⟩

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL)

/-! ### The compressed action and the host at the left shore -/

/-- The splitting `k : p calA → calA` of the corner of `calA = F(D_L)`. -/
abbrev calAι := M.leftSide.calAι O hV hp i pDL

/-- The inclusion `ι : M = pW → W` of the cut wire. -/
abbrev wireι := M.leftSide.wireι O hV hp i pL1

/-- The opened fine incidence `F(J_L) : calA → N`. -/
abbrev cornerJ := M.leftCorner.cornerJ O hV hp pDL pAL

/-- **The corner inclusion** `i_A = k ≫ F(J_L) : p calA → N` (Lemma 15.16, `A = pNp = p calA`). -/
abbrev cornerIA := M.leftCorner.cornerIA O hV hp i pDL pAL

/-- **The corner action** `λ_E = (k ⊗ ι) λ_A ι^*` of `p calA` on `M = pW`, with
`λ_A = (F(J_L) ▷ W) ≫ λ_W`. -/
abbrev cornerLam : BimCat.cutObj (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.DL hV hp pDL).letter
      (M.pos_idem O hV i) (M.pos_star O hV i) ⊗ (M.shoreEnd O hV hp i pL1).M ⟶ (M.shoreEnd O hV hp i pL1).M :=
  M.leftCorner.cornerLam O hV hp i pDL pL1 pAL

/-- The corner action through the unscaled class action `λ'_A`, the opening of `classAct`. -/
abbrev cornerLam' : BimCat.cutObj (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.DL hV hp pDL).letter
      (M.pos_idem O hV i) (M.pos_star O hV i) ⊗ (M.shoreEnd O hV hp i pL1).M ⟶ (M.shoreEnd O hV hp i pL1).M :=
  M.leftCorner.cornerLam' O hV hp i pDL pL1

/-- **The compressed left action factors through the corner** (Lemma 15.16):
`Γ = (i_A^* ▷ M) ≫ λ_E`. -/
theorem shoreGam_eq (hi : O.sort i = true) :
    MoritaWire.gam (M.shoreN O hV hp pAL) (M.shoreLamW O hV hp pL1 pAL) (M.wireι O hV hp i pL1) =
      (BimCat.adj (M.cornerIA O hV hp i pDL pAL) ▷ (M.shoreEnd O hV hp i pL1).M) ≫
        M.cornerLam O hV hp i pDL pL1 pAL :=
  M.leftCorner.shoreGam_eq O hV hp i pDL pL1 pAL hi

/-- The corner action is the class scale times the corner action through `classAct`. -/
theorem cornerLam_eq_smul :
    M.cornerLam O hV hp i pDL pL1 pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        M.cornerLam' O hV hp i pDL pL1 :=
  M.leftCorner.cornerLam_eq_smul O hV hp i pDL pL1 pAL

/-- **The curry `j_A : p calA → E_p` of the corner action** (Lemma 15.16: `A` sits in `E_p` as the left
action of the opened fine algebra). -/
abbrev cornerCurry := M.leftCorner.cornerCurry O hV hp i pDL pL1 pAL

/-- The curry of the corner action through `classAct`. -/
abbrev cornerCurry' := M.leftCorner.cornerCurry' O hV hp i pDL pL1

/-- The action read from the corner curry is the corner action. -/
theorem lamOf_cornerCurry :
    EndAlgebra.FrobeniusProbe.lamOf (M.cornerCurry O hV hp i pDL pL1 pAL) =
      M.cornerLam O hV hp i pDL pL1 pAL :=
  M.leftCorner.lamOf_cornerCurry O hV hp i pDL pL1 pAL

/-- The corner curry is the class scale times the unscaled corner curry. -/
theorem cornerCurry_eq_smul :
    M.cornerCurry O hV hp i pDL pL1 pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        M.cornerCurry' O hV hp i pDL pL1 :=
  M.leftCorner.cornerCurry_eq_smul O hV hp i pDL pL1 pAL

/-- **The host map on the curry of the corner action** (Lemma 15.16): `j'_A s = k ⊗ η_(A_R)` read
through the tensor comparison (`hostMap_curry_chart`). -/
theorem cornerCurry_hostMap :
    M.cornerCurry' O hV hp i pDL pL1 ≫ M.shoreHostMap O hV hp i pDL pAR pL1 pLv =
      M.calAι O hV hp i pDL ≫ (ρ_ _).inv ≫ ((carrierData O.res M.DL hV hp pDL).letter ◁
        ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol M.AR M.AR_rowUnit) (passesCarrier_unitC O.res hV hp) pAR)) ≫
        (carrierTensorIso O.res M.DL M.AR hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).hom :=
  M.leftCorner.cornerCurry_hostMap O hV hp i pDL pAR pL1 pLv

/-- **The corner `R_E` of the opened `R_L^*`** along the splitting of `p calA`. -/
abbrev cornerRL (hi : O.sort i = true) := M.leftSide.cornerRL O hV hp i pDL pAR pL1 pLv hi

/-- **The S-host carries the curry of the corner action by `R_E`** (Lemma 15.16: the host passage
maps `D ⊗ A` onto `A ⊗ D` by the opened `R_L`), at the curry through `classAct`. -/
theorem cornerCurry'_host (hi : O.sort i = true) :
    (M.cornerCurry' O hV hp i pDL pL1 ▷ (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).E) ≫
        (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.host.map =
      M.cornerRL O hV hp i pDL pAR pL1 pLv hi ≫
        ((M.shoreHost O hV hp i pDL pAR pL1 pLv hi).E ◁ M.cornerCurry' O hV hp i pDL pL1) :=
  M.leftCorner.cornerCurry'_host O hV hp i pDL pAR pL1 pLv hi

/-- **The host square of the corner curry** (the hypothesis `host` of `cornerPass_leftSquare`). -/
theorem cornerCurry_host (hi : O.sort i = true) :
    (M.cornerCurry O hV hp i pDL pL1 pAL ▷ (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).E) ≫
        (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.host.map =
      M.cornerRL O hV hp i pDL pAR pL1 pLv hi ≫
        ((M.shoreHost O hV hp i pDL pAR pL1 pLv hi).E ◁ M.cornerCurry O hV hp i pDL pL1 pAL) :=
  M.leftCorner.cornerCurry_host O hV hp i pDL pAR pL1 pLv pAL hi

/-- **`R_E` is unitary.** -/
theorem cornerRL_unitary (hi : O.sort i = true) :
    M.cornerRL O hV hp i pDL pAR pL1 pLv hi ≫ BimCat.adj (M.cornerRL O hV hp i pDL pAR pL1 pLv hi) = 𝟙 _ ∧
      BimCat.adj (M.cornerRL O hV hp i pDL pAR pL1 pLv hi) ≫ M.cornerRL O hV hp i pDL pAR pL1 pLv hi = 𝟙 _ :=
  M.leftSide.cornerRL_unitary O hV hp i pDL pAR pL1 pLv hi

/-! ### The corner `pWp` of the wire (Lemma 15.16) -/

include hV hp pL1 in
/-- The matrix `Y_s` passes the letter `V`. -/
theorem p_ys : CPass O.res V M.Ys :=
  M.leftCorner.pY O hV hp pL1

/-- The cut `p calA` of `calA = F(D_L)`. -/
abbrev calAE := M.leftSide.calAE O hV hp i pDL

/-- The range of the cut inclusion at a position is the left action of that position. -/
theorem cutι_range' (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.adj (BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) X (M.pos_idem O hV i) (M.pos_star O hV i)) ≫
        BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) X (M.pos_idem O hV i) (M.pos_star O hV i) =
      unitLeft (M.posUnit O hV i) X :=
  M.leftSide.cutι_range' O hV i X

/-- The cut inclusion at a position is supported on that position. -/
theorem cutι_supp (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) X (M.pos_idem O hV i) (M.pos_star O hV i) ≫
        unitLeft (M.posUnit O hV i) X =
      BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) X (M.pos_idem O hV i) (M.pos_star O hV i) :=
  M.leftSide.cutι_supp O hV i X

/-- The splitting `κ : p F(Y_S) → F(Y_S)`. -/
abbrev cornerκ := M.leftCorner.cornerκ O hV hp i pL1

/-- The opened inclusion `F(U) : F(Y_S) → W` of the corner. -/
abbrev cornerI := M.leftCorner.cornerI O hV hp pL1

/-- **The corner of the cut wire** `ι_p = κ F(U) ι^* : pWp → M` (Lemma 15.16, `pWp = pK ⊗ U Y`). -/
abbrev cornerιp := M.leftCorner.cornerιp O hV hp i pL1

/-- **The right position acts equally on both sides of `F(Y_S)`.** -/
theorem cornerY_commutes :
    UnitCommutes (M.posUnit O hV i) (carrierData O.res M.Ys hV hp (M.p_ys O hV hp pL1)).letter :=
  M.leftCorner.cornerY_commutes O hV hp i pL1

/-- The corner inclusion is supported on the position. -/
theorem cornerκ_supp :
    M.cornerκ O hV hp i pL1 ≫ unitLeft (M.posUnit O hV i) (carrierData O.res M.Ys hV hp (M.p_ys O hV hp pL1)).letter =
      M.cornerκ O hV hp i pL1 :=
  M.leftCorner.cornerκ_supp O hV hp i pL1

/-- The wire inclusion at a position is supported on that position. -/
theorem wireι_supp :
    M.wireι O hV hp i pL1 ≫ unitLeft (M.posUnit O hV i) (carrierData O.res M.L1 hV hp pL1).letter =
      M.wireι O hV hp i pL1 :=
  M.leftSide.wireι_supp O hV hp i pL1

/-- The corner chart is supported on the position on the left. -/
theorem cornerθ_suppL :
    M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1 ≫
        unitLeft (M.posUnit O hV i) (carrierData O.res M.L1 hV hp pL1).letter =
      M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1 :=
  M.leftCorner.cornerθ_suppL O hV hp i pL1

/-- The corner chart is supported on the position on the right. -/
theorem cornerθ_suppR :
    M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1 ≫
        unitRight (M.posUnit O hV i) (carrierData O.res M.L1 hV hp pL1).letter =
      M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1 :=
  M.leftCorner.cornerθ_suppR O hV hp i pL1

/-- The corner chart is an isometry. -/
theorem cornerθ_iso :
    (M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1) ≫
      BimCat.adj (M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1) = 𝟙 _ :=
  M.leftCorner.cornerθ_iso O hV hp i pL1

/-- The range of the corner chart is the two-sided cut by the position. -/
theorem cornerθ_range :
    BimCat.adj (M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1) ≫
        (M.cornerκ O hV hp i pL1 ≫ M.cornerI O hV hp pL1) =
      unitLeft (M.posUnit O hV i) (carrierData O.res M.L1 hV hp pL1).letter ≫
        unitRight (M.posUnit O hV i) (carrierData O.res M.L1 hV hp pL1).letter :=
  M.leftCorner.cornerθ_range O hV hp i pL1

/-- **The corner of the cut wire is an isometry.** -/
theorem cornerιp_iso : M.cornerιp O hV hp i pL1 ≫ BimCat.adj (M.cornerιp O hV hp i pL1) = 𝟙 _ :=
  M.leftCorner.cornerιp_iso O hV hp i pL1

/-- **The corner of the cut wire lies in `M p`** (the hypothesis `hιr` of `b_restrict_of_keep`). -/
theorem cornerιp_suppR :
    M.cornerιp O hV hp i pL1 ≫ unitRight (M.posUnit O hV i) (M.shoreEnd O hV hp i pL1).M =
      M.cornerιp O hV hp i pL1 :=
  M.leftCorner.cornerιp_suppR O hV hp i pL1

/-- **The range of the corner of the cut wire is `M p`.** -/
theorem cornerιp_range :
    BimCat.adj (M.cornerιp O hV hp i pL1) ≫ M.cornerιp O hV hp i pL1 =
      unitRight (M.posUnit O hV i) (M.shoreEnd O hV hp i pL1).M :=
  M.leftCorner.cornerιp_range O hV hp i pL1

/-- The cut `p Mᵛ → Mᵛ` of the dual of the cut wire by the left action of `p`. -/
abbrev cornerιd := M.leftSide.cornerιd O hV hp i pL1

/-! ### The right action of `N` on the corner (Lemma 15.16) -/

/-- The opened right action `F(act') : F(Y_S) ⊗ calA → F(Y_S)`. -/
abbrev cornerAct := M.leftCorner.cornerAct O hV hp pDL pL1

/-- **The right action of `N` on `W`, restricted to the corner, is the opened `act'`** up to the class
scale: `(F(U) ⊗ F(J_L)) r_W = s F(act') F(U)`. -/
theorem cornerAct_restrict :
    (M.cornerI O hV hp pL1 ⊗ₘ M.cornerJ O hV hp pDL pAL) ≫ M.shoreRW O hV hp pL1 pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (M.cornerAct O hV hp pDL pL1 ≫ M.cornerI O hV hp pL1) :=
  M.leftCorner.cornerAct_restrict O hV hp pDL pL1 pAL

/-- The action `r_S = s (κ ⊗ k) F(act') κ^*` of `p calA` on the corner. -/
abbrev cornerRS := M.leftCorner.cornerRS O hV hp i pDL pL1

/-- **The right action of `N` restricts to the corner** (Lemma 15.16, the hypothesis `hrS`). -/
theorem cornerRS_restrict :
    (M.cornerιp O hV hp i pL1 ▷ M.calAE O hV hp i pDL) ≫
        ((M.shoreEnd O hV hp i pL1).M ◁ M.cornerIA O hV hp i pDL pAL) ≫
        M.shoreCutAct O hV hp i pL1 pAL =
      M.cornerRS O hV hp i pDL pL1 ≫ M.cornerιp O hV hp i pL1 :=
  M.leftCorner.cornerRS_restrict O hV hp i pDL pL1 pAL

/-! ### The corner passage of the S-host (Lemma 15.16) -/

/-- **The opened corner passage** `F(c~)` of `calA` through `F(Y_S)`. -/
abbrev crossingPassage := M.leftCorner.crossingPassage O hV hp pDL pL1

/-- **The host map on the curries of the corner against the seed** (Lemma 15.16). -/
theorem cornerCurry_seed :
    (M.shoreEnd O hV hp i pL1).seedCurry (M.cutSeed O hV hp i pL1) (M.cornerιp O hV hp i pL1) ≫
        M.shoreHostMap O hV hp i pDL pAR pL1 pLv =
      chartUnitScale (Fin q) pair.rightSupport • (M.cornerκ O hV hp i pL1 ≫
        carrierHom O.res hV hp M.cornerT_hom (M.p_ys O hV hp pL1) (passesCarrier_tensor O.res hV hp _ _ pDL pAR) ≫
        unitLeft (M.posUnit O hV i)
          (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter ≫
        unitRight (M.posUnit O hV i)
          (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter) :=
  M.leftCorner.cornerCurry_seed O hV hp i pDL pAR pL1 pLv

/-- The corner passage `c_p = (k ⊗ κ) F(c~) (κ ⊗ k)^*` of the S-host on `p calA ⊗ pWp`. -/
abbrev cornerCS := M.leftCorner.cornerCS O hV hp i pDL pL1

/-- **The corner of the S-host keeps the curries of the corner of the wire** (Lemma 15.16, the
hypothesis `hkeep` of `b_restrict_of_keep`). -/
theorem cornerCurry_keep (hi : O.sort i = true) :
    ((M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.DF.obj ◁
        (M.shoreEnd O hV hp i pL1).seedCurry (M.cutSeed O hV hp i pL1) (M.cornerιp O hV hp i pL1)) ≫
        BimCat.adj (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.host.map =
      M.cornerCS O hV hp i pDL pL1 ≫
        ((M.shoreEnd O hV hp i pL1).seedCurry (M.cutSeed O hV hp i pL1) (M.cornerιp O hV hp i pL1) ▷
          (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.DF.obj) :=
  M.leftCorner.cornerCurry_keep O hV hp i pDL pAR pL1 pLv hi

/-- **The corner passage is a coisometry** (the hypothesis `hcS`). -/
theorem cornerCS_coiso :
    BimCat.adj (M.cornerCS O hV hp i pDL pL1) ≫ M.cornerCS O hV hp i pDL pL1 = 𝟙 _ :=
  M.leftCorner.cornerCS_coiso O hV hp i pDL pL1

/-- The twist `b_D = (k ⊗ k) F(R_L) (k ⊗ k)^*` on `p calA ⊗ p calA`. -/
abbrev cornerBD := M.leftSide.cornerBD O hV hp i pDL pAR

/-- The adjoint of the corner map from the right shore is the corner map `cornerBD`. -/
theorem cornerBD_eq (hi : O.sort i = true) :
    BimCat.adj (M.cornerRL O hV hp i pDL pAR pL1 pLv hi) = M.cornerBD O hV hp i pDL pAR :=
  M.leftSide.cornerBD_eq O hV hp i pDL pAR pL1 pLv hi

/-- **The right square of the corner passage** (Lemma 15.16, `c(I ⊗ act') = (act' ⊗ I)(I ⊗ R_L)(c ⊗ I)`,
opened and cut by `p`; the hypothesis `hsqS`). -/
theorem cornerCS_square :
    (M.calAE O hV hp i pDL ◁ M.cornerRS O hV hp i pDL pL1) ≫ M.cornerCS O hV hp i pDL pL1 =
      (α_ _ _ _).inv ≫ (M.cornerCS O hV hp i pDL pL1 ▷ M.calAE O hV hp i pDL) ≫ (α_ _ _ _).hom ≫
        (_ ◁ M.cornerBD O hV hp i pDL pAR) ≫ (α_ _ _ _).inv ≫ (M.cornerRS O hV hp i pDL pL1 ▷ M.calAE O hV hp i pDL) :=
  M.leftCorner.cornerCS_square O hV hp i pDL pAR pL1

/-! ### The corner algebra `A = pNp = p calA` inside `N` (Lemma 15.16) -/

/-- The corner inclusion `cornerJ` is an isometry. -/
theorem cornerJ_iso : M.cornerJ O hV hp pDL pAL ≫ BimCat.adj (M.cornerJ O hV hp pDL pAL) = 𝟙 _ :=
  M.leftCorner.cornerJ_iso O hV hp pDL pAL

/-- The inclusion of the corner into the algebra of the shore is an isometry. -/
theorem shoreIA_iso : M.cornerIA O hV hp i pDL pAL ≫ BimCat.adj (M.cornerIA O hV hp i pDL pAL) = 𝟙 _ :=
  M.leftCorner.shoreIA_iso O hV hp i pDL pAL

/-- **The corner at the shore** (Lemma 15.16): `F(J_L)^* F(J_L) l(p) = l(p) r(p)` on `N`. -/
theorem cornerJ_corner (hi : O.sort i = true) :
    BimCat.adj (M.cornerJ O hV hp pDL pAL) ≫ M.cornerJ O hV hp pDL pAL ≫
        unitLeft (M.posUnit O hV i) (carrierData O.res M.AL hV hp pAL).letter =
      unitLeft (M.posUnit O hV i) (carrierData O.res M.AL hV hp pAL).letter ≫
        unitRight (M.posUnit O hV i) (carrierData O.res M.AL hV hp pAL).letter :=
  M.leftCorner.cornerJ_corner O hV hp i pDL pAL hi

/-- The range of the corner inclusion is the two-sided cut of the shore algebra by the position. -/
theorem shoreIA_range (hi : O.sort i = true) :
    BimCat.adj (M.cornerIA O hV hp i pDL pAL) ≫ M.cornerIA O hV hp i pDL pAL =
      unitLeft (M.posUnit O hV i) (M.shoreN O hV hp pAL).obj ≫ unitRight (M.posUnit O hV i) (M.shoreN O hV hp pAL).obj :=
  M.leftCorner.shoreIA_range O hV hp i pDL pAL hi

/-- The corner inclusion is fixed by the left action of the position. -/
theorem shoreIA_left :
    M.cornerIA O hV hp i pDL pAL ≫ unitLeft (M.posUnit O hV i) (M.shoreN O hV hp pAL).obj =
      M.cornerIA O hV hp i pDL pAL :=
  M.leftCorner.shoreIA_left O hV hp i pDL pAL

/-- The corner inclusion is fixed by the right action of the position. -/
theorem shoreIA_right (hi : O.sort i = true) :
    M.cornerIA O hV hp i pDL pAL ≫ unitRight (M.posUnit O hV i) (M.shoreN O hV hp pAL).obj =
      M.cornerIA O hV hp i pDL pAL :=
  M.leftCorner.shoreIA_right O hV hp i pDL pAL hi

/-- **`F(J_L)` is multiplicative up to the class scale** (finding A: `A = pNp` is multiplicative only up
to `h_R^(-1/2)`). -/
theorem cornerJ_mul :
    (M.cornerJ O hV hp pDL pAL ⊗ₘ M.cornerJ O hV hp pDL pAL) ≫ (M.shoreN O hV hp pAL).mul =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        ((letterAlg O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp
          (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit) pDL).mul ≫
          M.cornerJ O hV hp pDL pAL) :=
  M.leftCorner.cornerJ_mul O hV hp pDL pAL

/-- **`F(J_L)` is unital up to the class scale.** -/
theorem cornerJ_unit :
    (letterAlg O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp
        (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit) pDL).unit ≫
        M.cornerJ O hV hp pDL pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) • (M.shoreN O hV hp pAL).unit :=
  M.leftCorner.cornerJ_unit O hV hp pDL pAL

/-- The corner inclusion carries the corner multiplication to the class scale times the shore
    multiplication. -/
theorem shoreIA_mul (hi : O.sort i = true) :
    (M.cornerIA O hV hp i pDL pAL ⊗ₘ M.cornerIA O hV hp i pDL pAL) ≫ (M.shoreN O hV hp pAL).mul =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        ((M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.DF.mul ≫ M.cornerIA O hV hp i pDL pAL) :=
  M.leftCorner.shoreIA_mul O hV hp i pDL pAR pL1 pLv pAL hi

/-- The corner inclusion carries the corner unit to the class scale times the cut shore unit. -/
theorem shoreIA_unit (hi : O.sort i = true) :
    (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.DF.unit ≫ M.cornerIA O hV hp i pDL pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (M.posUnit O hV i ≫ (M.shoreN O hV hp pAL).unit) :=
  M.leftCorner.shoreIA_unit O hV hp i pDL pAR pL1 pLv pAL hi

/-! ### The left square of the compressed action (Lemma 15.16) -/

/-- **The left square of the compressed action holds at the left shore** (Lemma 15.16), given
the fixed curries of the right positions (for `p P = P p`). -/
theorem hΓ_holds (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi)
    (hopp : M.OppFixed O hV hp i pDL pAR pL1 pLv hi) : M.HΓ O hV hp i pDL pAR pL1 pLv pAL hi hcpi :=
  M.leftCorner.hΓ_holds O hV hp i pDL pAR pL1 pLv pAL hi hcpi hopp

/-- **The squares of the left shore**, with the left square proved (Lemma 15.16). -/
def shoreSquares' (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi)
    (hopp : M.OppFixed O hV hp i pDL pAR pL1 pLv hi) :
    BimCat.ShoreSquares (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi) :=
  M.shoreSquares O hV hp i pDL pAR pL1 pLv pAL hi hcpi (M.hΓ_holds O hV hp i pDL pAR pL1 pLv pAL hi hcpi hopp) hopp

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
