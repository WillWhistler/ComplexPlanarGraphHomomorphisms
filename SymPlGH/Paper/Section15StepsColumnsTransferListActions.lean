module

public import SymPlGH.Paper.Section15StepsTransferListActions
public import SymPlGH.Paper.Section15StepsColumnsTransferLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e) on the other side: the passage through `𝒥'` commutes with the two actions of the list algebra

On `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'` the coarse classes of rows pass `Ȳ'` and `Y'` by the exchange and the host `Z'` as
`D_R ⊗ L_{L,0}`; the entries of the passage `c_{𝒱'}` of the fine classes of columns are natural for these passages,
so they commute with the two actions of the list algebra on `𝒱'`. The isometry `Ξ'` into the string
`V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)` and the copying `δ ⊗ δ` are natural, so `ι` carries the two actions on `𝒥'` to
those on `𝒱'`, and the compression `c_{𝒥'}` commutes with the two actions on `𝒥'`.

* `FalseHom`, `adjRight_falseHom`: a map natural for the passages of the coarse classes of rows commutes with the
  right action of the lists of these classes;
* `transferPass_actionsC`: Lemma 15.36 on the other side, `c_{𝒥'}` commutes with the two actions of the list
  algebra.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section FalseHom

variable {F : CodeFamily Bool} {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **A map natural for the passages of the coarse classes of rows**: it intertwines every entry of the
passages of the codes of the sort `false`. -/
def FalseHom (P : F.Carrier X) (Q : F.Carrier Y) (f : Matrix Y X ℂ) : Prop :=
  ∀ a b, passageBlock (Q.pass false) a b * f = f * passageBlock (P.pass false) a b

namespace FalseHom

variable {P : F.Carrier X} {Q : F.Carrier Y} {R : F.Carrier Z} {S : F.Carrier W}

theorem of_homF {f : Matrix Y X ℂ} (h : Carrier.Hom P Q f) : FalseHom P Q f := fun a b => h false a b

theorem falseComp {f : Matrix Y X ℂ} {g : Matrix Z Y ℂ} (h₁ : FalseHom P Q f) (h₂ : FalseHom Q R g) :
    FalseHom P R (g * f) := fun a b => by
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

theorem falseAdjoint {f : Matrix Y X ℂ} (h : FalseHom P Q f) : FalseHom Q P fᴴ := fun a b => by
  have e := congrArg conjTranspose (h a b)
  rw [conjTranspose_mul, conjTranspose_mul, ((Q.magic false).hermitian a b).eq,
    ((P.magic false).hermitian a b).eq] at e
  exact e.symm

theorem falseKron {f : Matrix Z X ℂ} {g : Matrix W Y ℂ} (h₁ : FalseHom P R f) (h₂ : FalseHom Q S g) :
    FalseHom (P.tensor Q) (R.tensor S) (f ⊗ₖ g) := fun a b => by
  simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

theorem falseSum {ι : Type} (s : Finset ι) {f : ι → Matrix Y X ℂ} (h : ∀ i, FalseHom P Q (f i)) :
    FalseHom P Q (∑ i ∈ s, f i) := fun a b => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i a b

end FalseHom

/-- **A map natural for the passages of the coarse classes of rows commutes with the right action of the
lists of these classes**: `(1 ⊗ f) r(η) = r(η) (1 ⊗ f)`. -/
theorem adjRight_falseHom (k : ℕ) (P : F.Carrier X) (Q : F.Carrier Y) (f : Matrix Y X ℂ) (hf : FalseHom P Q f)
    (η : F.Tup (listL k) → ℂ) :
    ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f) * adjRight F (listL k) P η =
      adjRight F (listL k) Q η * ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f) := by
  have hb : F.framePassage Q (listL k) * ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ)) * F.framePassage P (listL k) :=
    (matrixCarrierNaturality_iff_block (F.framePassage P (listL k)) (F.framePassage Q (listL k)) f).2 fun v w =>
      cableBlocks_intertwine (fun i => P.pass (listL k i)) (fun i => Q.pass (listL k i)) f
        (fun _ a b => hf a b) v w
  have uP := CodeFamily.cablePass_unitary (fun i => P.pass (listL k i)) (fun i => P.magic (listL k i))
  have uQ := CodeFamily.cablePass_unitary (fun i => Q.pass (listL k i)) (fun i => Q.magic (listL k i))
  have nat : ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f) * (F.framePassage P (listL k))ᴴ =
      (F.framePassage Q (listL k))ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ)) := by
    calc ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f) * (F.framePassage P (listL k))ᴴ
        = (F.framePassage Q (listL k))ᴴ * (F.framePassage Q (listL k) *
            ((1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ) ⊗ₖ f)) * (F.framePassage P (listL k))ᴴ := by
          rw [← Matrix.mul_assoc, uQ.2, Matrix.one_mul]
      _ = (F.framePassage Q (listL k))ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup (listL k)) (F.Tup (listL k)) ℂ)) := by
          rw [hb, Matrix.mul_assoc, Matrix.mul_assoc, uP.1, Matrix.mul_one]
  exact SymPlGH.Paper.AdjoiningNumbering.rightActM_carrierMap (F.frameMul (listL k)) _ _ f nat η

end FalseHom

section Blocks

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
  {F : CodeFamily Bool}

/-- The entries of a successive passage are natural when those of the two passages are. -/
theorem FalseHom.successive_blocks {P : F.Carrier X} {Q : F.Carrier Y} {c1 : Matrix (X × D) (D × X) ℂ}
    {c2 : Matrix (Y × D) (D × Y) ℂ} (h1 : ∀ a b, FalseHom P P (passageBlock c1 a b))
    (h2 : ∀ a b, FalseHom Q Q (passageBlock c2 a b)) (a b : D) :
    FalseHom (P.tensor Q) (P.tensor Q) (passageBlock (successiveCarrierPassage c1 c2) a b) := by
  rw [passageBlock_successiveCarrierPassage]
  exact FalseHom.falseSum _ fun h => (h1 h b).falseKron (h2 a h)

end Blocks

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The carrier of `Ȳ ⊗ Z ⊗ Y`** in the coordinates of `𝒱`: the coarse classes of rows pass `Ȳ` and `Y`
(coordinates `S`) by the exchange, and the host `Z` as `D ⊗ L_{R,0}`. -/
abbrev vCarrierC : (OF).Carrier (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport)) :=
  M.DR.tensor ((M.DR.tensor M.AL).tensor M.DR)

/-- The carrier of the string `Vᵛ V Vᵛ V`. -/
abbrev transferAmbCarrierC : (OF).Carrier (Fin q × (Fin q × (Fin q × Fin q))) :=
  M.Rv.tensor (M.R1.tensor (M.Rv.tensor M.R1))

theorem DR_false_block (a b : (OF).X false) :
    passageBlock (M.DR.pass false) a b = if a = b then 1 else 0 := by
  rw [M.DR_false]; exact coordinateCodeExchange_block a b

/-- Every map of `S` is natural for the coarse classes of rows, which pass it by the exchange. -/
theorem falseHom_DR (f : Matrix pair.leftSupport pair.leftSupport ℂ) : FalseHom M.DR M.DR f := fun a b => by
  rw [DR_false_block]; split_ifs <;> simp

/-- **The entries of the four-cycle are natural** for the coarse classes of rows on `L_{R,0}`. -/
theorem transitR_blocks (d d' : pair.leftSupport) :
    FalseHom M.AL M.AL (passageBlock (transitS charts.left charts.leftForm M.hadamard.transpose) d d') := by
  intro a b
  have h := M.fourCycleR_hom false a b
  have e1 : passageBlock ((M.AL.tensor M.DR).pass false) a b =
      passageBlock (M.AL.pass false) a b ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [DR_false_block, kronecker_ite', kronecker_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : passageBlock ((M.DR.tensor M.AL).pass false) a b =
      (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ passageBlock (M.AL.pass false) a b := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [DR_false_block, ite_kronecker', zero_kronecker, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e1, e2] at h
  exact (passageBlock_comm_of_kron _ _ h d d')

/-- **The entries of the passage `c_Z` of the host are natural** for the coarse classes of rows. -/
theorem hostZPass_blocksC (d d' : pair.leftSupport) :
    FalseHom (M.DR.tensor M.AL) (M.DR.tensor M.AL) (passageBlock (hostZPassR M) d d') := by
  rw [show hostZPassR M = sideHostPass M.rightSide from rfl, sideHostPass_eq_successive M.rightSide]
  exact FalseHom.successive_blocks (fun a b => falseHom_DR M _) (fun a b => transitR_blocks M a b) d d'

/-- The passage of the fine classes of columns through `Ȳ ⊗ Z ⊗ Y`, letter by letter. -/
abbrev vInnerPassC :
    Matrix ((pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport)) × pair.leftSupport)
      (pair.leftSupport × (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport))) ℂ :=
  successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))
    (successiveCarrierPassage (hostZPassR M) (cornerPassC M))

/-- **The entries of the passage of the fine classes of columns through `Ȳ ⊗ Z ⊗ Y` are natural.** -/
theorem vInnerPass_blocksC (d d' : pair.leftSupport) :
    FalseHom (vCarrierC M) (vCarrierC M) (passageBlock (vInnerPassC M) d d') :=
  FalseHom.successive_blocks (fun a b => falseHom_DR M _)
    (FalseHom.successive_blocks (fun a b => hostZPass_blocksC M a b) (fun a b => falseHom_DR M _)) d d'

theorem transferAmbPass_blockC (k : ℕ) (d d' : pair.leftSupport) :
    passageBlock (transferAmbPassC M k) d d' =
      (1 : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ) ⊗ₖ passageBlock (vInnerPassC M) d d' :=
  passageBlock_listPass _ _ _ d d'


/-- `U_m` is natural from `S` (passed by the exchange) into `V`: the corner wire is transparent. -/
theorem cornerUR_falseHom : FalseHom M.DR M.R1 (cornerUR charts) := fun a b => by
  obtain ⟨-, -, -, hright, -⟩ := cornerProjR_block M
  obtain ⟨-, hZU⟩ := cornerUR_laws M
  rw [DR_false_block, ← hZU, ← Matrix.mul_assoc, hright]
  split_ifs <;> simp

/-- `Ū_m` is natural from `S` into `Vᵛ`. -/
theorem cornerURBar_falseHom : FalseHom M.DR M.Rv ((cornerUR charts).map star) := fun a b => by
  obtain ⟨-, hZh, hleft⟩ := cornerProjR_block_dual M
  obtain ⟨iso, -⟩ := cornerUR_laws M
  have hB : passageBlock (M.Rv.pass false) a b * (cornerZR charts)ᵀ = if a = b then (cornerZR charts)ᵀ else 0 := by
    have e := congrArg conjTranspose (hleft a b)
    rw [conjTranspose_mul, ((M.Rv.magic false).hermitian a b).eq, hZh] at e
    rw [e]; split_ifs
    · exact hZh
    · simp
  have hZU : (cornerZR charts)ᵀ * (cornerUR charts).map star = (cornerUR charts).map star := by
    have hT : (cornerZR charts)ᵀ = (cornerUR charts).map star * ((cornerUR charts).map star)ᴴ := by
      ext i j
      simp only [cornerZR, Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
        star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hT, Matrix.mul_assoc, conjugateChart_isometry _ iso, Matrix.mul_one]
  rw [DR_false_block, ← hZU, ← Matrix.mul_assoc, hB]
  split_ifs <;> simp

/-- The inner part of `Ξ`: `Ū_m ⊗ G_L ⊗ U_m` from `Ȳ ⊗ Z ⊗ Y` into `Vᵛ V Vᵛ V`. -/
def xiInnerC : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (pair.leftSupport × ((pair.leftSupport × Fin q) ×
    pair.leftSupport)) ℂ :=
  Matrix.of fun a v => star ((cornerUR charts) a.1 v.1) * hostZChartR charts (a.2.1, a.2.2.1) v.2.1 *
    (cornerUR charts) a.2.2.2 v.2.2

theorem ambEmbed_kronC (k : ℕ) :
    ambEmbedC M k = (1 : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ) ⊗ₖ xiInnerC (charts := charts) := by
  ext a v
  simp only [ambEmbedC, xiInnerC, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> ring

theorem xiInner_eqC : xiInnerC (charts := charts) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.assocMat (Fin q) (Fin q) (Fin q))ᴴ) *
      ((cornerUR charts).map star ⊗ₖ (hostZChartR charts ⊗ₖ (cornerUR charts))) := by
  ext ⟨a1, ⟨a2, ⟨a3, a4⟩⟩⟩ ⟨v1, ⟨v2, v3⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (a1, ((a2, a3), a4))]
  · simp [xiInnerC, kroneckerMap_apply, Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.one_apply, mul_assoc]
  · rintro ⟨b1, ⟨⟨b2, b3⟩, b4⟩⟩ _ hne
    simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    by_cases h1 : a1 = b1
    · subst h1
      rw [if_pos rfl, one_mul, if_neg, star_zero, zero_mul]
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    · rw [if_neg h1, zero_mul, zero_mul]
  · simp

/-- **`Ξ` is natural**: its inner part carries the passages of the coarse classes of rows through
`Ȳ ⊗ Z ⊗ Y` to those through `Vᵛ V Vᵛ V`. -/
theorem xiInner_falseHomC : FalseHom (vCarrierC M) (transferAmbCarrierC M) (xiInnerC (charts := charts)) := by
  rw [xiInner_eqC]
  exact ((cornerURBar_falseHom M).falseKron ((FalseHom.of_homF M.chartR_hom).falseKron (cornerUR_falseHom M))).falseComp
    (FalseHom.of_homF ((Carrier.Hom.id M.Rv).kron (Carrier.Hom.assoc M.R1 M.Rv M.R1).adjoint))

theorem deltaTwo_eq_assocC : (deltaTwoC (q := q)) =
    (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ * (deltaMat q ⊗ₖ deltaMat q) := by
  ext ⟨a1, ⟨a2, ⟨a3, a4⟩⟩⟩ ⟨j1, j2⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a1, a2), (a3, a4))]
  · simp [deltaTwoC, kroneckerMap_apply, Carrier.assocMat, Matrix.conjTranspose_apply]
  · rintro ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ _ hne
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, star_zero, zero_mul]
    intro h; obtain ⟨h1, h2, h3⟩ := h; subst h1; subst h2; exact hne (by rw [h3])
  · simp

/-- **`δ ⊗ δ` is natural** from `A ⊗ A` into `Vᵛ V Vᵛ V`. -/
theorem deltaTwo_falseHomC : FalseHom (M.AR.tensor M.AR) (transferAmbCarrierC M) (deltaTwoC (q := q)) := by
  rw [deltaTwo_eq_assocC]
  exact FalseHom.of_homF ((M.copyRvR1_hom.kron M.copyRvR1_hom).comp (Carrier.Hom.assoc M.Rv M.R1 (M.Rv.tensor M.R1)).adjoint)

local instance vCoordDecEqC' (k : ℕ) : DecidableEq (VCoordC M k) :=
  inferInstanceAs (DecidableEq ((OF).Tup (listL k) ×
    (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport))))

theorem transferPlace_centralC (k : ℕ) (r : Fin k) (η : (OF).Tup (listL k) → ℂ) :
    (OF).frameProd (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) η =
      (OF).frameProd (listL k) η (placeOne (OF) (listL k) r charts.left.referenceClass) := by
  have h := placeOne_central (OF) (listL k) r charts.left.referenceClass M.flipsL
  funext z
  have e := congrFun (congrArg (· *ᵥ η) h) z
  simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
  simp only [CodeFamily.frameProd]
  calc ∑ x, ∑ y, (OF).frameMul (listL k) z (x, y) * (placeOne (OF) (listL k) r charts.left.referenceClass) x * η y
      = ∑ y, (∑ x, (OF).frameMul (listL k) z (x, y) *
          (placeOne (OF) (listL k) r charts.left.referenceClass) x) * η y := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ y, (∑ s, (OF).frameMul (listL k) z (y, s) *
          (placeOne (OF) (listL k) r charts.left.referenceClass) s) * η y := e
    _ = _ := by simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

theorem adjLeft_place_commC {Y : Type} [Fintype Y] [DecidableEq Y] (k : ℕ) (r : Fin k)
    (η : (OF).Tup (listL k) → ℂ) :
    adjLeft (Y := Y) (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
        adjLeft (Y := Y) (OF) (listL k) η =
      adjLeft (Y := Y) (OF) (listL k) η *
        adjLeft (Y := Y) (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) := by
  rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul,
    placeOne_central (OF) (listL k) r charts.left.referenceClass M.flipsL,
    listLeft_listRight_comm]

/-- **`ι` in factors**: `ι_𝒱 = (1 ⊗ Ξ_0^*) l(p) (1 ⊗ δ ⊗ δ)`. -/
theorem iotaV_factorC (k : ℕ) (r : Fin k) :
    transferIotaVC M k r = ((1 : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ) ⊗ₖ (xiInnerC (charts := charts))ᴴ) *
      (adjLeft (Y := Fin q × (Fin q × (Fin q × Fin q))) (OF) (listL k)
          (placeOne (OF) (listL k) r charts.left.referenceClass) *
        ((1 : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ) ⊗ₖ deltaTwoC (q := q))) := by
  rw [iotaV_eqC, ambEmbed_kronC, conjTranspose_kronecker, conjTranspose_one,
    adjLeft_grad (W := Fin q × (Fin q × (Fin q × Fin q))) (OF) (listL k) r (refCC M) M.flipsL, gradMat_iteC]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **`ι` carries the right action on `𝒥` to the right action on `𝒱`.** -/
theorem iotaV_rightC (k : ℕ) (r : Fin k) (η : (OF).Tup (listL k) → ℂ) :
    transferIotaVC M k r * adjRight (OF) (listL k) (M.AR.tensor M.AR) η =
      adjRight (OF) (listL k) (vCarrierC M) η * transferIotaVC M k r := by
  have h1 := adjRight_falseHom k _ _ _ (deltaTwo_falseHomC M) η
  have h2 := adjLeft_adjRight_comm (OF) (listL k) (transferAmbCarrierC M)
    (placeOne (OF) (listL k) r charts.left.referenceClass) η
  have h3 := adjRight_falseHom k _ _ _ (xiInner_falseHomC M).falseAdjoint η
  rw [iotaV_factorC, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc (adjLeft _ _ _), h2,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (adjRight _ _ _ η), h3]
  simp only [Matrix.mul_assoc]

/-- **`ι` carries the left action on `𝒥` to the left action on `𝒱`.** -/
theorem iotaV_leftC (k : ℕ) (r : Fin k) (η : (OF).Tup (listL k) → ℂ) :
    transferIotaVC M k r * adjLeft (Y := Fin q × Fin q) (OF) (listL k) η =
      adjLeft (Y := pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport)) (OF) (listL k) η *
        transferIotaVC M k r := by
  have h1 := adjLeft_kron_comm (listL k) (deltaTwoC (q := q)) (F := OF) η
  have h2 := adjLeft_place_commC M (Y := Fin q × (Fin q × (Fin q × Fin q))) k r η
  have h3 := adjLeft_kron_comm (listL k) (xiInnerC (charts := charts))ᴴ (F := OF) η
  rw [iotaV_factorC, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc (adjLeft _ _ _), h2,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (adjLeft _ _ η), h3]
  simp only [Matrix.mul_assoc]

theorem transferProj_leftC (k : ℕ) (r : Fin k) (η : (OF).Tup (listL k) → ℂ) :
    transferProjC M k r * adjLeft (Y := Fin q × Fin q) (OF) (listL k) η =
      adjLeft (Y := Fin q × Fin q) (OF) (listL k) η * transferProjC M k r := by
  have h2 := adjLeft_adjRight_comm (OF) (listL k) (M.AR.tensor M.AR) η
    (placeOne (OF) (listL k) r charts.left.referenceClass)
  rw [transferProjC, returnProj, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, adjLeft_place_commC M k r η,
    Matrix.mul_assoc]

theorem transferProj_rightC (k : ℕ) (r : Fin k) (η : (OF).Tup (listL k) → ℂ) :
    transferProjC M k r * adjRight (OF) (listL k) (M.AR.tensor M.AR) η =
      adjRight (OF) (listL k) (M.AR.tensor M.AR) η * transferProjC M k r := by
  have h2 := adjLeft_adjRight_comm (OF) (listL k) (M.AR.tensor M.AR)
    (placeOne (OF) (listL k) r charts.left.referenceClass) η
  rw [transferProjC, returnProj, Matrix.mul_assoc, ← adjRight_mul, ← transferPlace_centralC M k r, adjRight_mul,
    ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem passageBlock_smul'C {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] (κ : ℂ)
    (c : Matrix (X × D) (D × X) ℂ) (a b : D) : passageBlock (κ • c) a b = κ • passageBlock c a b := by
  ext x x'
  rfl

/-- **Lemma 15.36, the passage `c_𝒥` commutes with the two actions of the list algebra** on `𝒩 ⊗ A ⊗ A`. The
finite-type input is that of the range step. -/
theorem transferPass_actionsC (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    transferPass_actions_statementC M k r := by
  intro η a b
  have hR := transfer_range_stepC M k r hfin
  have hκ := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  have hBQ := (commutesPass_iff_block _ _ _).1 hR a b
  have hPι : transferProjC M k r * (transferIotaVC M k r)ᴴ = (transferIotaVC M k r)ᴴ := by
    have e := congrArg conjTranspose (iotaV_projC M k r)
    rwa [conjTranspose_mul, transferProj_selfAdjointC] at e
  have hblock : passageBlock (transferPassC M k r) a b = ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) ^ 2 •
      ((transferIotaVC M k r)ᴴ * passageBlock (transferAmbPassC M k) a b * transferIotaVC M k r) := by
    rw [transferPassC, passageBlock_smul'C, passageBlock_compressPass]
    rfl
  have key : ∀ (LJ : Matrix ((OF).Tup (listL k) × (Fin q × Fin q)) ((OF).Tup (listL k) × (Fin q × Fin q)) ℂ)
      (LV : Matrix (VCoordC M k) (VCoordC M k) ℂ), transferIotaVC M k r * LJ = LV * transferIotaVC M k r →
      passageBlock (transferAmbPassC M k) a b * LV = LV * passageBlock (transferAmbPassC M k) a b →
      transferProjC M k r * LJ = LJ * transferProjC M k r →
      passageBlock (transferPassC M k r) a b * LJ = LJ * passageBlock (transferPassC M k r) a b := by
    intro LJ LV hI hB hP
    rw [hblock, Matrix.smul_mul, Matrix.mul_smul,
      compress_comm hκ (iotaV_isometryC M k r) (rangeProj_eqC M k r) hBQ (rangeProj_mul_iotaVC M k r) hPι hI hB hP]
  refine ⟨key _ _ (iotaV_leftC M k r η) ?_ (transferProj_leftC M k r η),
    key _ _ (iotaV_rightC M k r η) ?_ (transferProj_rightC M k r η)⟩
  · rw [transferAmbPass_blockC, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  · rw [transferAmbPass_blockC]
    exact adjRight_falseHom k _ _ _ (vInnerPass_blocksC M a b) η

end Corner

end SymPlGH.Paper.Section15Steps
