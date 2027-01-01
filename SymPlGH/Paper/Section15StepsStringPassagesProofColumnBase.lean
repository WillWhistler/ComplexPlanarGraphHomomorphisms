module

public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsColumnsStringPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the mirror strings of one letter

The two sides exchanged: the lists are those of the coarse classes of rows (`listL k`), `p = γ_𝔩(e_{rsup})`, and
the letters are the mirror legs `V_(R,-1)` (`true`) and `V_(R,1)` (`false`). For one letter the passage of the fine
classes of columns through the mirror string returning to `p` is the passage of the corner wire of the mirror leg
(Lemma 15.33 on the other side): `V_(R,-1)^p = p𝒩 ⊗ Y'`, read through `Θ_b = L_p ⊗ U'_b` from `𝒩 ⊗ Y'`
(`U'_true = Ū'_m`, `U'_false = U'_m`), passed by `1 ⊗ c'` (by `1 ⊗ c̄'` on `V_(R,1)`), carried across `Θ_b`.

* `legThetaColumn`, `legTheta_dataColumn`: `Θ_b Θ_b^* = l(p) r(p)` on `𝒩 ⊗ b` and `Θ_b^* Θ_b = l(p)`.
* `legPassColumn`; `legPass_onRangeColumn`, `legPass_actionsColumn`, `legPass_seedColumn`: a passage on the range
  of `l(p) r(p)` commuting with the two actions, with the transparent seed `w̃'_b`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (k : ℕ) (r : Fin k)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pL" => placeOne (OF) (listL k) r charts.left.referenceClass

/-- The isometry onto the corner wire of the mirror letter `b`: `Ū'_m` on `V_(R,-1)`, `U'_m` on `V_(R,1)`. -/
def legUColumn (b : Bool) : Matrix (Fin q) T' ℂ := cond b (cornerUR charts) ((cornerUR charts).map star)

/-- The projection onto the corner wire of the mirror letter `b`: `Z'` on `V_(R,-1)`, `Z'ᵀ` on `V_(R,1)`. -/
def legZColumn (b : Bool) : Matrix (Fin q) (Fin q) ℂ := cond b (cornerZR charts) (cornerZR charts)ᵀ

/-- The passage through the corner wire of the mirror letter `b`: `c'` on `Y'`, its mate `c̄'` on `Ȳ'`. -/
def legCColumn (b : Bool) : Matrix (T' × T') (T' × T') ℂ :=
  cond b (cornerPassC M) (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))

/-- The seed of the corner wire of the mirror letter `b`: `f_L` on `Y'`, `f̄_L` on `Ȳ'`. -/
def legWColumn (b : Bool) : T' → ℂ := cond b (cornerSeedR M) (star (cornerSeedR M))

include M in
theorem legU_isoColumn (b : Bool) : (legUColumn (charts := charts) b)ᴴ * legUColumn (charts := charts) b = 1 := by
  have h := cornerUR_iso M
  cases b
  · change ((cornerUR charts).map star)ᴴ * (cornerUR charts).map star = 1
    exact conjMap_isometry _ h
  · exact h

theorem legU_coisoColumn (b : Bool) :
    legUColumn (charts := charts) b * (legUColumn (charts := charts) b)ᴴ = legZColumn (charts := charts) b := by
  cases b
  · ext i j
    simp only [legUColumn, legZColumn, cond_false, cornerZR, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.transpose_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rfl

include M in
theorem legZ_UColumn (b : Bool) :
    legZColumn (charts := charts) b * legUColumn (charts := charts) b = legUColumn (charts := charts) b := by
  rw [← legU_coisoColumn, Matrix.mul_assoc, legU_isoColumn M, Matrix.mul_one]

include M in
/-- **The mirror string of one letter returning to `p`** is `L_p ⊗ Z'_b` on `𝒩 ⊗ b`. -/
theorem returnProj_legColumn (b : Bool) :
    returnProj (OF) (listL k) ((mirrorKindCharts M).legCarrier b) pL =
      listLeft (OF) (listL k) pL ⊗ₖ legZColumn (charts := charts) b := by
  have h := corner_wireR M k r
  cases b
  · exact h.2.2.2.2.1
  · exact h.2.1.1

include M r in
/-- **On the corner wire of the mirror leg the right action is the right multiplication of the lists.** -/
theorem adjRight_legColumn (b : Bool) (η : (OF).Tup (listL k) → ℂ) :
    adjRight (OF) (listL k) ((mirrorKindCharts M).legCarrier b) η *
        ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ legZColumn (charts := charts) b) =
      listRight (OF) (listL k) η ⊗ₖ legZColumn (charts := charts) b := by
  cases b
  · exact (corner_wireR M k r).2.2.2.2.2.1 η
  · exact ((corner_wireR M k r).2.1.2 η).1

include M in
theorem legC_blocksColumn (b : Bool) : CheckerboardBlockProjections (legCColumn M b) := by
  cases b
  · exact (corner_wireR M 1 0).2.2.2.2.2.2.1
  · exact (cornerPassR_laws M).1

include M in
theorem legW_transparentColumn (b : Bool) : Transparent (legCColumn M b) (legWColumn M b) := by
  cases b
  · exact (corner_wireR M 1 0).2.2.2.2.2.2.2
  · exact (cornerPassR_laws M).2.2.2.1

include M in
theorem legW_neColumn (b : Bool) : legWColumn M b ≠ 0 := by
  have h := (cornerPassR_laws M).2.2.2.2
  cases b
  · intro e
    apply h
    have e' := congrArg star e
    simpa [legWColumn] using e'
  · exact h

/-! ### The place projection -/

include M in
theorem listLeft_pRColumn :
    listLeft (OF) (listL k) pL = Matrix.diagonal fun z => if z r = charts.left.referenceClass then 1 else 0 :=
  placeOne_listLeft (OF) (listL k) r _ M.flipsL

include M in
theorem listLeft_pR_hermColumn : (listLeft (OF) (listL k) pL)ᴴ = listLeft (OF) (listL k) pL := by
  rw [listLeft_pRColumn M k r, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

include M in
theorem listLeft_pR_idemColumn : listLeft (OF) (listL k) pL * listLeft (OF) (listL k) pL = listLeft (OF) (listL k) pL := by
  rw [listLeft_pRColumn M k r, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  split_ifs <;> simp

include M in
theorem pR_centralColumn (η : (OF).Tup (listL k) → ℂ) :
    (OF).frameProd (listL k) pL η = (OF).frameProd (listL k) η pL := by
  have h := placeOne_central (OF) (listL k) r charts.left.referenceClass M.flipsL
  funext z
  have e := congrFun (congrArg (· *ᵥ η) h) z
  simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
  simp only [CodeFamily.frameProd]
  calc ∑ x, ∑ y, (OF).frameMul (listL k) z (x, y) * pL x * η y
      = ∑ y, (∑ x, (OF).frameMul (listL k) z (x, y) * pL x) * η y := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ y, (∑ s, (OF).frameMul (listL k) z (y, s) * pL s) * η y := e
    _ = _ := by simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

include M in
theorem pR_idemColumn : (OF).frameProd (listL k) pL pL = pL :=
  (frameProd_listGamma_placeOne (OF) (listL k) r _ _ M.flipsL).trans (if_pos rfl)

include M in
theorem listLeft_pR_mulVecColumn : listLeft (OF) (listL k) pL *ᵥ pL = pL :=
  (listLeft_mulVec (F := OF) (listL k) _ _).trans (pR_idemColumn M k r)

include M in
theorem pR_neColumn : pL ≠ 0 := by
  intro h
  let z' : (OF).Tup (listL k) := fun _ => charts.left.referenceClass
  have e2 := congrFun (congrFun (listLeft_pRColumn M k r) z') z'
  rw [Matrix.diagonal_apply_eq, if_pos rfl, h] at e2
  simp [listLeft, leftMulM] at e2

/-! ### The map `Θ_b` and the passage through `b^p` -/

/-- **`Θ_b = L_p ⊗ U'_b`**, from `𝒩 ⊗ Y'` (or `𝒩 ⊗ Ȳ'`) onto the mirror string of one letter returning to `p`. -/
def legThetaColumn (b : Bool) : Matrix (ListTupC M k × strType q [b]) (ListTupC M k × T') ℂ :=
  listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)

/-- **The passage of the fine classes of columns through the mirror string of one letter returning to `p`.** -/
def legPassColumn (b : Bool) :
    Matrix ((ListTupC M k × strType q [b]) × T') (T' × (ListTupC M k × strType q [b])) ℂ :=
  thetaPass 1 (legThetaColumn M k r b) (listPass (OF) (listL k) (legCColumn M b))

theorem returning_legColumn (b : Bool) :
    returning (mirrorKindCharts M) (listL k) pL [b] =
      listLeft (OF) (listL k) pL ⊗ₖ
        (strRightUnit (Fin q) * legZColumn (charts := charts) b * (strRightUnit (Fin q))ᴴ) := by
  have h := returnProj_hom (listL k) ((mirrorKindCharts M).legCarrier b)
    (((mirrorKindCharts M).legCarrier b).tensor (Carrier.unitC _)) (strRightUnit (Fin q))
    (hom_strRightUnit _) strRightUnit_coiso pL
  change returnProj (OF) (listL k) (((mirrorKindCharts M).legCarrier b).tensor (Carrier.unitC _)) pL = _
  rw [h, returnProj_legColumn M k r, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem legTheta_coisoColumn' (b : Bool) :
    (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) *
        (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b))ᴴ =
      listLeft (OF) (listL k) pL ⊗ₖ
        (strRightUnit (Fin q) * legZColumn (charts := charts) b * (strRightUnit (Fin q))ᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
    conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (strRightUnit (Fin q)), legU_coisoColumn]

theorem legTheta_coisoColumn (b : Bool) :
    legThetaColumn M k r b * (legThetaColumn M k r b)ᴴ = returning (mirrorKindCharts M) (listL k) pL [b] := by
  rw [returning_legColumn]
  exact legTheta_coisoColumn' M k r b

theorem legTheta_isoColumn' (b : Bool) :
    (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b))ᴴ *
        (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) =
      adjLeft (Y := T') (OF) (listL k) pL := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strRightUnit (Fin q))ᴴ, strRightUnit_iso,
    Matrix.one_mul, legU_isoColumn M]

theorem legTheta_isoColumn (b : Bool) :
    (legThetaColumn M k r b)ᴴ * legThetaColumn M k r b = adjLeft (Y := T') (OF) (listL k) pL :=
  legTheta_isoColumn' M k r b

theorem legTheta_mul_EColumn' (b : Bool) :
    (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) *
        adjLeft (Y := T') (OF) (listL k) pL =
      listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b) := by
  rw [adjLeft, ← mul_kronecker_mul, listLeft_pR_idemColumn M k r, Matrix.mul_one]

theorem legTheta_mul_EColumn (b : Bool) :
    legThetaColumn M k r b * adjLeft (Y := T') (OF) (listL k) pL = legThetaColumn M k r b :=
  legTheta_mul_EColumn' M k r b

/-- **The data of the step for one mirror letter**: `Θ_b Θ_b^* = l(p) r(p)`, `Θ_b^* Θ_b = l(p)`. -/
theorem legTheta_dataColumn (b : Bool) :
    ThetaData 1 (legThetaColumn M k r b) (returning (mirrorKindCharts M) (listL k) pL [b])
      (adjLeft (Y := T') (OF) (listL k) pL) 1 := by
  have hE : (adjLeft (Y := T') (OF) (listL k) pL)ᴴ = adjLeft (Y := T') (OF) (listL k) pL := by
    rw [adjLeft, conjTranspose_kronecker, conjTranspose_one, listLeft_pR_hermColumn M k r]
  refine ⟨one_ne_zero, star_one ℂ, by rw [one_smul, legTheta_coisoColumn], by rw [one_smul, legTheta_isoColumn],
    ?_, ?_, hE, ?_, conjTranspose_one, Matrix.mul_one _⟩
  · rw [← legTheta_coisoColumn, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [← legTheta_coisoColumn, Matrix.mul_assoc, ← Matrix.mul_assoc (legThetaColumn M k r b)ᴴ,
      legTheta_isoColumn, ← Matrix.mul_assoc, legTheta_mul_EColumn]
  · rw [adjLeft, ← mul_kronecker_mul, listLeft_pR_idemColumn M k r, Matrix.mul_one]

theorem listPass_legC_onRangeColumn (b : Bool) :
    PassageOnRange (1 : Matrix (ListTupC M k × T') _ ℂ) (listPass (OF) (listL k) (legCColumn M b)) :=
  passageOnRange_one_of_blocks (listPass_magic _ _ (legC_blocksColumn M b))

theorem listPass_legC_commColumn (b : Bool) (A : Matrix (ListTupC M k) (ListTupC M k) ℂ) (a a' : T') :
    passageBlock (listPass (OF) (listL k) (legCColumn M b)) a a' * (A ⊗ₖ (1 : Matrix T' T' ℂ)) =
      (A ⊗ₖ (1 : Matrix T' T' ℂ)) * passageBlock (listPass (OF) (listL k) (legCColumn M b)) a a' := by
  rw [passageBlock_listPass, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem listPass_legC_commEColumn (b : Bool) :
    CommutesPass (listPass (OF) (listL k) (legCColumn M b)) (listPass (OF) (listL k) (legCColumn M b))
      (adjLeft (Y := T') (OF) (listL k) pL) :=
  (commutesPass_iff_block _ _ _).2 fun a a' => listPass_legC_commColumn M k b _ a a'

/-- **The passage through the mirror letter `b^p` is a passage on the range of `l(p) r(p)`.** -/
theorem legPass_onRangeColumn (b : Bool) :
    PassageOnRange (returning (mirrorKindCharts M) (listL k) pL [b]) (legPassColumn M k r b) :=
  (legTheta_dataColumn M k r b).onRange (listPass_legC_onRangeColumn M k b) (listPass_legC_commEColumn M k r b)

/-- **`Θ_b` commutes with the passages.** -/
theorem legPass_commutesColumn (b : Bool) :
    CommutesPass (listPass (OF) (listL k) (legCColumn M b)) (legPassColumn M k r b) (legThetaColumn M k r b) :=
  (legTheta_dataColumn M k r b).commutes (listPass_legC_commEColumn M k r b)

/-! ### The two actions -/

theorem legTheta_adjRightColumn' (b : Bool) (η : (OF).Tup (listL k) → ℂ) :
    adjRight (OF) (listL k) (((mirrorKindCharts M).legCarrier b).tensor (Carrier.unitC _)) η *
        (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) =
      (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) *
        (listRight (OF) (listL k) η ⊗ₖ (1 : Matrix T' T' ℂ)) := by
  have hh := adjRight_carrierHom (listL k) ((mirrorKindCharts M).legCarrier b)
    (((mirrorKindCharts M).legCarrier b).tensor (Carrier.unitC _)) (strRightUnit (Fin q)) (hom_strRightUnit _) η
  have split : listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b) =
      ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ strRightUnit (Fin q)) *
        ((1 : Matrix ((OF).Tup (listL k)) _ ℂ) ⊗ₖ legZColumn (charts := charts) b) *
          (listLeft (OF) (listL k) pL ⊗ₖ legUColumn (charts := charts) b) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc,
      legZ_UColumn M]
  rw [split, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hh, Matrix.mul_assoc _ (adjRight _ _ _ η),
    adjRight_legColumn M k r]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, legZ_UColumn M]
  rw [listLeft_listRight_comm]

theorem legTheta_adjLeftColumn' (b : Bool) (η : (OF).Tup (listL k) → ℂ) :
    adjLeft (OF) (listL k) η *
        (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) =
      (listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)) *
        (listLeft (OF) (listL k) η ⊗ₖ (1 : Matrix T' T' ℂ)) := by
  rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    placeOne_central (OF) (listL k) r _ M.flipsL, listLeft_listRight_comm]

/-- **The passage through the mirror letter `b^p` commutes with the two actions of the list algebra.** -/
theorem legPass_actionsColumn (b : Bool) (η : (OF).Tup (listL k) → ℂ) (a a' : T') :
    passageBlock (legPassColumn M k r b) a a' * adjLeft (OF) (listL k) η =
        adjLeft (OF) (listL k) η * passageBlock (legPassColumn M k r b) a a' ∧
      passageBlock (legPassColumn M k r b) a a' * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier [b]) η =
        adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier [b]) η * passageBlock (legPassColumn M k r b) a a' := by
  have h := legTheta_dataColumn M k r b
  have cen := pR_centralColumn M k r
  have hgE : ∀ A : Matrix ((OF).Tup (listL k)) ((OF).Tup (listL k)) ℂ,
      A * listLeft (OF) (listL k) pL = listLeft (OF) (listL k) pL * A →
      (A ⊗ₖ (1 : Matrix T' T' ℂ)) * adjLeft (Y := T') (OF) (listL k) pL =
        adjLeft (Y := T') (OF) (listL k) pL * (A ⊗ₖ (1 : Matrix T' T' ℂ)) := by
    intro A hA
    rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, hA]
  constructor
  · refine h.actions_of_comm ((legTheta_adjLeftColumn' M k r b η).symm)
      ((returning_comm (mirrorKindCharts M) (listL k) pL [b] cen η).1.symm) (hgE _ ?_)
      (fun x y => listPass_legC_commColumn M k b _ x y) a a'
    rw [placeOne_central (OF) (listL k) r _ M.flipsL, listLeft_listRight_comm]
  · refine h.actions_of_comm ((legTheta_adjRightColumn' M k r b η).symm)
      ((returning_comm (mirrorKindCharts M) (listL k) pL [b] cen η).2.symm) (hgE _ ?_)
      (fun x y => listPass_legC_commColumn M k b _ x y) a a'
    exact (listLeft_listRight_comm _ _ _ _).symm

/-! ### The seed -/

theorem legSeed_eqColumn (b : Bool) :
    stringSeedC M k r [b] = legThetaColumn M k r b *ᵥ tensorVec pL (legWColumn M b) := by
  have e : legThetaColumn M k r b *ᵥ tensorVec pL (legWColumn M b) =
      tensorVec (listLeft (OF) (listL k) pL *ᵥ pL)
        ((strRightUnit (Fin q) * legUColumn (charts := charts) b) *ᵥ legWColumn M b) :=
    kronecker_mulVec_tensorVec' _ _ _ _
  rw [e, listLeft_pR_mulVecColumn M k r]
  funext ⟨z, y, u⟩
  simp only [stringSeedC, mirrorSeedAt, mirrorStrSeed, Evaluation.Frames.tensorVec, mul_one]
  congr 1
  rw [← Matrix.mulVec_mulVec]
  erw [strRightUnit_mulVec]
  cases b
  · simp [legUColumn, legWColumn, mirrorLegSeed, cornerUR, cornerSeedR, Matrix.mulVec, dotProduct, star_sum]
  · rfl

theorem legW_tensor_EColumn (b : Bool) :
    adjLeft (Y := T') (OF) (listL k) pL *ᵥ tensorVec pL (legWColumn M b) = tensorVec pL (legWColumn M b) := by
  rw [adjLeft, kronecker_mulVec_tensorVec', listLeft_pR_mulVecColumn M k r, Matrix.one_mulVec]

theorem legW_tensor_transparentColumn (b : Bool) :
    Transparent (listPass (OF) (listL k) (legCColumn M b)) (tensorVec pL (legWColumn M b)) := by
  intro a a'
  rw [passageBlock_listPass, kronecker_mulVec_tensorVec', Matrix.one_mulVec, legW_transparentColumn M b a a']
  split_ifs
  · rfl
  · funext x; simp [Evaluation.Frames.tensorVec]

/-- **The seed `w̃'_b = p ⊗ w̃'` (`p ⊗ w̃̄'`)**: it lies in `b^p`, is not zero, and is transparent. -/
theorem legPass_seedColumn (b : Bool) :
    returning (mirrorKindCharts M) (listL k) pL [b] *ᵥ stringSeedC M k r [b] = stringSeedC M k r [b] ∧
      stringSeedC M k r [b] ≠ 0 ∧ Transparent (legPassColumn M k r b) (stringSeedC M k r [b]) := by
  have h := legTheta_dataColumn M k r b
  have hv := legW_tensor_EColumn M k r b
  rw [legSeed_eqColumn]
  refine ⟨?_, ?_, h.transparent hv (legW_tensor_transparentColumn M k r b)⟩
  · rw [← legTheta_coisoColumn, Matrix.mulVec_mulVec, Matrix.mul_assoc, legTheta_isoColumn, legTheta_mul_EColumn]
  · intro h0
    have e := congrArg (fun v => (legThetaColumn M k r b)ᴴ *ᵥ v) h0
    simp only [Matrix.mulVec_mulVec, legTheta_isoColumn, hv, Matrix.mulVec_zero] at e
    have hp := pR_neColumn M k r
    have hw := legW_neColumn M b
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hp
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hw
    have := congrFun e (z, s)
    simp only [Evaluation.Frames.tensorVec, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact hz h1
    · exact hs h1

end Corner

end SymPlGH.Paper.Section15Steps
