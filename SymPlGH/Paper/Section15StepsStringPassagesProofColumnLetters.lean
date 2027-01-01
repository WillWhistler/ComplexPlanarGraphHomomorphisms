module

public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnBase
public import SymPlGH.Paper.Section15StepsStringPassagesProofLetters
public import SymPlGH.Paper.Section15StepsColumnsSquares

/-!
# Section 15.11, Lemma 15.39 (7g (ii) on the other side) for one mirror letter

The actions of the fine classes of columns on the first and the last letter of a mirror string commute with the
passages. For one letter they are the actions `ȷ'(d)` on the corner wire of the mirror leg (Lemma 15.34 on the other
side, the squares with the self-passage `σ'`), carried by the lists and across `Θ_b`.

* `legJColumn`: the action of a fine class of columns on the corner wire of the mirror letter `b`;
* `legPass_firstColumn`, `legPass_lastColumn`: 7g (ii) on the other side for one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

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

/-- The action of a fine class of columns on the corner wire of the mirror letter `b`: `ȷ'(e_ψ)` on `Y'`,
`ȷ'(e_ψ)‾` on `Ȳ'`. -/
def legJColumn (b : Bool) (ψ : T') : Matrix T' T' ℂ := cond b (cornerJR charts ψ) (cornerJDualR (charts := charts) ψ)

include M in
/-- **The fine class compressed by `U'_b`**: `U'_b^* P_ψ = ȷ'_b(ψ) U'_b^*`. -/
theorem legU_adj_legColActionColumn (b : Bool) (ψ : T') :
    (legUColumn (charts := charts) b)ᴴ * legColAction (charts := charts) ψ =
      legJColumn (charts := charts) b ψ * (legUColumn (charts := charts) b)ᴴ := by
  cases b
  · exact sourceBar_classDiagonalC M ψ
  · exact source_classDiagonalC M ψ

include M in
theorem legJ_eqColumn (b : Bool) (ψ : T') :
    legJColumn (charts := charts) b ψ = (legUColumn (charts := charts) b)ᴴ * legColAction (charts := charts) ψ *
      legUColumn (charts := charts) b := by
  rw [legU_adj_legColActionColumn M, Matrix.mul_assoc, legU_isoColumn M, Matrix.mul_one]

include M in
theorem legColAction_legZColumn (b : Bool) (ψ : T') :
    legColAction (charts := charts) ψ * legZColumn (charts := charts) b =
      legZColumn (charts := charts) b * legColAction (charts := charts) ψ := by
  cases b
  · have h := legColAction_comm_Rv M charts.left.referenceClass charts.left.referenceClass ψ
    rw [(cornerProjR_block_dual M).1] at h
    exact h.symm
  · have h := legColAction_comm_R1 M charts.left.referenceClass charts.left.referenceClass ψ
    rw [(cornerProjR_block M).1] at h
    exact h.symm

include M in
/-- **The fine class acts on the corner wire through `U'_b`**: `P_ψ U'_b = U'_b ȷ'_b(ψ)`. -/
theorem legColAction_legUColumn (b : Bool) (ψ : T') :
    legColAction (charts := charts) ψ * legUColumn (charts := charts) b =
      legUColumn (charts := charts) b * legJColumn (charts := charts) b ψ := by
  rw [legJ_eqColumn M, ← Matrix.mul_assoc, ← Matrix.mul_assoc, legU_coisoColumn, ← legColAction_legZColumn M,
    Matrix.mul_assoc, legZ_UColumn M]

theorem legC_firstColumn (b : Bool) :
    CommutesPass (successiveCarrierPassage (fineSelfR M) (listPass (OF) (listL k) (legCColumn M b)))
      (listPass (OF) (listL k) (legCColumn M b))
      (listActLeft (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b)) := by
  cases b
  · exact listPass_actLeft _ _ (dual_actions_commutesPassR M).1
  · exact listPass_actLeft _ _ (corner_actions_commutesPassR M).1

theorem legC_lastColumn (b : Bool) :
    CommutesPass (successiveCarrierPassage (listPass (OF) (listL k) (legCColumn M b)) (fineSelfR M))
      (listPass (OF) (listL k) (legCColumn M b))
      (listActRight (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b)) := by
  cases b
  · exact listPass_actRight _ _ (dual_actions_commutesPassR M).2
  · exact listPass_actRight _ _ (corner_actions_commutesPassR M).2

/-- The action of a fine class of columns on a mirror letter, read on `V_(R,∓1) ⊗ ℂ`. -/
abbrev legColUnitColumn (ψ : T') : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  strRightUnit (Fin q) * legColAction (charts := charts) ψ * (strRightUnit (Fin q))ᴴ

theorem legColUnit_applyColumn (ψ : T') (y y' : Fin q) (u u' : Unit) :
    legColUnitColumn (charts := charts) ψ (y, u) (y', u') =
      if y = y' then (if (charts.left.row y).2 = ψ then 1 else 0) else 0 := by
  cases u; cases u'
  simp [legColUnitColumn, strRightUnit, legColAction, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : y = y' <;> simp [h]

theorem firstLetterAction_nilColumn (b : Bool) :
    firstLetterActionC M k b [] = listActLeft (G := (OF).Tup (listL k)) (legColUnitColumn (charts := charts)) := by
  ext ⟨z, y, u⟩ ⟨φ, l, y', u'⟩
  cases u; cases u'
  simp [firstLetterActionC, legColUnitColumn, strRightUnit, legColAction, Matrix.mul_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  rw [listActLeft]
  erw [Matrix.of_apply, legColUnit_applyColumn]
  by_cases h1 : z = l <;> by_cases h2 : y = y' <;> by_cases h3 : (charts.left.row y).2 = φ <;>
    simp_all <;> rfl

/-- The action on the last letter of a mirror string of one letter. -/
def lastAct1Column (b : Bool) :
    Matrix ((OF).Tup (listL k) × strType q [b]) (((OF).Tup (listL k) × strType q [b]) × T') ℂ :=
  lastLetterActionC M k [] b

theorem lastLetterAction_nilColumn (b : Bool) :
    lastAct1Column M k b = listActRight (G := (OF).Tup (listL k)) (legColUnitColumn (charts := charts)) := by
  ext ⟨z, y, u⟩ ⟨⟨l, y', u'⟩, φ⟩
  cases u; cases u'
  change (if z = l then 1 else 0) * (if (() : Unit) = () then 1 else 0) * legColAction (charts := charts) φ y y' = _
  rw [listActRight]
  erw [Matrix.of_apply, legColUnit_applyColumn]
  simp only [legColAction, Matrix.diagonal_apply]
  by_cases h1 : z = l <;> by_cases h2 : y = y' <;> by_cases h3 : (charts.left.row y).2 = φ <;>
    simp_all

include M in
theorem legColUnit_thetaColumn (b : Bool) (ψ : T') :
    legColUnitColumn (charts := charts) ψ * (strRightUnit (Fin q) * legUColumn (charts := charts) b) =
      (strRightUnit (Fin q) * legUColumn (charts := charts) b) * legJColumn (charts := charts) b ψ := by
  rw [legColUnitColumn, Matrix.mul_assoc, ← Matrix.mul_assoc (strRightUnit (Fin q))ᴴ, strRightUnit_iso,
    Matrix.one_mul, Matrix.mul_assoc, legColAction_legUColumn M, ← Matrix.mul_assoc]

include M in
theorem legColUnit_theta_adjColumn (b : Bool) (ψ : T') :
    legJColumn (charts := charts) b ψ * (strRightUnit (Fin q) * legUColumn (charts := charts) b)ᴴ =
      (strRightUnit (Fin q) * legUColumn (charts := charts) b)ᴴ * legColUnitColumn (charts := charts) ψ := by
  calc legJColumn (charts := charts) b ψ * (strRightUnit (Fin q) * legUColumn (charts := charts) b)ᴴ
      = legJColumn (charts := charts) b ψ * (legUColumn (charts := charts) b)ᴴ * (strRightUnit (Fin q))ᴴ := by
        rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = (legUColumn (charts := charts) b)ᴴ * legColAction (charts := charts) ψ * (strRightUnit (Fin q))ᴴ := by
        rw [← legU_adj_legColActionColumn M]
    _ = (legUColumn (charts := charts) b)ᴴ * ((strRightUnit (Fin q))ᴴ * strRightUnit (Fin q)) *
          legColAction (charts := charts) ψ * (strRightUnit (Fin q))ᴴ := by
        rw [strRightUnit_iso, Matrix.mul_one]
    _ = _ := by rw [legColUnitColumn, conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem legTheta_adj_eqColumn (b : Bool) :
    (legThetaColumn M k r b)ᴴ =
      listLeft (OF) (listL k) pL ⊗ₖ (strRightUnit (Fin q) * legUColumn (charts := charts) b)ᴴ := by
  have e := conjTranspose_kronecker (listLeft (OF) (listL k) pL)
    (strRightUnit (Fin q) * legUColumn (charts := charts) b)
  rw [listLeft_pR_hermColumn M k r] at e
  exact e

/-- **7g (ii) on the other side for one letter, the first letter**: `c_b (1 ⊗ a) = (a ⊗ 1) c_{D_R b}`. -/
theorem legPass_firstColumn (b : Bool) :
    legPassColumn M k r b * ((1 : Matrix T' T' ℂ) ⊗ₖ firstLetterActionC M k b []) =
      (firstLetterActionC M k b [] ⊗ₖ (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (fineSelfR M) (legPassColumn M k r b) := by
  have ha : firstLetterActionC M k b [] * ((1 : Matrix T' T' ℂ) ⊗ₖ legThetaColumn M k r b) =
      legThetaColumn M k r b * listActLeft (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b) := by
    rw [firstLetterAction_nilColumn]
    exact listActLeft_kron _ _ _ _ (legColUnit_thetaColumn M b)
  have ha' : (legThetaColumn M k r b)ᴴ * firstLetterActionC M k b [] =
      listActLeft (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b) *
        ((1 : Matrix T' T' ℂ) ⊗ₖ (legThetaColumn M k r b)ᴴ) := by
    rw [firstLetterAction_nilColumn, legTheta_adj_eqColumn]
    exact (listActLeft_kron _ _ _ _ (legColUnit_theta_adjColumn M b)).symm
  exact (legTheta_dataColumn M k r b).first_letter (fineSelfR M) ha ha' (legC_firstColumn M k b)

/-- **7g (ii) on the other side for one letter, the last letter**: `c_b (1 ⊗ a') = (a' ⊗ 1) c_{b D_R}`. -/
theorem legPass_lastColumn (b : Bool) :
    legPassColumn M k r b * ((1 : Matrix T' T' ℂ) ⊗ₖ lastAct1Column M k b) =
      (lastAct1Column M k b ⊗ₖ (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (legPassColumn M k r b) (fineSelfR M) := by
  have ha : lastAct1Column M k b * (legThetaColumn M k r b ⊗ₖ (1 : Matrix T' T' ℂ)) =
      legThetaColumn M k r b * listActRight (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b) := by
    rw [lastLetterAction_nilColumn]
    exact listActRight_kron _ _ _ _ (legColUnit_thetaColumn M b)
  have ha' : (legThetaColumn M k r b)ᴴ * lastAct1Column M k b =
      listActRight (G := (OF).Tup (listL k)) (legJColumn (charts := charts) b) *
        ((legThetaColumn M k r b)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) := by
    rw [lastLetterAction_nilColumn, legTheta_adj_eqColumn]
    exact (listActRight_kron _ _ _ _ (legColUnit_theta_adjColumn M b)).symm
  exact (legTheta_dataColumn M k r b).last_letter (fineSelfR M) ha ha' (legC_lastColumn M k b)

end Corner

end SymPlGH.Paper.Section15Steps
