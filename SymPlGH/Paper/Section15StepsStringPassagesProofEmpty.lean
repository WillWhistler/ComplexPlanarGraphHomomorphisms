module

public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsLiftsPlaces

/-!
# Section 15.11, Lemma 15.38 (7g): the empty string

The empty string returning to the place `p` is `p𝒩p`, the range of `l(p) r(p) = L_p ⊗ 1`; the fine classes
of rows pass it by the exchange with the lists, cut by `l(p) r(p)`.

* `returning_empty`: `l(p) r(p) = L_p ⊗ 1` on `𝒩 ⊗ ℂ`.
* `emptyPass`: the passage through the empty string; `emptyPass_onRange`, `emptyPass_actions`,
  `emptyPass_seed`: it is a passage on the range of `l(p) r(p)`, commutes with the two actions, and the
  seed `w̃_∅ = p` is transparent and not zero.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The empty string returning to `p`**: `l(p) r(p) = L_p ⊗ 1`. -/
theorem returning_empty :
    returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] =
      listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  have e : returnProj (OF) (listR k) (Carrier.unitC (OF)) (placeOne (OF) (listR k) r charts.right.referenceClass) = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [returnProj, adjRight_unitC, adjLeft, ← mul_kronecker_mul, Matrix.one_mul,
      ← placeOne_central (OF) (listR k) r _ M.flipsR, listLeft_pR_idem M k r]
  exact e

theorem returning_empty_herm :
    (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [])ᴴ =
      returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] := by
  have e : (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, listLeft_pR_herm M k r]
  rw [returning_empty M k r]
  exact e

theorem returning_empty_idem :
    returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] *
        returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] =
      returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] := by
  have e : (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [← mul_kronecker_mul, listLeft_pR_idem M k r, Matrix.one_mul]
  rw [returning_empty M k r]
  exact e

/-- The exchange of the fine classes of rows with the lists, on the empty string. -/
abbrev emptyLetterPass : Matrix (((OF).Tup (listR k) × Unit) × S) (S × ((OF).Tup (listR k) × Unit)) ℂ :=
  listPass (OF) (listR k) (coordinateCodeExchange (D := S) (X := Unit))

/-- **The passage of the fine classes of rows through the empty string returning to `p`.** -/
def emptyPass : Matrix (((OF).Tup (listR k) × strType q []) × S) (S × ((OF).Tup (listR k) × strType q [])) ℂ :=
  thetaPass 1 (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [])
    (emptyLetterPass M k)

theorem emptyLetterPass_block (a a' : S) :
    passageBlock (emptyLetterPass M k) a a' = if a = a' then 1 else 0 := by
  rw [passageBlock_listPass, coordinateCodeExchange_block]
  split_ifs <;> simp

theorem emptyLetterPass_comm (A : Matrix ((OF).Tup (listR k) × Unit) ((OF).Tup (listR k) × Unit) ℂ)
    (a a' : S) : passageBlock (emptyLetterPass M k) a a' * A = A * passageBlock (emptyLetterPass M k) a a' := by
  rw [emptyLetterPass_block]
  split_ifs <;> simp

theorem emptyTheta_data :
    ThetaData 1 (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [])
      (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [])
      (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) []) 1 := by
  have hh := returning_empty_herm M k r
  have hi := returning_empty_idem M k r
  refine ⟨one_ne_zero, star_one ℂ, by rw [hh, hi, one_smul], by rw [hh, hi, one_smul], hh, hi, hh, hi,
    conjTranspose_one, Matrix.mul_one _⟩

theorem emptyLetterPass_onRange : PassageOnRange 1 (emptyLetterPass M k) :=
  passageOnRange_one_of_blocks (listPass_magic _ _ (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
    (exchange_isPassage (pair := pair) (T := Unit))))

/-- **The passage through the empty string is a passage on the range of `l(p) r(p)`.** -/
theorem emptyPass_onRange :
    PassageOnRange (returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [])
      (emptyPass M k r) :=
  (emptyTheta_data M k r).onRange (emptyLetterPass_onRange M k)
    ((commutesPass_iff_block _ _ _).2 fun a a' => emptyLetterPass_comm M k _ a a')

/-- **The passage through the empty string commutes with the two actions.** -/
theorem emptyPass_actions (η : (OF).Tup (listR k) → ℂ) (a a' : S) :
    passageBlock (emptyPass M k r) a a' * adjLeft (OF) (listR k) η =
        adjLeft (OF) (listR k) η * passageBlock (emptyPass M k r) a a' ∧
      passageBlock (emptyPass M k r) a a' * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier []) η =
        adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier []) η * passageBlock (emptyPass M k r) a a' := by
  have h := emptyTheta_data M k r
  have hc := returning_comm (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) []
    (pR_central M k r) η
  exact ⟨h.actions_of_comm hc.1 hc.1.symm hc.1.symm (fun x y => emptyLetterPass_comm M k _ x y) a a',
    h.actions_of_comm hc.2 hc.2.symm hc.2.symm (fun x y => emptyLetterPass_comm M k _ x y) a a'⟩

/-- **The seed `w̃_∅ = p`**: it lies in `p𝒩p`, is not zero, and is transparent. -/
theorem emptyPass_seed :
    returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] *ᵥ
        stringSeed M k r [] = stringSeed M k r [] ∧
      stringSeed M k r [] ≠ 0 ∧ Transparent (emptyPass M k r) (stringSeed M k r []) := by
  have h := emptyTheta_data M k r
  have hv : returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) [] *ᵥ
      stringSeed M k r [] = stringSeed M k r [] := by
    have e : stringSeed M k r [] =
        tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (fun _ : Unit => (1 : ℂ)) := by
      funext ⟨z, u⟩
      simp [stringSeed, strSeed, Evaluation.Frames.tensorVec]
    have e2 : (listLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (fun _ : Unit => (1 : ℂ)) =
        tensorVec (placeOne (OF) (listR k) r charts.right.referenceClass) (fun _ : Unit => (1 : ℂ)) := by
      rw [kronecker_mulVec_tensorVec', listLeft_pR_mulVec M k r, Matrix.one_mulVec]
    rw [e, returning_empty M k r]
    exact e2
  refine ⟨hv, ?_, ?_⟩
  · intro h0
    apply pR_ne M k r
    funext z
    have := congrFun h0 (z, ())
    simpa [stringSeed, strSeed] using this
  · have ht : ∀ v : (OF).Tup (listR k) × Unit → ℂ, Transparent (emptyLetterPass M k) v := fun v a a' => by
      rw [emptyLetterPass_block]; split_ifs <;> simp
    have t := h.transparent hv (ht (stringSeed M k r []))
    rwa [hv] at t

end Corner

end SymPlGH.Paper.Section15Steps
