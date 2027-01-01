module

public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnBase
public import SymPlGH.Paper.Section15StepsStringPassagesProofEmpty
public import SymPlGH.Paper.Section15StepsColumnsTransferIota

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the empty mirror string

The empty mirror string returning to the place `p = γ_𝔩(e_{rsup})` is `p𝒩p`, the range of `l(p) r(p) = L_p ⊗ 1`;
the fine classes of columns pass it by the exchange with the lists of the coarse classes of rows, cut by
`l(p) r(p)`.

* `returning_emptyColumn`: `l(p) r(p) = L_p ⊗ 1` on `𝒩 ⊗ ℂ`.
* `emptyPassColumn`: the passage through the empty mirror string; `emptyPass_onRangeColumn`,
  `emptyPass_actionsColumn`, `emptyPass_seedColumn`: it is a passage on the range of `l(p) r(p)`, commutes with
  the two actions, and the seed `w̃'_∅ = p` is transparent and not zero.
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

/-- **The empty mirror string returning to `p`**: `l(p) r(p) = L_p ⊗ 1`. -/
theorem returning_emptyColumn :
    returning (mirrorKindCharts M) (listL k) pL [] = listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e : returnProj (OF) (listL k) (Carrier.unitC (OF)) pL =
      listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [returnProj, adjRight_unitC, adjLeft, ← mul_kronecker_mul, Matrix.one_mul,
      ← placeOne_central (OF) (listL k) r _ M.flipsL, listLeft_pR_idemColumn M k r]
  exact e

theorem returning_empty_hermColumn :
    (returning (mirrorKindCharts M) (listL k) pL [])ᴴ = returning (mirrorKindCharts M) (listL k) pL [] := by
  have e : (listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ =
      listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, listLeft_pR_hermColumn M k r]
  rw [returning_emptyColumn M k r]
  exact e

theorem returning_empty_idemColumn :
    returning (mirrorKindCharts M) (listL k) pL [] * returning (mirrorKindCharts M) (listL k) pL [] =
      returning (mirrorKindCharts M) (listL k) pL [] := by
  have e : (listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
        listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [← mul_kronecker_mul, listLeft_pR_idemColumn M k r, Matrix.one_mul]
  rw [returning_emptyColumn M k r]
  exact e

/-- The exchange of the fine classes of columns with the lists, on the empty mirror string. -/
abbrev emptyLetterPassColumn : Matrix (((OF).Tup (listL k) × Unit) × T') (T' × ((OF).Tup (listL k) × Unit)) ℂ :=
  listPass (OF) (listL k) (coordinateCodeExchange (D := T') (X := Unit))

/-- **The passage of the fine classes of columns through the empty mirror string returning to `p`.** -/
def emptyPassColumn :
    Matrix (((OF).Tup (listL k) × strType q []) × T') (T' × ((OF).Tup (listL k) × strType q [])) ℂ :=
  thetaPass 1 (returning (mirrorKindCharts M) (listL k) pL []) (emptyLetterPassColumn M k)

theorem emptyLetterPass_blockColumn (a a' : T') :
    passageBlock (emptyLetterPassColumn M k) a a' = if a = a' then 1 else 0 := by
  rw [passageBlock_listPass, coordinateCodeExchange_block]
  split_ifs <;> simp

theorem emptyLetterPass_commColumn (A : Matrix ((OF).Tup (listL k) × Unit) ((OF).Tup (listL k) × Unit) ℂ)
    (a a' : T') :
    passageBlock (emptyLetterPassColumn M k) a a' * A = A * passageBlock (emptyLetterPassColumn M k) a a' := by
  rw [emptyLetterPass_blockColumn]
  split_ifs <;> simp

theorem emptyTheta_dataColumn :
    ThetaData 1 (returning (mirrorKindCharts M) (listL k) pL []) (returning (mirrorKindCharts M) (listL k) pL [])
      (returning (mirrorKindCharts M) (listL k) pL []) 1 := by
  have hh := returning_empty_hermColumn M k r
  have hi := returning_empty_idemColumn M k r
  refine ⟨one_ne_zero, star_one ℂ, by rw [hh, hi, one_smul], by rw [hh, hi, one_smul], hh, hi, hh, hi,
    conjTranspose_one, Matrix.mul_one _⟩

theorem emptyLetterPass_onRangeColumn : PassageOnRange 1 (emptyLetterPassColumn M k) :=
  passageOnRange_one_of_blocks (listPass_magic _ _ (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
    (exchange_isPassageC (pair := pair) (T := Unit))))

/-- **The passage through the empty mirror string is a passage on the range of `l(p) r(p)`.** -/
theorem emptyPass_onRangeColumn :
    PassageOnRange (returning (mirrorKindCharts M) (listL k) pL []) (emptyPassColumn M k r) :=
  (emptyTheta_dataColumn M k r).onRange (emptyLetterPass_onRangeColumn M k)
    ((commutesPass_iff_block _ _ _).2 fun a a' => emptyLetterPass_commColumn M k _ a a')

/-- **The passage through the empty mirror string commutes with the two actions.** -/
theorem emptyPass_actionsColumn (η : (OF).Tup (listL k) → ℂ) (a a' : T') :
    passageBlock (emptyPassColumn M k r) a a' * adjLeft (OF) (listL k) η =
        adjLeft (OF) (listL k) η * passageBlock (emptyPassColumn M k r) a a' ∧
      passageBlock (emptyPassColumn M k r) a a' * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier []) η =
        adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier []) η * passageBlock (emptyPassColumn M k r) a a' := by
  have h := emptyTheta_dataColumn M k r
  have hc := returning_comm (mirrorKindCharts M) (listL k) pL [] (pR_centralColumn M k r) η
  exact ⟨h.actions_of_comm hc.1 hc.1.symm hc.1.symm (fun x y => emptyLetterPass_commColumn M k _ x y) a a',
    h.actions_of_comm hc.2 hc.2.symm hc.2.symm (fun x y => emptyLetterPass_commColumn M k _ x y) a a'⟩

/-- **The seed `w̃'_∅ = p`**: it lies in `p𝒩p`, is not zero, and is transparent. -/
theorem emptyPass_seedColumn :
    returning (mirrorKindCharts M) (listL k) pL [] *ᵥ stringSeedC M k r [] = stringSeedC M k r [] ∧
      stringSeedC M k r [] ≠ 0 ∧ Transparent (emptyPassColumn M k r) (stringSeedC M k r []) := by
  have h := emptyTheta_dataColumn M k r
  have hv : returning (mirrorKindCharts M) (listL k) pL [] *ᵥ stringSeedC M k r [] = stringSeedC M k r [] := by
    have e : stringSeedC M k r [] = tensorVec pL (fun _ : Unit => (1 : ℂ)) := by
      funext ⟨z, u⟩
      simp [stringSeedC, mirrorSeedAt, mirrorStrSeed, Evaluation.Frames.tensorVec]
    have e2 : (listLeft (OF) (listL k) pL ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ tensorVec pL (fun _ : Unit => (1 : ℂ)) =
        tensorVec pL (fun _ : Unit => (1 : ℂ)) := by
      rw [kronecker_mulVec_tensorVec', listLeft_pR_mulVecColumn M k r, Matrix.one_mulVec]
    rw [e, returning_emptyColumn M k r]
    exact e2
  refine ⟨hv, ?_, ?_⟩
  · intro h0
    apply pR_neColumn M k r
    funext z
    have := congrFun h0 (z, ())
    simpa [stringSeedC, mirrorSeedAt, mirrorStrSeed] using this
  · have ht : ∀ v : (OF).Tup (listL k) × Unit → ℂ, Transparent (emptyLetterPassColumn M k) v := fun v a a' => by
      rw [emptyLetterPass_blockColumn]; split_ifs <;> simp
    have t := h.transparent hv (ht (stringSeedC M k r []))
    rwa [hv] at t

end Corner

end SymPlGH.Paper.Section15Steps
