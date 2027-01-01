module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutAssoc
public import SymPlGH.Paper.Section15StepsLiftsRuleProductStrings

/-!
# Section 15.11, Lemma 15.46: the readouts of the strings multiply on the lifts

For the readouts `J_W` of the strings built letter by letter (`stringJ`), and lifts `Y₁`, `Y₂`, `Y₁₂` of `W₁`, `W₂`,
`W₁ W₂` with the identification `U` of the lift of the juxtaposition with the product of the lifts,
`J_{W₁ W₂} A_{W₁ W₂} = ε (J_{W₁} A_{W₁} ⊗ J_{W₂} A_{W₂}) U`, and so `J_{W₁ W₂} A = ε (J_{W₁} ⊗ J_{W₂})(1 ⊗ F_{W₂}) A` on
the encoding of every lift of `W₁ W₂`.

* `stringJ_encoding_append`, `stringJ_juxt_encoding`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The readout of a juxtaposition, on the encoding of a product lift, is the product of the realisations**:
`J_{W₁ W₂} A_{W₁ W₂} = ε (J_{W₁} A_{W₁} ⊗ J_{W₂} A_{W₂}) U`. -/
theorem stringJ_encoding_append (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L)) :
    ∀ (L₁ L₂ : List FineLetter) (Y₁ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₁)
      (Y₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₂)
      (Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (L₁ ++ L₂))
      (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ), IsProductLift Y₁ Y₂ Y₁₂ (stringJuxt d L₁ L₂) U →
      stringJ M d sort pc FP lam (L₁ ++ L₂) * liftEncoding Y₁₂ =
        strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂))
            (realPow (wordLen (L₁ ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
          (((stringJ M d sort pc FP lam L₁ * liftEncoding Y₁) ⊗ₖ (stringJ M d sort pc FP lam L₂ * liftEncoding Y₂)) * U)
  | [], L₂, Y₁, Y₂, Y₁₂, U, hU => by
    have h1 := juxtMat_encoding hpc (capRow M d sort pc lam) (stringJ M d sort pc FP lam L₂) Y₁ Y₂ Y₁₂ U hU
    have h2 := juxtMat_capRow_left hpc hgram hlam (stringJ M d sort pc FP lam L₂)
      (stringJ_adjLeft lam · L₂) Y₁₂
    dsimp only at h2
    exact h2.symm.trans h1
  | [l], [], Y₁, Y₂, Y₁₂, U, hU => by
    have h1 := juxtMat_encoding hpc (stringJ M d sort pc FP lam [l]) (capRow M d sort pc lam) Y₁ Y₂ Y₁₂ U hU
    rw [juxtMat_capRow_right hpc hgram hlam l (stringJ M d sort pc FP lam [l])
      (letterReadoutAt_adjRight M d sort pc l _)] at h1
    exact h1
  | [l], l' :: L, Y₁, Y₂, Y₁₂, U, hU =>
    juxtMat_encoding hpc (stringJ M d sort pc FP lam [l]) (stringJ M d sort pc FP lam (l' :: L)) Y₁ Y₂ Y₁₂ U hU
  | l :: l' :: L₁, L₂, Y₁, Y₂, Y₁₂, U, hU => by
    obtain ⟨Yl⟩ := hex [l]
    obtain ⟨YA⟩ := hex (l' :: L₁)
    obtain ⟨YAB⟩ := hex ((l' :: L₁) ++ L₂)
    obtain ⟨UlA, hlA⟩ := rule_L2_product_string hpc [l] (l' :: L₁) Yl YA Y₁
    obtain ⟨UAB, hAB⟩ := rule_L2_product_string hpc (l' :: L₁) L₂ YA Y₂ YAB
    obtain ⟨UlAB, hlAB⟩ := rule_L2_product_string hpc [l] ((l' :: L₁) ++ L₂) Yl YAB Y₁₂
    have IH := stringJ_encoding_append hpc hgram hlam hex (l' :: L₁) L₂ YA Y₂ YAB UAB hAB
    have e1 := juxtMat_encoding hpc (stringJ M d sort pc FP lam [l]) (stringJ M d sort pc FP lam ((l' :: L₁) ++ L₂))
      Yl YAB Y₁₂ UlAB hlAB
    have e2 := juxtMat_encoding hpc (stringJ M d sort pc FP lam [l]) (stringJ M d sort pc FP lam (l' :: L₁))
      Yl YA Y₁ UlA hlA
    have e1' : stringJ M d sort pc FP lam ((l :: l' :: L₁) ++ L₂) * liftEncoding Y₁₂ = _ := e1
    have e2' : stringJ M d sort pc FP lam (l :: l' :: L₁) * liftEncoding Y₁ = _ := e2
    rw [e1', IH, e2']
    exact triple_product _ _ _ _ _ _ _ _ _ _ _
      (strConcatTo_assoc' (M := M) (sort := sort) _ _ _ _ _ _ _ _ _ _)
      (productLift_assoc hpc hgram hlam hlA hAB hlAB hU)

/-- **The readout of a juxtaposition on the encoding of every lift**: `J_{W₁ W₂} A = ε (J_{W₁} ⊗ J_{W₂})(1 ⊗ F_{W₂}) A`
for every lift of `W₁ W₂`, the readouts built letter by letter. -/
theorem stringJ_juxt_encoding (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L))
    (L₁ L₂ : List FineLetter) (Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (L₁ ++ L₂)) :
    stringJ M d sort pc FP lam (L₁ ++ L₂) * liftEncoding Y₁₂ =
      juxtJ FP (stringJ M d sort pc FP lam) L₁ L₂ * liftEncoding Y₁₂ := by
  obtain ⟨Y₁⟩ := hex L₁
  obtain ⟨Y₂⟩ := hex L₂
  obtain ⟨U, hU⟩ := rule_L2_product_string hpc L₁ L₂ Y₁ Y₂ Y₁₂
  rw [stringJ_encoding_append hpc hgram hlam hex L₁ L₂ Y₁ Y₂ Y₁₂ U hU, juxtJ_eq_juxtMat,
    juxtMat_encoding hpc _ _ Y₁ Y₂ Y₁₂ U hU]

end SymPlGH.Paper.Section15Steps
