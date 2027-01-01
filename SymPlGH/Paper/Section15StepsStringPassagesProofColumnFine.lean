module

public import SymPlGH.Paper.Section15StepsStringPassagesProofFine
public import SymPlGH.Paper.Section15StepsColumnsStringPassages
public import SymPlGH.Paper.Section15StepsColumnsTransferRange

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the fine tests at the two junctions of mirror strings

The two sides exchanged: the source of the gluing map `Θ_{S,S'}` of mirror strings is `S^p ⊗ 𝒥' ⊗ S'^p` with the
lists of the coarse classes of rows adjoined, passed by `c = c_S c_𝒥' c_{S'}`. Its Gram matrix `Θ^* Θ` is built
from the cuts `P`, the balancing projections `B₁₂`, `B₂₃` of the products over `𝒩`, and the fine tests `K₁`, `K₂`
of the fine classes of columns at the two junctions; each of them commutes with `c`, by the generic laws of the
fine tests (`fineTest_comm`) and the self-passage `σ'` of the fine classes of columns.

* `fineSelf_hermColumn`: the blocks of `σ'` are Hermitian.
* `gluingSource_commutesColumn`: `P B₁₂ B₂₃ K₁ K₂ P` commutes with the passage of the source of `Θ_{S,S'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "T'" => pair.leftSupport

/-- The blocks of the self-passage `σ'` of the fine classes of columns are Hermitian. -/
theorem fineSelf_hermColumn (a b : T') : (passageBlock (fineSelfR M) a b)ᴴ = passageBlock (fineSelfR M) a b :=
  ((fineSelfR_magic M).hermitian a b).eq

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- The source of the gluing map `Θ_{S,S'}`, `(𝒩 ⊗ S) ⊗ (𝒩 ⊗ A' A') ⊗ (𝒩 ⊗ S')`, `S = S₀ b`, `S' = b' S₁`. -/
abbrev GluingSourceColumn : Type :=
  ((ListTupC M k × strType q (S₀ ++ [b])) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁))

/-- **The cut `P` of the source** of `Θ_{S,S'}`: `l(p) r(p)` on each of the three factors. -/
def gluingSourceProjColumn : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (S₀ ++ [b]) ⊗ₖ
    transferProjC M k r) ⊗ₖ
  returning (mirrorKindCharts M) (listL k)
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (b' :: S₁)

/-- **The balancing `B₁₂` of the first junction**: the product over `𝒩` of `𝒩 ⊗ S` (right action) and
`𝒩 ⊗ A' A'` (left action), beside `𝒩 ⊗ S'`. -/
def gluingBalance12Column : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  balanceWith (listL k) (adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])))
      (adjLeft (Y := Fin q × Fin q) (outerCodeFamily _ _ M.hL M.hR) (listL k)) ⊗ₖ
    (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) (ListTupC M k × strType q (b' :: S₁)) ℂ)

/-- **The balancing `B₂₃` of the second junction**: `∑ 1 ⊗ r(yᵢ) ⊗ l(y'ᵢ)` with `m^*(1) = ∑ yᵢ ⊗ y'ᵢ`, the right
action on `𝒩 ⊗ A' A'` through the carrier `A' ⊗ A'` and the left action on `𝒩 ⊗ S'`. -/
def gluingBalance23Column : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  ∑ p : ListTupC M k × ListTupC M k,
    coUnit ((outerCodeFamily _ _ M.hL M.hR).frameMul (listL k)) ((outerCodeFamily _ _ M.hL M.hR).frameUnit (listL k)) p •
      (((1 : Matrix (ListTupC M k × strType q (S₀ ++ [b])) (ListTupC M k × strType q (S₀ ++ [b])) ℂ) ⊗ₖ
          adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) (Pi.single p.1 1)) ⊗ₖ
        adjLeft (Y := strType q (b' :: S₁)) (outerCodeFamily _ _ M.hL M.hR) (listL k) (Pi.single p.2 1))

/-- **The fine test `K₁` at the first junction**: `∑_φ ρ_S(φ) ⊗ ℓ_𝒥'(φ)^*`, the action of the fine class `φ` on
the last letter of `S` beside the adjoint of its action on the first letter of `𝒥'`, beside `𝒩 ⊗ S'`. -/
def gluingFine1Column : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  (∑ φ : T', rowBlk (lastLetterActionC M k S₀ b) φ ⊗ₖ (colBlk (transferFirstActionC M k) φ)ᴴ) ⊗ₖ
    (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) (ListTupC M k × strType q (b' :: S₁)) ℂ)

/-- **The fine test `K₂` at the second junction**: `∑_φ ρ_𝒥'(φ) ⊗ ℓ_{S'}(φ)^*`, beside `𝒩 ⊗ S`. -/
def gluingFine2Column : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  ∑ φ : T', ((1 : Matrix (ListTupC M k × strType q (S₀ ++ [b])) (ListTupC M k × strType q (S₀ ++ [b])) ℂ) ⊗ₖ
      rowBlk (transferLastActionC M k) φ) ⊗ₖ (colBlk (firstLetterActionC M k b' S₁) φ)ᴴ

/-- **The Gram projection of the source** of `Θ_{S,S'}`: `P B₁₂ B₂₃ K₁ K₂ P`. -/
def gluingSourceGramColumn : Matrix (GluingSourceColumn M k S₀ b b' S₁) (GluingSourceColumn M k S₀ b b' S₁) ℂ :=
  gluingSourceProjColumn M k r S₀ b b' S₁ * gluingBalance12Column M k S₀ b b' S₁ * gluingBalance23Column M k S₀ b b' S₁ *
    gluingFine1Column M k S₀ b b' S₁ * gluingFine2Column M k S₀ b b' S₁ * gluingSourceProjColumn M k r S₀ b b' S₁

section Passages

variable {M k r S₀ b b' S₁}

/-- **The cut `P` commutes with the passage of the source.** -/
theorem gluingSourceProj_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hX : PassageOnRange (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (S₀ ++ [b])) cX)
    (hJ : PassageOnRange (transferProjC M k r) cJ)
    (hY : PassageOnRange (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (b' :: S₁)) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingSourceProjColumn M k r S₀ b b' S₁) := by
  unfold gluingSourceProjColumn
  exact (hX.commutesPass_proj.passKron hJ.commutesPass_proj).passKron hY.commutesPass_proj

/-- **The balancing `B₁₂` commutes with the passage of the source**, by the commutation of the passages with
the right action on `𝒩 ⊗ S` and the left action on `𝒩 ⊗ A' A'` (the third remark of (7a)). -/
theorem gluingBalance12_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hXr : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cX a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) η *
        passageBlock cX a e)
    (hJl : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cJ a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock cJ a e) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingBalance12Column M k S₀ b b' S₁) := by
  refine CommutesPass.passKron ?_ CommutesPass.passOne
  exact CommutesPass.passFinsum fun _ => CommutesPass.passSmul _
    ((commutesPass_of_block (hXr _)).passKron (commutesPass_of_block (hJl _)))

/-- **The balancing `B₂₃` commutes with the passage of the source.** -/
theorem gluingBalance23_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hJr : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cJ a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η * passageBlock cJ a e)
    (hYl : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cY a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock cY a e) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingBalance23Column M k S₀ b b' S₁) :=
  CommutesPass.passFinsum fun _ => CommutesPass.passSmul _
    ((CommutesPass.passOne.passKron (commutesPass_of_block (hJr _))).passKron (commutesPass_of_block (hYl _)))

/-- **The fine test `K₁` commutes with the passage of the source**: the action on the last letter of `S`
commutes with the passages (7g (ii)), and so does the action on the first letter of `𝒥'` (Lemma 15.36), hence
its adjoint, the blocks being Hermitian. -/
theorem gluingFine1_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hJ : PassageOnRange (transferProjC M k r) cJ)
    (hXlast : cX * ((1 : Matrix T' T' ℂ) ⊗ₖ lastLetterActionC M k S₀ b) =
      (lastLetterActionC M k S₀ b ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage cX (fineSelfR M))
    (hJfirst : cJ * ((1 : Matrix T' T' ℂ) ⊗ₖ transferFirstActionC M k) =
      (transferFirstActionC M k ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) cJ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingFine1Column M k S₀ b b' S₁) := by
  have hF := firstLetterLaw_of_commutes (commutesPass_adjoint_of_herm
    (passageBlock_successive_herm (fineSelf_hermColumn M) hJ.block_herm) hJ.block_herm hJfirst)
  exact (fineTest_comm (lastLetterLaw_of_commutes hXlast) hF).passKron CommutesPass.passOne

/-- **The fine test `K₂` commutes with the passage of the source**: the action on the second letter of `𝒥'`
(Lemma 15.36) and the adjoint of the action on the first letter of `S'` (7g (ii)). -/
theorem gluingFine2_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hY : PassageOnRange (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (b' :: S₁)) cY)
    (hJlast : cJ * ((1 : Matrix T' T' ℂ) ⊗ₖ transferLastActionC M k) =
      (transferLastActionC M k ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage cJ (fineSelfR M))
    (hYfirst : cY * ((1 : Matrix T' T' ℂ) ⊗ₖ firstLetterActionC M k b' S₁) =
      (firstLetterActionC M k b' S₁ ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingFine2Column M k S₀ b b' S₁) := by
  have hF := firstLetterLaw_of_commutes (commutesPass_adjoint_of_herm
    (passageBlock_successive_herm (fineSelf_hermColumn M) hY.block_herm) hY.block_herm hYfirst)
  exact fineTest_comm (LastLetterLaw.prefix (cX := cX) (lastLetterLaw_of_commutes hJlast)) hF

/-- **The Gram projection `P B₁₂ B₂₃ K₁ K₂ P` of the source of `Θ_{S,S'}` commutes with the passage
`c_S c_𝒥' c_{S'}` of the source** (Lemma 15.38, the step of the induction): the passages are passages on the
ranges of the cuts, commute with the actions of `𝒩` (7g (i), Lemma 15.36) and with the actions of the fine
classes on the letters at the two junctions (7g (ii), Lemma 15.36). -/
theorem gluingSource_commutesColumn
    {cX : Matrix ((ListTupC M k × strType q (S₀ ++ [b])) × T') (T' × (ListTupC M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTupC M k × strType q (b' :: S₁)) × T') (T' × (ListTupC M k × strType q (b' :: S₁))) ℂ}
    (hX : PassageOnRange (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (S₀ ++ [b])) cX)
    (hJ : PassageOnRange (transferProjC M k r) cJ)
    (hY : PassageOnRange (returning (mirrorKindCharts M) (listL k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) (b' :: S₁)) cY)
    (hXr : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cX a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) η *
        passageBlock cX a e)
    (hJl : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cJ a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock cJ a e)
    (hJr : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cJ a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η * passageBlock cJ a e)
    (hYl : ∀ (η : ListTupC M k → ℂ) (a e : T'), passageBlock cY a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock cY a e)
    (hXlast : cX * ((1 : Matrix T' T' ℂ) ⊗ₖ lastLetterActionC M k S₀ b) =
      (lastLetterActionC M k S₀ b ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage cX (fineSelfR M))
    (hJfirst : cJ * ((1 : Matrix T' T' ℂ) ⊗ₖ transferFirstActionC M k) =
      (transferFirstActionC M k ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) cJ)
    (hJlast : cJ * ((1 : Matrix T' T' ℂ) ⊗ₖ transferLastActionC M k) =
      (transferLastActionC M k ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage cJ (fineSelfR M))
    (hYfirst : cY * ((1 : Matrix T' T' ℂ) ⊗ₖ firstLetterActionC M k b' S₁) =
      (firstLetterActionC M k b' S₁ ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingSourceGramColumn M k r S₀ b b' S₁) := by
  have hP := gluingSourceProj_commutesColumn hX hJ hY
  unfold gluingSourceGramColumn
  refine CommutesPass.passComp hP ?_
  refine CommutesPass.passComp (gluingFine2_commutesColumn hY hJlast hYfirst) ?_
  refine CommutesPass.passComp (gluingFine1_commutesColumn hJ hXlast hJfirst) ?_
  refine CommutesPass.passComp (gluingBalance23_commutesColumn hJr hYl) ?_
  exact CommutesPass.passComp (gluingBalance12_commutesColumn hXr hJl) hP

end Passages

end Corner

end SymPlGH.Paper.Section15Steps
