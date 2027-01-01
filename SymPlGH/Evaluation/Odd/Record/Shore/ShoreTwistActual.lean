module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwist

/-!
# The opened mixed exchange of the two shores is actual (Section 15 and Lemmas 15.16 and 13.19)

Section 15 (an opened map is actual when it is a composite of openings of actual maps of the
palette that are natural for the passages of the reference), Lemma 15.16 (the crossing
`C_0 := e F(tau)` is an actual unitary; the exchanges of the fine family are placed
operators of the fine palette).

At the joint old opening of the two shores:

* `mixedExchange_mem`: the mixed exchange `τ` of the fine family is a member of the fine palette at the fine charts of
  the words `D_L D_R` and `D_R D_L`, by its placement;
* `JointBase.rangeActual_shoreTwist`: its opening `F(τ)` (`shoreTwist`) is actual over every actual class with the base
  memberships, as the opening of a natural member of the fine palette between words in the fine letters
  (`JointBase.of_fine`, with the naturality `mixed_hom`); `rangeActual_shoreTwist`: the instance at `pairAct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The mixed exchange is a member of the fine palette at the fine charts** (Lemma 15.16): the placed exchange of the
fine family from `D_L ⊗ D_R` to `D_R ⊗ D_L`, read at the fine charts of the two words. -/
theorem mixedExchange_mem (cR1 cRv : ChargedBase S) :
    (M.family.exchange false true).exchange ∈ M.X.palette.currentCodeMapBank
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palShores
        (.tensor (.letter (Sum.inr false)) (.letter (Sum.inr true))))
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palShores
        (.tensor (.letter (Sum.inr true)) (.letter (Sum.inr false)))) 0 0
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palChart
        (.tensor (.letter (Sum.inr false)) (.letter (Sum.inr true))))
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palChart
        (.tensor (.letter (Sum.inr true)) (.letter (Sum.inr false)))) := by
  have hm : (M.family.exchange false true).exchange ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => M.family.shore false) (fun _ : Fin 1 => M.family.shore true))
      (Fin.append (fun _ : Fin 1 => M.family.shore true) (fun _ : Fin 1 => M.family.shore false)) 0 0
      (orderedProductChart (M.family.chart false) (M.family.chart true))
      (orderedProductChart (M.family.chart true) (M.family.chart false)) :=
    ⟨(M.family.exchange false true).placement, (M.family.exchange false true).scale,
      (M.family.exchange false true).scaleLive, (M.family.exchange false true).read⟩
  generalize (M.family.exchange false true).exchange = E at hm ⊢
  rw [M.family_chart, M.family_chartR, M.family_shore] at hm
  exact hm

/-- **The opened mixed exchange of the two shores is actual** over every actual class with the base memberships
(Section 15 and Lemma 15.16): the opening of the natural member `τ` between the words `D_L D_R` and `D_R D_L` of the
fine letters. -/
theorem JointBase.rangeActual_shoreTwist
    {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
      pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr false))))
      (M.shoreTwist O hV hp pDL pDR) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.of_fine (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr false))) ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩
    ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩ M.mixed_hom
    (mixedExchange_mem M xfer positive conj keep roots (mirrorR1 M) (mirrorRv M))
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr true) (c := Sum.inr true) (d := Sum.inr false)
    M.mixed_hom).symm h

/-- **The opened mixed exchange of the two shores is actual** at the joint old opening (Section 15 and Lemma 15.16). -/
theorem rangeActual_shoreTwist :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr false))))
      (M.shoreTwist O hV hp pDL pDR) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots).rangeActual_shoreTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots

end SymPlGH.Evaluation.Odd.Record
