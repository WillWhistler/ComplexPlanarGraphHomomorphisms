module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorMembers
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSideActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLeftShore
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide

/-!
# The inputs of the supported actuality of the two shores at the joint opening (Section 15 and Lemma 15.16)

Section 15 and Lemma 15.16.

At the joint old opening of the two shores whose mirror letters are those of the matrices `M` (`mirrorR1`, `mirrorRv`,
`rightFine`), the actual class of the opened words in the base letters is `pairAct`. The opened natural maps of the
mirror shore are actual there: each is the opening of a natural member of the local palette (`ShoreMirrorMembers`).
Together with those of the left shore, they form the inputs of the generic chain of a shore:

* `leftSideInputs`: the inputs at the left shore `M.leftSide`, at the right position of a slot of sort `true`;
* `rightSideInputs`: the inputs at the mirror shore `M.rightSide`, at the left position of a slot of sort `false`.

Each fact holds over every actual class of the opened words with the base memberships (`JointBase`: the openings of
the natural members and the nonzero scalars of the field); the inputs of a shore over such a class are
`JointBase.leftSideInputs`, `JointBase.rightSideInputs`, given the position at the slot, and those above are their
instances at `pairAct`.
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

/-- **The actual class of the joint opening of the two shores**, with the mirror letters of the matrices. -/
abbrev pairAct (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :=
  jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive
    conj keep roots finite

section MirrorBase

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The opened self-passage `F(R_R)` is actual.** -/
theorem JointBase.rangeActual_openedRR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp M.RR_hom pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) M.RR_hom (mirrorRR_mem M xfer)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) (d := Sum.inr true)
    M.RR_hom).symm h

/-- **The opened passage `F(S')` of the mirror S-host is actual.** -/
theorem JointBase.rangeActual_openedSR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp M.fourCycleR_hom pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL) pAL pDR
        (passesCarrier_tensor O.res hV hp _ _ pAL pDR)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inl ShoreCharged.AL)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.AL)) (.letter (Sum.inr true))) M.fourCycleR_hom
    (mirrorTransit_mem M xfer)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true) (b := Sum.inl ShoreCharged.AL) (c := Sum.inl ShoreCharged.AL)
    (d := Sum.inr true) M.fourCycleR_hom).symm h

/-- **The adjoint opened chart `F(G')^*` read through the tensor comparisons is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_chartAdjR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (((carrierTensorIso O.res M.R1 M.Rv hV hp pR1 pRv (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chartR_hom (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
          (passesCarrier_tensor O.res hV hp _ _ pR1 pRv))) ≫
        (carrierTensorIso O.res M.DR M.AL hV hp pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.R1)) (.letter (Sum.inl ShoreCharged.Rv)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inl ShoreCharged.AL))) M.chartR_hom.adjoint
    (local_adjoint C conj keep (mirrorChart_mem M xfer positive conj keep roots))
  have hadj : BimCat.adj (carrierHom O.res hV hp M.chartR_hom (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
      (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)) =
      carrierHom O.res hV hp M.chartR_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)
        (passesCarrier_tensor O.res hV hp _ _ pDR pAL) :=
    adj_carrierHom O.res hV hp M.chartR_hom _ _
  have e1 : ((carrierTensorIso O.res M.R1 M.Rv hV hp pR1 pRv (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chartR_hom (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
          (passesCarrier_tensor O.res hV hp _ _ pR1 pRv))) ≫
        (carrierTensorIso O.res M.DR M.AL hV hp pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)).inv =
    (carrierTensorIso O.res M.R1 M.Rv hV hp pR1 pRv (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)).hom ≫
      carrierHom O.res hV hp M.chartR_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)
        (passesCarrier_tensor O.res hV hp _ _ pDR pAL) ≫
      (carrierTensorIso O.res M.DR M.AL hV hp pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)).inv := by
    rw [Category.assoc, hadj]
  exact baseHom_mem_of_eq _ (e1.trans (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (a := Sum.inl ShoreCharged.R1) (b := Sum.inl ShoreCharged.Rv) (c := Sum.inr true)
    (d := Sum.inl ShoreCharged.AL) M.chartR_hom.adjoint).symm) h

/-- **The opened cap of the mirror wire is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_carrierEvR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))))
      (rangeUnit _)
      (carrierEv O.res hV hp M.R1 M.Rv M.capR_hom pR1 pRv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pRv pR1)) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.Rv)) (.letter (Sum.inl ShoreCharged.R1))) (v := .empty)
    M.capR_hom (rightCap_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_empty M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.Rv)
    (b := Sum.inl ShoreCharged.R1) M.capR_hom).symm h

/-- **The opened cup of the mirror wire is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_carrierCoevR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))))
      (carrierCoev O.res hV hp M.R1 M.Rv M.cupR_hom pR1 pRv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)) := by
  refine RangeActual.toBase_tensor ?_
  have h := hb.wordHom (u := .empty) (v := .tensor (.letter (Sum.inl ShoreCharged.R1)) (.letter (Sum.inl ShoreCharged.Rv)))
    M.cupR_hom (rightCup_mem D period C positive)
  exact baseHom_mem_of_eq _ (jointMap_empty_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.R1)
    (b := Sum.inl ShoreCharged.Rv) M.cupR_hom).symm h

/-- **The right action of `N' = F(A_R)` on the mirror wire is actual**: the opened pointwise product. -/
theorem JointBase.rangeActual_rWR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreRW O hV hp pR1 pAR) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.R1)) (.letter (Sum.inl ShoreCharged.AR)))
    (v := .letter (Sum.inl ShoreCharged.R1)) M.rightActR_hom (rightCopy_mem D period C positive 1 0 1 rfl)
  exact baseHom_mem_of_eq _ (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.R1)
    (b := Sum.inl ShoreCharged.AR) (c := Sum.inl ShoreCharged.R1) M.rightActR_hom).symm h

/-- **The left action of `N' = F(A_R)` on the mirror wire is actual**: the opened pointwise product. -/
theorem JointBase.rangeActual_lamWR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreLamW O hV hp pR1 pAR) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.AR)) (.letter (Sum.inl ShoreCharged.R1)))
    (v := .letter (Sum.inl ShoreCharged.R1)) M.leftActR_hom (rightCopy_mem D period C positive 0 1 1 rfl)
  exact baseHom_mem_of_eq _ (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.AR)
    (b := Sum.inl ShoreCharged.R1) (c := Sum.inl ShoreCharged.R1) M.leftActR_hom).symm h

/-- **The unit of `N' = F(A_R)` is actual** (Lemma 15.16): the opened unit of ones. -/
theorem JointBase.rangeActual_NunitR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (M.rightSide.shoreN O hV hp pAR).unit := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inl ShoreCharged.AR)) (hom_onesCol M.AR M.AR_rowUnit) (rightUnit_mem D period)
  have e : (M.rightSide.shoreN O hV hp pAR).unit =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.AR M.AR_rowUnit) (passesCarrier_unitC O.res hV hp) pAR :=
    letterUnit_eq O.res M.AR coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.AR M.AR_magic) (hom_onesCol M.AR M.AR_rowUnit) pAR
      (passesCarrier_unitC O.res hV hp)
  exact RangeActual.ofBase (baseHom_mem_of_eq _ (e.trans (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (c := Sum.inl ShoreCharged.AR) (hom_onesCol M.AR M.AR_rowUnit)).symm) h)


variable (i : Fin (O.n + 2)) (hi : O.sort i = false)

/-- **The unit of `calA' = F(D_R)` is actual**: the opened unit of ones. -/
theorem JointBase.rangeActual_cAunitR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _) (rangeBase _ (.letter (Sum.inr true)))
      (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.unit := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inr true)) (hom_onesCol M.DR M.DR_rowUnit) (rightFineUnit_mem M roots)
  have e : (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.unit =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.DR M.DR_rowUnit) (passesCarrier_unitC O.res hV hp) pDR :=
    letterUnit_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) (hom_onesCol M.DR M.DR_rowUnit) pDR
      (passesCarrier_unitC O.res hV hp)
  exact RangeActual.ofBase (baseHom_mem_of_eq _ (e.trans (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (c := Sum.inr true) (hom_onesCol M.DR M.DR_rowUnit)).symm) h)

/-- **The product of `calA' = F(D_R)` is actual**: the opened coordinate product. -/
theorem JointBase.rangeActual_cAmulR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeBase _ (.letter (Sum.inr true))) (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.mul := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (v := .letter (Sum.inr true))
    (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) (rightFineCopy_mem M xfer conj keep)
  have e : (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.mul =
      (carrierTensorIso O.res M.DR M.DR hV hp pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)).hom ≫
        carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic)
          (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR :=
    letterMul_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) (hom_onesCol M.DR M.DR_rowUnit) pDR
      (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
  exact baseHom_mem_of_eq _ (e.trans (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true)
    (b := Sum.inr true) (c := Sum.inr true) (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic)).symm) h


end MirrorBase

section Mirror

/-- **The position of the copied point of `O_L` at a slot of sort `false` is actual** (Section 15 and Lemma 15.16). -/
theorem pairAct_posUnitL (i : Fin (O.n + 2)) (hi : O.sort i = false) :
    (InducedCategory.homMk (M.rightSide.posUnit O hV i) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
  baseAct_unitPos S xfer C positive conj keep roots (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer)) O hV hp
    (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite M.flipsL
    i hi (outerCode_pointLeft xfer S.charts C finite roots)

/-- The map openedRR at the joint actual class. -/
theorem rangeActual_openedRR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp M.RR_hom pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_openedRR

/-- The map openedSR at the joint actual class. -/
theorem rangeActual_openedSR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp M.fourCycleR_hom pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL) pAL pDR
        (passesCarrier_tensor O.res hV hp _ _ pAL pDR)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_openedSR

/-- The map chartAdjR at the joint actual class. -/
theorem rangeActual_chartAdjR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (((carrierTensorIso O.res M.R1 M.Rv hV hp pR1 pRv (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chartR_hom (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
          (passesCarrier_tensor O.res hV hp _ _ pR1 pRv))) ≫
        (carrierTensorIso O.res M.DR M.AL hV hp pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)).inv) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_chartAdjR

/-- The map carrierEvR at the joint actual class. -/
theorem rangeActual_carrierEvR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))))
      (rangeUnit _)
      (carrierEv O.res hV hp M.R1 M.Rv M.capR_hom pR1 pRv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pRv pR1)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_carrierEvR

/-- The map carrierCoevR at the joint actual class. -/
theorem rangeActual_carrierCoevR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeUnit _)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))))
      (carrierCoev O.res hV hp M.R1 M.Rv M.cupR_hom pR1 pRv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pR1 pRv)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_carrierCoevR

/-- The map rWR at the joint actual class. -/
theorem rangeActual_rWR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreRW O hV hp pR1 pAR) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_rWR

/-- The map lamWR at the joint actual class. -/
theorem rangeActual_lamWR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreLamW O hV hp pR1 pAR) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_lamWR

/-- The map NunitR at the joint actual class. -/
theorem rangeActual_NunitR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (M.rightSide.shoreN O hV hp pAR).unit :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_NunitR


variable (i : Fin (O.n + 2)) (hi : O.sort i = false)

/-- The map cAunitR at the joint actual class. -/
theorem rangeActual_cAunitR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inr true)))
      (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.unit :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_cAunitR i hi

/-- The map cAmulR at the joint actual class. -/
theorem rangeActual_cAmulR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeBase _ (.letter (Sum.inr true))) (M.rightSide.shoreHost O hV hp i pDR pAL pR1 pRv hi).cA.mul :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_cAmulR i hi
end Mirror

section SeedsBase

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

include hw in
/-- **The mirror seed is actual** (Lemma 15.16): the opening of the mirror seed state `wR`. -/
theorem JointBase.rangeActual_seedR (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreSeed O hV hp pR1) := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inl ShoreCharged.R1)) (OuterOpening.hom_unitC_of_literal M.R1 M.wR_literal)
    (mirrorSeed_mem M positive conj keep roots hw)
  have e : M.rightSide.shoreSeed O hV hp pR1 =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (OuterOpening.hom_unitC_of_literal M.R1 M.wR_literal)
          (passesCarrier_unitC O.res hV hp) pR1 ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact seed_eq_unitState O.res hV hp M.R1 pR1 (passesCarrier_unitC O.res hV hp) _ _
  exact RangeActual.ofBase (by rw [e]; exact h)


end SeedsBase

section Seeds

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

include hw in
/-- The map seedR at the joint actual class. -/
theorem rangeActual_seedR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (M.rightSide.shoreSeed O hV hp pR1) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_seedR hw
end Seeds

section ScalarsBase

variable (cR1 cRv : ChargedBase S) (fR : FineBase S) (pR1' : CPass O.res V cR1.car) (pRv' : CPass O.res V cRv.car)
  (pDR' : CPass O.res V fR.car)

variable {M xfer O hV hp pDL pAR pL1 pLv pAL positive conj keep roots} {cR1 cRv fR pR1' pRv' pDR'}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR')
    BimCat.bimMonoidalDagger)}

/-- **The class is closed under the chart unit scale of the right support**, by the base memberships. -/
theorem JointBase.scalarClosed_scaleL
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act (chartUnitScale (Fin q) pair.rightSupport) := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_chartUnitScale M roots
  rw [← rt]
  exact hb.smul ht hg

/-- **The class is closed under the inverse of the chart unit scale of the right support**, by the base memberships. -/
theorem JointBase.scalarClosed_scaleL_inv
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act (chartUnitScale (Fin q) pair.rightSupport)⁻¹ := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_chartUnitScale M roots
  rw [← rt, ← map_inv₀]
  exact hb.smul (inv_ne_zero ht) hg

/-- **The class is closed under the scale `c_W` of the left shore**, by the base memberships. -/
theorem JointBase.scalarClosed_cwL
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act (OddSupportPair.ShoreMatrices.shoreCW (pair := pair)) := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_shoreCW M roots
  rw [← rt]
  exact hb.smul ht hg

/-- **The class is closed under the chart unit scale of the left support**, by the base memberships. -/
theorem JointBase.scalarClosed_scaleR
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act (chartUnitScale (Fin q) pair.leftSupport) := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := pair.leftSupport.card)
    (by have := Finset.card_le_univ pair.leftSupport; rwa [Fintype.card_fin] at this)
    (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›))
  rw [chartUnitScale_eq S.charts.left, ← rt]
  exact hb.smul ht hg

/-- **The class is closed under the inverse of the chart unit scale of the left support**, by the base memberships. -/
theorem JointBase.scalarClosed_scaleR_inv
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act (chartUnitScale (Fin q) pair.leftSupport)⁻¹ := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := pair.leftSupport.card)
    (by have := Finset.card_le_univ pair.leftSupport; rwa [Fintype.card_fin] at this)
    (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›))
  rw [chartUnitScale_eq S.charts.left, ← rt, ← map_inv₀]
  exact hb.smul (inv_ne_zero ht) hg

/-- **The class is closed under the scale `c_W` of the mirror shore**, by the base memberships. -/
theorem JointBase.scalarClosed_cwR
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR' positive conj keep roots act) :
    ScalarClosed act ((Real.sqrt (Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) : ℝ) : ℂ) :=
    fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots
    (n := Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact Nat.div_le_self _ _)
    (Fintype.card_pos_iff.mpr ⟨S.charts.left.referenceClass⟩)
  rw [← rt]
  exact hb.smul ht hg

end ScalarsBase

section Scalars

variable (cR1 cRv : ChargedBase S) (fR : FineBase S) (pR1' : CPass O.res V cR1.car) (pRv' : CPass O.res V cRv.car)
  (pDR' : CPass O.res V fR.car)

end Scalars

section InstancesBase

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
    BimCat.bimMonoidalDagger)}

/-- **The inputs of the supported actuality of the left shore** at the right position of a slot `i` of sort `true`,
over an actual class with the base memberships in which the position at `i` is actual (Section 15 and Lemma 15.16). -/
def JointBase.leftSideInputs (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act)
    (i : Fin (O.n + 2)) (hi : O.sort i = true)
    (pos : (InducedCategory.homMk (M.leftSide.posUnit O hV i) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual) :
    ShoreSideInputs M.leftSide O hV hp i pDL pAR pL1 pLv pAL act hi where
  rD := rangeBase _ (.letter (Sum.inr false))
  rA := rangeBase _ (.letter (Sum.inl ShoreCharged.AR))
  rW := rangeBase _ (.letter (Sum.inl ShoreCharged.V))
  rWv := rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))
  rN := rangeBase _ (.letter (Sum.inl ShoreCharged.AL))
  pos := pos
  openedR := hb.rangeActual_openedRL
  openedS := hb.rangeActual_openedS
  chartAdj := hb.rangeActual_chartAdj
  ev := hb.rangeActual_carrierEv
  coev := hb.rangeActual_carrierCoev
  rightAct := hb.rangeActual_rW
  leftAct := hb.rangeActual_lamW
  Nunit := hb.rangeActual_Nunit
  cAunit := hb.rangeActual_cAunit i hi
  cAmul := hb.rangeActual_cAmul i hi
  seed := hb.rangeActual_seed hw
  smul_scale := hb.scalarClosed_scaleL
  smul_scale_inv := hb.scalarClosed_scaleL_inv
  smul_cw := hb.scalarClosed_cwL

/-- **The inputs of the supported actuality of the mirror shore** at the left position of a slot `i` of sort `false`,
over an actual class with the base memberships in which the position at `i` is actual (Section 15 and Lemma 15.16). -/
def JointBase.rightSideInputs (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act)
    (i : Fin (O.n + 2)) (hi : O.sort i = false)
    (pos : (InducedCategory.homMk (M.rightSide.posUnit O hV i) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual) :
    ShoreSideInputs M.rightSide O hV hp i pDR pAL pR1 pRv pAR act hi where
  rD := rangeBase _ (.letter (Sum.inr true))
  rA := rangeBase _ (.letter (Sum.inl ShoreCharged.AL))
  rW := rangeBase _ (.letter (Sum.inl ShoreCharged.R1))
  rWv := rangeBase _ (.letter (Sum.inl ShoreCharged.Rv))
  rN := rangeBase _ (.letter (Sum.inl ShoreCharged.AR))
  pos := pos
  openedR := hb.rangeActual_openedRR
  openedS := hb.rangeActual_openedSR
  chartAdj := hb.rangeActual_chartAdjR
  ev := hb.rangeActual_carrierEvR
  coev := hb.rangeActual_carrierCoevR
  rightAct := hb.rangeActual_rWR
  leftAct := hb.rangeActual_lamWR
  Nunit := hb.rangeActual_NunitR
  cAunit := hb.rangeActual_cAunitR i hi
  cAmul := hb.rangeActual_cAmulR i hi
  seed := hb.rangeActual_seedR hw
  smul_scale := hb.scalarClosed_scaleR
  smul_scale_inv := hb.scalarClosed_scaleR_inv
  smul_cw := hb.scalarClosed_cwR

end InstancesBase

section Instances

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The inputs of the supported actuality of the left shore** at the right position of a slot of sort `true`
(Section 15 and Lemma 15.16). -/
def leftSideInputs (i : Fin (O.n + 2)) (hi : O.sort i = true) :
    ShoreSideInputs M.leftSide O hV hp i pDL pAR pL1 pLv pAL
      (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) hi :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).leftSideInputs hw i hi
    (jointAct_posUnit M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots i hi)

/-- **The inputs of the supported actuality of the mirror shore** at the left position of a slot of sort `false`
(Section 15 and Lemma 15.16). -/
def rightSideInputs (i : Fin (O.n + 2)) (hi : O.sort i = false) :
    ShoreSideInputs M.rightSide O hV hp i pDR pAL pR1 pRv pAR
      (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) hi :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rightSideInputs hw i hi
    (pairAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots i hi)

end Instances

section Fine

/-- The words in the fine letters `D_L`, `D_R` of the joint alphabet. -/
def FineWord : Word (ShoreCharged ⊕ Bool) → Prop
  | .empty => True
  | .letter a => ∃ b, a = Sum.inr b
  | .tensor u v => FineWord u ∧ FineWord v

variable (cR1 cRv : ChargedBase S)

/-- The palette currents of every fine word are zero. -/
theorem palCurrents_fine : ∀ u : Word (ShoreCharged ⊕ Bool), FineWord u →
    (jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palCurrents u = 0
  | .empty, _ => funext fun j => j.elim0
  | .letter a, ⟨b, hb⟩ => by
    subst hb
    cases b
    · exact leftHostAL_currents M
    · exact rightHostAR_currents M
  | .tensor u v, ⟨hu, hv⟩ => by
    show Fin.append _ _ = 0
    rw [palCurrents_fine u hu, palCurrents_fine v hv]
    exact append_zero_currents' _ _

section FineBase

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pDR positive conj keep roots cR1 cRv}

/-- **A natural fine member opens to an actual map** over every actual class with the base memberships (Section 15 and
Theorem 15.11, Lemma 15.16): for words in the fine letters `D_L`, `D_R`, a map natural for the passages of the outer
codes through the fine carriers whose matrix is a member of the bank of the fine palette at the fine charts. -/
theorem JointBase.of_fine {pR1' : CPass O.res V cR1.car} {pRv' : CPass O.res V cRv.car}
    {act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1'
      pRv' pDR) BimCat.bimMonoidalDagger)}
    (hb : JointBase M xfer cR1 cRv (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR positive conj keep
      roots act)
    {u v : Word (ShoreCharged ⊕ Bool)} (hu : FineWord u) (hv : FineWord v)
    {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) v)
      (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer (rightFine M xfer))) u)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer (rightFine M xfer))) v) g)
    (mem : g ∈ M.X.palette.currentCodeMapBank
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palShores u)
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palShores v) 0 0
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palChart u)
      ((jointFrameData M xfer cR1 cRv (rightFine M xfer) positive conj keep roots).palChart v)) :
    baseHom (jointMap M xfer cR1 cRv (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1' pRv' pDR hg) ∈
      act.actual := by
  refine hb.wordHom hg ?_
  rw [palCurrents_fine M xfer positive conj keep roots cR1 cRv u hu,
    palCurrents_fine M xfer positive conj keep roots cR1 cRv v hv]
  exact fineToLocal_zero xfer mem

end FineBase

end Fine

end SymPlGH.Evaluation.Odd.Record
