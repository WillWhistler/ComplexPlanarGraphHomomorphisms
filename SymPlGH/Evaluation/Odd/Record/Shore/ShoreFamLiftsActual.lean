module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Structure.ShorePairFamLifts

/-!
# The total-zero pairs of all the shores are supported actual maps (Lemma 15.16; Section 15)

Lemma 15.16, Section 15 (a supported actual map is the restriction of an actual map to
the ranges of actual orthogonal projections).

* `ShoreSideInputs.cutPair_actual`: over the inputs of a side, the cut of a carrier map of `D D` on the two letters of
  the descended probe is range-actual when its opening on the two letters of `F(D)` is: the cut is the opening
  conjugated by the isometry of the descended probe into `F(D)`.

Over the actual class `pairAct` of the joint opening of the two shores:

* `leftPDD_mem`, `rightPDD_mem`: **the total-zero pair `P_DD` of the left shore and its conjugate at the mirror shore
  are members** of the bank of the local palette at the fine charts (`FineCodeData.totalZeroPair_actual`,
  `totalZeroPair_map_star_actual`, transferred to the local palette);
* `rangeActual_openedPDDL`, `rangeActual_openedPDDR`: their openings on the two fine letters are actual;
* `famHb`: **the cut of the total-zero pair on the two letters of the descended probe of every shore is a supported
  actual map of the words of all the shores**: the hypothesis of the total-zero lifts (`famLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed Word
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

section CutPair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {σ : M.Side}
  {O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg} {i : Fin (O.n + 2)}
  {pD : CPass O.res V σ.D} {pA : CPass O.res V σ.A} {pW : CPass O.res V σ.W}
  {pWv : CPass O.res V σ.Wv} {pN : CPass O.res V σ.N}
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {hi : O.sort i = σ.s} (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

/-- **The cut of a carrier map of `D D` on the two letters of the descended probe is range-actual** when its opening on
the two letters of `F(D)` is (Lemma 15.16 and Section 15): the cut is the opening conjugated by the isometry of the
descended probe into `F(D)`. -/
theorem ShoreSideInputs.cutPair_actual {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ}
    (hQ : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) Q)
    (h : RangeActual act₀ (rangeTensor act₀ G.rD G.rD) (rangeTensor act₀ G.rD G.rD)
      (tensorOpened O.res hV hp hQ pD pD (passesCarrier_tensor O.res hV hp _ _ pD pD) pD pD
        (passesCarrier_tensor O.res hV hp _ _ pD pD))) :
    RangeActual act₀ (rangeTensor act₀ G.rangeD G.rangeD) (rangeTensor act₀ G.rangeD G.rangeD)
      (σ.cutPair O hV hp i pD pA pW pWv hi hQ) :=
  (G.j_d.tensor G.j_d).comp (h.comp (G.j_d.adjoint.tensor G.j_d.adjoint))

end CutPair

section Members

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include xfer in
/-- **The total-zero pair of the left shore is a member** at the fine chart of `D_L` (Lemma 15.16),
transferred to the local
palette. -/
theorem leftPDD_mem :
    (M.leftPDD d).P ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)) := by
  have hm := d.totalZeroPair_actual false
  rw [d.chartL, d.shore] at hm
  have hl := fineToLocal_zero xfer hm
  have hc2 : Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

include xfer in
/-- **The conjugate total-zero pair of the mirror shore is a member** at the fine chart of `D_R`
(Lemma 15.16), transferred
to the local palette. -/
theorem rightPDD_mem :
    (M.rightPDD d).P ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)) := by
  have hm := d.totalZeroPair_map_star_actual true
  rw [d.chartR, d.shore] at hm
  have hl := fineToLocal_zero xfer hm
  have hc2 : Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

variable (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The opened total-zero pair `F(P_DD)` of the left shore is actual.** -/
theorem rangeActual_openedPDDL :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp (M.leftPDD d).hom pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (M.leftPDD d).hom (leftPDD_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr false) (c := Sum.inr false) (d := Sum.inr false)
    (M.leftPDD d).hom).symm h

/-- **The opened conjugate total-zero pair `F(P̄_DD)` of the mirror shore is actual.** -/
theorem rangeActual_openedPDDR :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp (M.rightPDD d).hom pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := jointAct_wordHom M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (M.rightPDD d).hom (rightPDD_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) (d := Sum.inr true)
    (M.rightPDD d).hom).symm h

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

/-- **The cut of the total-zero pair on the two letters of the descended probe of every shore is a supported actual
map of the words of all the shores** (Lemma 15.16; Section 15): at the left shores the cut of `P_DD`,
at the mirror shores the cut of its conjugate, each the opening of a member of the local palette conjugated by the
isometry of the descended probe. -/
theorem famHb (c₀ : Fin (Fm).hL × Fin (Fm).hR) :
    ∀ k, (M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
      (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
      (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
      (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
      (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀ k).bank
      (M.famPDD d k.isLeft)
  | .inl j => ⟨M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j),
      mem_rangeLetterAct_of_transport _
        ((famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).cutPair_actual
          (M.leftPDD d).hom
          (rangeActual_openedPDDL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))⟩
  | .inr l => ⟨M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l),
      mem_rangeLetterAct_of_transport _
        ((famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).cutPair_actual
          (M.rightPDD d).hom
          (rangeActual_openedPDDR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))⟩

end Members

end SymPlGH.Evaluation.Odd.Record
