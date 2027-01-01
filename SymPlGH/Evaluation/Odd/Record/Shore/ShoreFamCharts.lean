module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Detectors.ChartDataInl

/-!
# The chart data and the maps `Ψ` into the products of the probes of all the shores (Section 44)

Theorem 44.3 (the charts), Section 44 (`z_c Y Yᵛ z_c` is the image
under the chart of the product of the two matching fine corners, which are the matching corners `e P` and `e Q` of the
full chains of the two shores), Section 15, Lemma 15.16.

At the inputs of Lemma 15.16 at every cell (`ShoreMatrices.pairFam`), over the actual class `pairAct` of the joint
opening of the two shores, on the chain datum of a cell `c₀` with the projection letters (`famExt`):

* `famChartData`: **the chart data at `c₀`**: the chart data of the cell in the bimodules (`ShoreMatrices.pairChartPre`)
  read in the words of all the shores (`SupportPairFamPre.chartToWords`, the projections, changes of realization and maps `Ψ`
  actual by the range-actuality of their openings) and on the projection letters (`ChartData.inl`);
* `famPsi`: **the maps `Ψ` at every cell `c`** into the product of the probes of the left shore at the right
  position of `c` and of the mirror shore at its left position (`SupportPairFamPre.psiToWords`, `SidePsi.inl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
    (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "FAct" => famAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

/-- **The chart data at the cell `c₀`** (Section 44) on the chain datum of `c₀` with the projection
letters: the chart data of the cell in the bimodules read in the words of all the shores and on the projection
letters. -/
def famChartData (c₀ : Fin (Fm).hL × Fin (Fm).hR) :
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).ChartData c₀ :=
  ((Fm).chartToWords (FAct)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw) c₀
    (M.pairChartPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c₀)
    (fun b => by
      cases b
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_algLπW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
            (M.outerFamily.sort_slotAt true c₀.2))
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_algLπD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
            (M.outerFamily.sort_slotAt true c₀.2)))
    (mem_rangeLetterAct_of_transport _
      (rangeActual_algLθ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
        (M.outerFamily.sort_slotAt true c₀.2)))
    (fun b => by
      cases b
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_algRπW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
            (M.outerFamily.sort_slotAt true c₀.2))
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_algRπD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
            (M.outerFamily.sort_slotAt true c₀.2)))
    (mem_rangeLetterAct_of_transport _
      (rangeActual_algRθ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _
        (M.outerFamily.sort_slotAt true c₀.2)))
    (fun b => by
      cases b
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_psiW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ hGc)
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_psiD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ hGc))).inl
    _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))

/-- **The maps `Ψ` at the cell `c`** (Section 44) on the chain datum of `c₀` with the projection letters: into
the product of the probes of the left shore at the right position of `c` and of the mirror shore at its left
position. -/
def famPsi (c₀ c : Fin (Fm).hL × Fin (Fm).hR) :
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).SidePsi
      (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ((Fm).pc c))
      (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ((Fm).qc c)) c :=
  ((Fm).psiToWords (FAct)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw) c₀ c
    (M.pairPsiData O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hGc c)
    (fun b => by
      cases b
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_psiW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c hGc)
      · exact mem_rangeLetterAct_of_transport _
          (rangeActual_psiD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c hGc))).inl
    _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))

end SymPlGH.Evaluation.Odd.Record
