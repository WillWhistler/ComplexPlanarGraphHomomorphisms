module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSlotActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellVacua
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The vacua of the probes at a pair of slots read only those slots (Lemma 15.16)

Lemma 15.16 ( `P_B` passes the S-host and the seed cables, so in the
representative of Section 15 it induces a projection by acting on the probe in the middle), Lemma 15.16 (the vacua of
the two probes), Section 15 (every map of a shore is built from the openings of members, the position of the slot of the
shore, the coherence maps and adjoints).

At the joint old opening `O` of the two shores, a set `I` of slots of every sort and a pair `(l₀, r₀)` of slots of
`I`, over the maps reading only the slots `I` (`pairSlotAct`):

* `cellSlotRange`, `cellSlotChainAct`, `cellSlotLeftActual`, `cellSlotRightActual`: the letters of the two shores at
  `(l₀, r₀)` as range letters over the maps reading only `I`, and the supported actuality of the inputs of the two
  shores there;
* `slotRangeActual_vacCutL`, `slotRangeActual_vacCutR`: the cuts of the opened vacua to the positions read only `I`;
* `slotRangeActual_vacL`, `slotRangeActual_vacR`: **the vacua of the probes of the left shore at `r₀` and of the
  mirror shore at `l₀` read only the slots `I`**: the descents of the cut opened vacua, by the contraction rule over
  the class of the maps reading only `I`.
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
  (I : ∀ s : Bool, Set (Fin (S.outer.slotCount O.sort s)))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false)) (hl₀ : l₀ ∈ I false)
  (r₀ : Fin (M.outerFamily.slotCount O.sort true)) (hr₀ : r₀ ∈ I true)

open scoped RNatCell.Notation.PSA_2

set_option hygiene false in
local notation "SLI" => leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
  (M.outerFamily.slotAt O.sort true r₀) (M.outerFamily.sort_slotAt true r₀) ⟨r₀, hr₀, rfl⟩

set_option hygiene false in
local notation "SRI" => rightSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I
  hw (M.outerFamily.slotAt O.sort false l₀) (M.outerFamily.sort_slotAt false l₀) ⟨l₀, hl₀, rfl⟩

/-- **The letters of the two shores at the pair `(l₀, r₀)` as range letters over the maps reading only `I`**: those of
the left shore and of the mirror shore from the inputs of the two shores at their slots of `I`. -/
def cellSlotRange : ∀ a, ReadWords.RangeLetterData (PSA)
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read a)
  | .W => (SLI).rW
  | .Wd => (SLI).rangeWd
  | .M false => (SLI).rangeM
  | .Md false => (SLI).rangeMd
  | .D false => (SLI).rangeD
  | .P false => (SLI).rangeP
  | .N false => (SLI).rN
  | .M true => (SRI).rangeM
  | .Md true => (SRI).rangeMd
  | .D true => (SRI).rangeD
  | .P true => (SRI).rangeP
  | .N true => (SRI).rN

set_option hygiene false in
local notation "SCA" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.rangeAct (PSA)
  (cellSlotRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀)

/-- **The inputs of the left shore at `r₀` are supported actual maps reading only `I`** (Section 15). -/
theorem cellSlotLeftActual :
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.ShoreActual false (SCA) where
  c := mem_rangeLetterAct_of_transport _ (SLI).hostCorner
  ev := mem_rangeLetterAct_of_transport _ (SLI).endEv
  ι := mem_rangeLetterAct_of_transport _ (SLI).probeι
  Dmul := mem_rangeLetterAct_of_transport _ (SLI).Dmul
  Dunit := mem_rangeLetterAct_of_transport _ (SLI).Dunit
  v := mem_rangeLetterAct_of_transport _ (SLI).cutSeed
  r := mem_rangeLetterAct_of_transport _ (SLI).cutAct
  φ := mem_rangeLetterAct_of_transport _ (SLI).phi
  Nunit := mem_rangeLetterAct_of_transport _ (SLI).Nunit
  W := mem_rangeLetterAct_of_transport _ (SLI).wireSplit

/-- **The inputs of the mirror shore at `l₀` are supported actual maps reading only `I`** (Section 15): its splitting
of the wire read along the source identification `u^*`. -/
theorem cellSlotRightActual :
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.ShoreActual true (SCA) where
  c := mem_rangeLetterAct_of_transport _ (SRI).hostCorner
  ev := mem_rangeLetterAct_of_transport _ (SRI).endEv
  ι := mem_rangeLetterAct_of_transport _ (SRI).probeι
  Dmul := mem_rangeLetterAct_of_transport _ (SRI).Dmul
  Dunit := mem_rangeLetterAct_of_transport _ (SRI).Dunit
  v := mem_rangeLetterAct_of_transport _ (SRI).cutSeed
  r := mem_rangeLetterAct_of_transport _ (SRI).cutAct
  φ := mem_rangeLetterAct_of_transport _ (SRI).phi
  Nunit := mem_rangeLetterAct_of_transport _ (SRI).Nunit
  W := mem_rangeLetterAct_of_transport _
    (((jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      I).rangeActual_srcAdj).comp (SRI).wireSplit)

/-- **The cut of the opened vacuum of `D_L` to the position of the left shore at `r₀` reads only `I`** (Lemma 15.16):
`k F(P₀) k^*` on the descended probe algebra. -/
theorem slotRangeActual_vacCutL :
    RangeActual (PSA) (SLI).rangeD (SLI).rangeD
      (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :=
  ((SLI).j_d.comp (((jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      I).rangeActual_vacOpenL d).comp (SLI).j_d.adjoint)).congr rfl

/-- **The cut of the opened vacuum of `D_R` to the position of the mirror shore at `l₀` reads only `I`.** -/
theorem slotRangeActual_vacCutR :
    RangeActual (PSA) (SRI).rangeD (SRI).rangeD
      (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :=
  ((SRI).j_d.comp (((jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      I).rangeActual_vacOpenR d).comp (SRI).j_d.adjoint)).congr rfl

include l₀ hl₀ in
set_option maxHeartbeats 800000 in
/-- **The vacuum of the probe of the left shore at `r₀` reads only the slots `I`** (Lemma 15.16 and Section 15, the
contraction rule for one letter): the descent of the cut opened vacuum, actual in the word
category of the letters of the two shores over the maps reading only `I`, transported to the ranges. -/
theorem slotRangeActual_vacL :
    RangeActual (PSA) (SLI).rangeP (SLI).rangeP
      (M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) := by
  have hg : (InducedCategory.homMk
      (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :
      @Quiver.Hom (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) _
        (.letter (.D false)) (.letter (.D false))) ∈ (SCA).actual :=
    mem_rangeLetterAct_of_transport _
      (slotRangeActual_vacCutL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw d r₀ hr₀)
  have ht := transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.descend_actual (SCA)
    (cellSlotLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).c
    (cellSlotLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).ev
    (cellSlotLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).ι
    hg)
  exact ht

include r₀ hr₀ in
set_option maxHeartbeats 800000 in
/-- **The vacuum of the probe of the mirror shore at `l₀` reads only the slots `I`.** -/
theorem slotRangeActual_vacR :
    RangeActual (PSA) (SRI).rangeP (SRI).rangeP
      (M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) := by
  have hg : (InducedCategory.homMk
      (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :
      @Quiver.Hom (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) _
        (.letter (.D true)) (.letter (.D true))) ∈ (SCA).actual :=
    mem_rangeLetterAct_of_transport _
      (slotRangeActual_vacCutR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw d l₀ hl₀)
  have ht := transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.descend_actual (SCA)
    (cellSlotRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).c
    (cellSlotRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).ev
    (cellSlotRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw l₀ hl₀ r₀ hr₀).ι
    hg)
  exact ht

end SymPlGH.Evaluation.Odd.Record
