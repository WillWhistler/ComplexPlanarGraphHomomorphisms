module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairCharts
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreTwistActual
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRangeLetters
public import SymPlGH.Evaluation.Odd.Structure.CellCornerSplits
public import SymPlGH.Evaluation.Odd.Structure.CellCutStrands
public import SymPlGH.Evaluation.Odd.Chains.JointCrossingLaws
public import SymPlGH.Evaluation.Odd.Chains.WordsSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The joint crossing of the two descended probes at a cell of the support pair (Section 15)

Lemma 15.16 and its proof: there is a unique unitary `K`-bimodule map `C : P Q -> Q P` with
`e`-corner `e F(tau)` such that `(1_W C)(R 1_Q)(1_P S) = (S 1_P)(1_Q R)(C 1_W)` on `P Q W`, and the same
identity holds through `W^v`; the crossing `C_0 := e F(tau)` is an actual unitary with both unit flips;
`C` is a special dagger Frobenius algebra (Section 15); and `eP = Pe = e calA`.

At a cell `c` of the support pair, over the one-shore chains in the words of the support pair (`cellPairChain`, the
chain data of `pairChartData`), with a corner `Ve` of the reference whose position is the position `e = z^L z^R` of
the cell:

* `cellPairChain_fullSupport`: the wires of the chains have full support (Section 15);
* `cellJointPos`: the position of the cell in the words, an actual self-adjoint idempotent commuting with both
  probes;
* `cellCross_actual_of`: the conjugate of the crossing of the corners on the probes is actual over every actual class
  in which the position of the cell, the inputs of the two shores, their seed gauges and the opened mixed exchange
  are actual; `cellCross_actual`: its instance at the joint old opening;
* `cellJointCorner`: **the corner data of the joint crossing at the cell**: the corners `e calA`, `e calD` of the
  algebras of the two S-hosts read into the descended probes by `probeFineIncl` (Section 15), and the cut of the
  opened mixed exchange of the fine family (`shoreTwist`) as the crossing of the corners;
* `cellJointCrossing`, `cellJointCrossing_twistPassage`, `cellJointCrossing_natural_W`,
  `cellJointCrossing_natural_Wd`: **the joint crossing of the descended probes at the cell**, a twist of the two
  probes natural for the chains through `W` and `Wᵛ`.
-/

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
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

open ReadWords in
/-- **The one-shore chains at the cell `c` of the support pair** (Lemmas 15.16 and 15.17): the chain data of the inputs
of Lemma 15.16 at the slots of the cell, read in the words of the support pair over the supported actual maps at the
cell (the chain data of `pairChartData`). -/
abbrev cellPairChain :
    ChainData (dagger (r195Read (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.slotAt O.sort false c.1)
        (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1)))
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (cellAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c) :=
  (r195ToWords (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (M.outerFamily.slotAt O.sort true c.2)
      (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt true c.2)
      (M.outerFamily.sort_slotAt false c.1))
    (cellAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c)
    (mem_rangeLetterAct_of_transport _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots hw c).wire_cup)
    (mem_rangeLetterAct_of_transport _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots hw c).wire_cap)
    (mem_rangeLetterAct_of_transport _ (cellLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots hw c).seed)
    (fun l => mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty)
      (jointAct_leftPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l)))
    (fun j => mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty)
      (jointAct_rightPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots j)))
    (pairLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _ _
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1))
    (pairRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw _ _
      (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1))
    (r195Act_finite _ _ _ (baseAct_finite (shoreCharged M (mirrorR1 M) (mirrorRv M))
      (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots O.res hV hp
      (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)
      finite))).chainData

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))

/-- The packages of the left shore at the slot of the cell. -/
abbrev cellSL :=
  M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true c.2)

/-- The packages of the mirror shore at the slot of the cell. -/
abbrev cellSR :=
  M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
    (M.outerFamily.sort_slotAt false c.1)

/-- **The corner `e calA` read into the left descended probe** (Lemma 15.16: `eP = Pe = e calA`). -/
abbrev cellIncA :=
  probeFineIncl (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr (cellSL M O hV hp pDL pAR pL1 pLv
    pAL c).hca
      (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz) (k := (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.k)

/-- **The corner `e calD` read into the mirror descended probe.** -/
abbrev cellIncB :=
  probeFineIncl (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr (cellSR M O hV hp pAR pAL pR1 pRv
    pDR c).hca
      (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz) (k := (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.k)

/-- The left inclusion of the cell is an isometry. -/
theorem cellIncA_iso :
    cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        BimCat.adj (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) = 𝟙 _ :=
  probeFineIncl_iso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)

/-- The range projection of the left inclusion of the cell is the left unit projection of the
    composite of the position maps. -/
theorem cellIncA_range :
    BimCat.adj (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) ≫
        cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) (cellSL M O hV hp pDL pAR pL1 pLv pAL c).probe.P :=
  probeFineIncl_range (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)

/-- The left inclusion of the cell carries the multiplication. -/
theorem cellIncA_mul :
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).mul ≫
        cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ⊗ₘ
        cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) ≫
        ((cellSL M O hV hp pDL pAR pL1 pLv pAL c).probe.toFrobeniusP'
          (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr
            (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hca (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)).mul :=
  probeFineIncl_mul (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.corner_k_mul

/-- The left inclusion of the cell carries the unit. -/
theorem cellIncA_unit :
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).unit ≫
        cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      ((cellSL M O hV hp pDL pAR pL1 pLv pAL c).probe.toFrobeniusP'
          (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr
            (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hca (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)).unit ≫
        Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) (cellSL M O hV hp pDL pAR pL1 pLv pAL c).probe.P :=
  probeFineIncl_unit (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.corner_k_unit

/-- The right inclusion of the cell is an isometry. -/
theorem cellIncB_iso :
    cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        BimCat.adj (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) = 𝟙 _ :=
  probeFineIncl_iso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)

/-- The range projection of the right inclusion of the cell is the left unit projection of the
    composite of the position maps. -/
theorem cellIncB_range :
    BimCat.adj (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) ≫
        cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) (cellSR M O hV hp pAR pAL pR1 pRv pDR c).probe.P :=
  probeFineIncl_range (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)

/-- The right inclusion of the cell carries the multiplication. -/
theorem cellIncB_mul :
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).mul ≫
        cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ⊗ₘ
        cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) ≫
        ((cellSR M O hV hp pAR pAL pR1 pRv pDR c).probe.toFrobeniusP'
          (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr
            (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hca (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)).mul :=
  probeFineIncl_mul (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.corner_k_mul

/-- The right inclusion of the cell carries the unit. -/
theorem cellIncB_unit :
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).unit ≫
        cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz =
      ((cellSR M O hV hp pAR pAL pR1 pRv pDR c).probe.toFrobeniusP'
          (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr
            (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hca (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)).unit ≫
        Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) (cellSR M O hV hp pAR pAL pR1 pRv pDR c).probe.P :=
  probeFineIncl_unit (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.corner_k_unit

/-- **The crossing of the corners at the cell** (Lemma 15.16: `C_0 := e F(τ)`): the cut of the opened mixed exchange
of the fine family by the corners `e calA` and `e calD`. -/
abbrev cellTau :=
  cutTwist (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz) (M.shoreTwist O hV hp pDL pDR)

/-- **The crossing of the corners is a twist** of the corners `e calD` and `e calA` (Lemma 15.16). -/
theorem cellTau_twist :
    TwistPassage (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).retract.alg
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).retract.alg
      (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) :=
  M.shoreCutTwistPassage O hV hp (M.outerFamily.slotAt O.sort true c.2) (M.outerFamily.slotAt O.sort false c.1) pDL pAR
    pL1 pLv pDR pAL pR1 pRv (M.outerFamily.sort_slotAt true c.2) (M.outerFamily.sort_slotAt false c.1)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv c) (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv c)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)

/-- **The conjugate of the crossing of the corners on the probes is actual** over every actual class in which the
position of the cell, the inputs of the two shores at the cell, their seed gauges and the opened mixed exchange are
actual (Lemmas 13.19 and 15.16): a composite of the inclusions of the corners into the descended probes, the
inclusions of the corners into `calA`, `calD` and the opened mixed exchange. -/
theorem cellCross_actual_of {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
    {act : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (hpos : (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
      @Quiver.Hom (ReadWords.Words read₀) _ .empty .empty) ∈ act.actual)
    (Gl : ShoreSideInputs M.leftSide O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv pAL act
      (M.outerFamily.sort_slotAt true c.2))
    (Gr : ShoreSideInputs M.rightSide O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR act
      (M.outerFamily.sort_slotAt false c.1))
    (gaugeL : RangeActual act Gl.rangeD Gl.rangeP (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData.gauge)
    (gaugeR : RangeActual act Gr.rangeD Gr.rangeP (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData.gauge)
    (twist : RangeActual act (rangeTensor _ Gl.rD Gr.rD) (rangeTensor _ Gr.rD Gl.rD) (M.shoreTwist O hV hp pDL pDR)) :
    RangeActual act (rangeTensor _ Gl.rangeP Gr.rangeP) (rangeTensor _ Gr.rangeP Gl.rangeP)
      (CornerCross.cross (A := (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).retract.alg)
        (B := (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).retract.alg)
        (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz)
        (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz)
        (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz)) := by
  have hA := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hca
      (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz) Gl.rangeD Gl.rangeP Gl.rD
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz) gaugeL Gl.j_d
  have hB := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hca
      (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz) Gr.rangeD Gr.rangeP Gr.rD
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz) gaugeR Gr.j_d
  have hjA := RangeActual.split_j hpos Gl.rD (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
  have hjB := RangeActual.split_j hpos Gr.rD (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
  have hτ := (hjA.tensor hjB).comp (twist.comp (hjB.adjoint.tensor hjA.adjoint))
  exact ((hA.tensor hB).adjoint.comp (hτ.comp (hB.tensor hA))).congr rfl

end SymPlGH.Evaluation.Odd.Record
