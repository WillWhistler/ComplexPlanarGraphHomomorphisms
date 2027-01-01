module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDescent
public import SymPlGH.Evaluation.Odd.Chains.HostCablePad
public import SymPlGH.Evaluation.Odd.Structure.ShoreChartHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chain of each probe of the cell through its host chart, read on the corners (Section 15)

Lemma 15.16 (`eP = Pe = e calA`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, with the corner data of the cell:

* `cellHostChart_false`, `cellHostChart_true`: **the seed-gauge version of the probe of each shore in its host**, the
  left action of the corner probe in the S-host chart carried into `W Wᵛ` by the pad of the shore and its conjugate;
* `cellIncDFalse`, `cellIncDTrue`: the corner `e calA` read into the corner probe, `j k^* e`;
* `cellSelfCutFalse`, `cellSelfCutTrue`: the cuts of the opened self-exchanges by the corners;
* `cellActChart_host_false`, `cellActChart_host_true`: the host squares of the host charts;
* `cellOwnCable_false`, `cellOwnCable_true`: **the cable of the chain of each shore and its mate through `W Wᵛ`, read on
  the corner of its probe and on the corner of its host chart, is the cut of the opened self-exchange `F(r)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.SL_QL RNatCell.Notation.jL_2 RNatCell.Notation.ePos

/-- **The seed-gauge version of the left probe in its host** (Section 15): the left action of the corner probe in
the S-host chart, carried into `W Wᵛ` by the pad of the left shore and its conjugate. -/
abbrev cellHostChart_false :
    (SL).probe.DF.obj ⟶ (carrierData O.res M.L1 hV hp pL1).letter ⊗
      BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter :=
  (SL).actChart (M.leftSide.hostZeta O hV hp pDL pAR) (M.leftSide.unitB O hV hp pAR) ≫ (jL ⊗ₘ BimCat.conjHom jL)

/-- **The corner `e calA` read into the corner probe of the left shore**: `j_(e calA) k^*` cut by `e`. -/
abbrev cellIncDFalse : (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶ (SL).probe.DF.obj :=
  (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j ≫ BimCat.adj (SL).H.k ≫
    unitLeft (ePos) ((SL).toShoreData QL).X.DF.obj

/-- **The cut of the opened self-exchange `F(R_L)` of the left shore** by the corner `e calA`. -/
abbrev cellSelfCutFalse :
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E :=
  ((M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j) ≫
    (shostR M.leftSide.r_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR)).map ≫
    (BimCat.adj (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      BimCat.adj (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j)

/-- **The host square of the left shore at the cell** (Lemma 15.16): its host chart carries its host passage to the
corner of the adjoint of `F(R_L)` along `k`. -/
theorem cellActChart_host_false :
    ((SL).actChart (M.leftSide.hostZeta O hV hp pDL pAR) (M.leftSide.unitB O hV hp pAR) ▷
        ((SL).toShoreData QL).X.DF.obj) ≫ ((SL).toShoreData QL).X.c.map =
      (SL).H.cornerR
          (BimCat.adj (shostR M.leftSide.r_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR)).map) ≫
        (((SL).toShoreData QL).X.DF.obj ◁
          (SL).actChart (M.leftSide.hostZeta O hV hp pDL pAR) (M.leftSide.unitB O hV hp pAR)) :=
  M.leftSide.actChart_host O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _)

/-- **The cable of the chain of the left shore and its mate through `W Wᵛ`, read on the corner `e calA` of its probe
and of its host chart, is the cut of `F(R_L)`** (Lemma 15.16: on matching corners). -/
theorem cellOwnCable_false :
    (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
        (cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
          cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)) ≫
        (((SL).toShoreData QL).chainPassage.cable ((SL).toShoreData QL).matePassage).map =
      cellSelfCutFalse M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz ≫
        ((cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
          cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ⊗ₘ
          cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) :=
  (SL).own_corner (QL) ((SL).actChart (M.leftSide.hostZeta O hV hp pDL pAR) (M.leftSide.unitB O hV hp pAR))
    (shostR M.leftSide.r_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR))
    (cellActChart_host_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)
    (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀)) (cellPos_idem' M O hV l₀ r₀)
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))

open scoped RNatCell.Notation.SR_QR_etc RNatCell.Notation.jRw

/-- **The seed-gauge version of the mirror probe in its host** (Section 15), carried into `W Wᵛ` along the source
identification of the mirror wire. -/
abbrev cellHostChart_true :
    (SR).probe.DF.obj ⟶ (carrierData O.res M.L1 hV hp pL1).letter ⊗
      BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter :=
  (SR).actChart (M.rightSide.hostZeta O hV hp pDR pAL) (M.rightSide.unitB O hV hp pAL) ≫
    ((jRw) ⊗ₘ BimCat.conjHom (jRw))

/-- **The corner `e calD` read into the corner probe of the mirror shore**: `j_(e calD) k^*` cut by `e`. -/
abbrev cellIncDTrue : (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶ (SR).probe.DF.obj :=
  (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ≫ BimCat.adj (SR).H.k ≫
    unitLeft (ePos) (SDT).X.DF.obj

/-- **The cut of the opened self-exchange `F(R_R)` of the mirror shore** by the corner `e calD`. -/
abbrev cellSelfCutTrue :
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E :=
  ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j) ≫
    (shostR M.rightSide.r_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL)).map ≫
    (BimCat.adj (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      BimCat.adj (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j)

/-- **The host square of the mirror shore at the cell** (Lemma 15.16). -/
theorem cellActChart_host_true :
    ((SR).actChart (M.rightSide.hostZeta O hV hp pDR pAL) (M.rightSide.unitB O hV hp pAL) ▷ (SDT).X.DF.obj) ≫
        (SDT).X.c.map =
      (SR).H.cornerR (BimCat.adj (shostR M.rightSide.r_hom M.rightSide.laws
          (M.rightSide.hostPasses O hV hp pDR pAL)).map) ≫
        ((SDT).X.DF.obj ◁ (SR).actChart (M.rightSide.hostZeta O hV hp pDR pAL) (M.rightSide.unitB O hV hp pAL)) :=
  M.rightSide.actChart_host O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
    (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on the corner `e calD` of its probe
and of its host chart, is the cut of `F(R_R)`** (Lemma 15.16: on matching corners). -/
theorem cellOwnCable_true :
    (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
        (cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
          cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)) ≫
        ((SDT).chainPassage.cable (SDT).matePassage).map =
      cellSelfCutTrue M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        ((cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
          cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ⊗ₘ
          cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) :=
  BimCat.shoreDataT_own_corner (SR) (QR) (M.toPair.srcWire O hV hp pR1 pL1)
    (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed
    ((SR).actChart (M.rightSide.hostZeta O hV hp pDR pAL) (M.rightSide.unitB O hV hp pAL))
    (shostR M.rightSide.r_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL))
    (cellActChart_host_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
    (M.cellSplitDRight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀)) (cellPos_idem' M O hV l₀ r₀)
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))

end SymPlGH.Evaluation.Odd.Record
