module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJointCorner
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSideActual
public import SymPlGH.Evaluation.Odd.Structure.CellPadChart
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the pad is range-actual (Lemmas 15.16 and 15.17)

Lemma 15.16 (the chart `G` of the fine host `C = D_R ⊗ D_L` onto `Z`), Section 15 (`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`
`C` is the fine host `C_0`), Lemma 15.17 (the C-actions on `Wᵛ e` and `eW`), Section 15 (the natural maps of the
palette are actual).

Over an actual class with the base memberships of the two shores (`JointBase`), at a cell `c = (l, r)`:

* `leftFineIncidence_mem`: the fine incidence `J_L : D_L → A_L` is a member from the fine chart to the pin chart of
  `A_L`;
* `JointBase.rangeActual_fineL`: its opening `F(D_L) → F(A_L)` is range-actual;
* `JointBase.rangeActual_cellFineIncl`: the fine host `F(D_R) ⊗ F(D_L)` in the mirror S-host (`cellFineIncl`) is
  range-actual;
* `ShorePackages.padChart_comp_cutPairIncl`: the chart on the pad followed by the inclusion of the pad is the host
  chart carried by the cut wire, followed by the two-sided cut;
* `JointBase.rangeActual_cellPadChart`: the chart of the fine host on the pad, included into `W Wᵛ`, is range-actual;
* `JointBase.rangeActual_cellHostPad`: **the chart of the host letters on the pad, included into `W Wᵛ`, is
  range-actual**: the adjoint of the corners `e calD ⊗ e calA` in the probes, their splittings into
  `F(D_R) ⊗ F(D_L)` and the chart of the fine host.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The chart on the pad through the cut wire -/

namespace SymPlGH.Evaluation.Odd.Chains.BimCat.ShorePackages

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W' : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W'} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W' hidem hstar c seed dim own opp)
  {W : BimCat F} (u : W' ⟶ W)
  (z₀ : K) (hz₀ : ∀ a, z₀ * a = a * z₀) (hidem₀ : z₀ * z₀ = z₀) (hstar₀ : star z₀ = z₀)
  {H : BimCat F} (ι₀ : H ⟶ S.H.Z.obj)

/-- **The chart on the pad followed by the inclusion of the pad** is the host chart carried into `W Wᵛ` by the cut
wire `j u` and its conjugate, followed by the two-sided cut. -/
theorem padChart_comp_cutPairIncl :
    S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀ ≫ cutPairIncl z₀ hz₀ W hidem₀ hstar₀ =
      ι₀ ≫ (adj S.H.s ≫ ((cutι z hz W' hidem hstar ≫ u) ⊗ₘ conjHom (cutι z hz W' hidem hstar ≫ u))) ≫
        (adj (cutPairIncl z₀ hz₀ W hidem₀ hstar₀) ≫ cutPairIncl z₀ hz₀ W hidem₀ hstar₀) := by
  rw [padChart, hostChart, wireIncl, conjHom_comp]
  simp only [Category.assoc]
  exact congrArg (ι₀ ≫ adj S.H.s ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)))

end SymPlGH.Evaluation.Odd.Chains.BimCat.ShorePackages

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

/-! ### The fine incidence of the left shore -/

section FineLeft

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)

include xfer in
/-- **The fine incidence `J_L : D_L → A_L`** is a member from the fine chart to the pin chart of `A_L`. -/
theorem leftFineIncidence_mem :
    fineIncidence S.charts.right ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftHostAL M).word) (shores (leftHostAL M).word) (currents (leftHostAL M).word)
      (currents (leftHostAL M).word) (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
      (wordPinChart (leftHostAL M).word) := by
  have h := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (wordPinChart (leftHostAL M).word) (wordPinChart (leftHostAL M).word) (fineIncidence S.charts.right) 1
    (fineIncidence S.charts.right)).mpr (by rw [Matrix.one_mul]; exact (leftFine M xfer).proj_mem)
  rwa [Matrix.mul_one] at h

end FineLeft

section JointPad

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg}
  {pDL : CPass O.res V M.DL} {pAR : CPass O.res V M.AR} {pL1 : CPass O.res V M.L1}
  {pLv : CPass O.res V M.Lv} {pAL : CPass O.res V M.AL} {pR1 : CPass O.res V M.R1}
  {pRv : CPass O.res V M.Rv} {pDR : CPass O.res V M.DR} {positive : 0 < q}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}
  (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots act)

include hb in
/-- **The opening of the fine incidence `J_L : D_L → A_L` is range-actual** over a class with the base
memberships. -/
theorem JointBase.rangeActual_fineL :
    RangeActual act (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL)))
      (carrierHom O.res hV hp M.fine_hom pDL pAL) := by
  have h := hb.wordHom (u := .letter (Sum.inr false)) (v := .letter (Sum.inl ShoreCharged.AL)) M.fine_hom
    (leftFineIncidence_mem M xfer)
  refine RangeActual.ofBase (baseHom_mem_of_eq _ ?_ h)
  show carrierHom O.res hV hp M.fine_hom pDL pAL = 𝟙 _ ≫ carrierHom O.res hV hp M.fine_hom pDL pAL ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (i : Fin (O.n + 2)) (hi : O.sort i = true)
  (posi : (InducedCategory.homMk (M.leftSide.posUnit O hV i) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
  (i' : Fin (O.n + 2)) (hi' : O.sort i' = false)
  (posi' : (InducedCategory.homMk (M.rightSide.posUnit O hV i') :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)

/-- **The fine host in the mirror S-host is range-actual** (Lemma 15.16): `1 ⊗ J_L` read through the tensor comparison
of the S-host. -/
theorem JointBase.rangeActual_cellFineIncl :
    RangeActual act (rangeTensor _ (hb.rightSideInputs hw i' hi' posi').rD (hb.leftSideInputs hw i hi posi).rD)
      (hb.rightSideInputs hw i' hi' posi').hostRange (M.cellFineIncl O hV hp pDL pDR pAL) := by
  refine (((RangeActual.id (hb.rightSideInputs hw i' hi' posi').rD).tensor hb.rangeActual_fineL).comp
    (hb.rightSideInputs hw i' hi' posi').host_hom).congr ?_
  have e := carrierTensorIso_natural O.res hV hp (Carrier.Hom.id M.DR) M.fine_hom pDR pDL
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL) pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
  rw [carrierHom_id] at e
  exact e.symm

section Cell

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (posi : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
  (posi' : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
  (hpos : (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)

open scoped RNatCell.Notation.SIL_SIR_etc

include hpos in
/-- **The chart of the fine host on the pad, included into `W Wᵛ`, is range-actual** (Lemma 15.16): the
fine host in the mirror S-host, the adjoint of its host map, the cut mirror wire carried into `W` by the source
identification and its conjugate, and the two-sided cut by the position of the cell. -/
theorem JointBase.rangeActual_cellPadChart :
    RangeActual act (rangeTensor _ (SIR).rD (SIL).rD) (rangeTensor _ (SIL).rW (SIL).rangeWd)
      (M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c ≫ (PadI)) := by
  have hz : (InducedCategory.homMk (BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual := by
    rw [← M.leftPosS_comp_rightPosS O hV c]
    exact hpos
  have hcut : RangeActual act (rangeTensor _ (SIL).rW (SIL).rangeWd) (rangeTensor _ (SIL).rW (SIL).rangeWd)
      (BimCat.adj (PadI) ≫ (PadI)) :=
    ((RangeActual.unitLeft hz _).comp (RangeActual.unitRight hz _)).congr (by
      rw [BimCat.cutPairIncl_range]
      rfl)
  have hj : RangeActual act (SIR).rangeM (SIL).rW
      (M.rightSide.carryCut O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false c.1) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1)) :=
    (SIR).jM.comp hb.rangeActual_srcWire
  have hconj := hb.rangeActual_conjCarryR hw (M.outerFamily.slotAt O.sort true c.2)
    (M.outerFamily.sort_slotAt true c.2) posi (M.outerFamily.slotAt O.sort false c.1)
    (M.outerFamily.sort_slotAt false c.1) posi'
  refine ((hb.rangeActual_cellFineIncl hw _ _ posi _ _ posi').comp
    (((SIR).hostMap.adjoint.comp (hj.tensor hconj)).comp hcut)).congr ?_
  exact (BimCat.ShorePackages.padChart_comp_cutPairIncl (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c)
    (M.srcWire O hV hp pR1 pL1) (M.cellPos O hV c) (M.cellPos_central O hV c) (M.cellPos_mul_self O hV c)
    (M.cellPos_star O hV c) (M.cellFineIncl O hV hp pDL pDR pAL)).symm

include hpos in
/-- **The chart of the host letters on the pad, included into `W Wᵛ`, is range-actual** (Lemmas 15.16 and 15.17): the
adjoint of the corners `e calD ⊗ e calA` in the two descended probes, their splittings into `F(D_R) ⊗ F(D_L)` and the
chart of the fine host on the pad, for range-actual seed gauges of the two shores. -/
theorem JointBase.rangeActual_cellHostPad {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ}
    (hVe : CornerData (cornerAlg hV) Ve) (hpe : Ve * Veᴴ ∈ cornerAlg hV)
    (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))
    (gaugeL : RangeActual act (SIL).rangeD (SIL).rangeP (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData.gauge)
    (gaugeR : RangeActual act (SIR).rangeD (SIR).rangeP (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData.gauge) :
    RangeActual act (rangeTensor _ (SIR).rangeP (SIL).rangeP) (rangeTensor _ (SIL).rW (SIL).rangeWd)
      (BimCat.adj (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ⊗ₘ
          cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) ≫
        ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j ⊗ₘ
          (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j) ≫
        M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c ≫ (PadI)) := by
  have hA := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hca
      (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz) (SIL).rangeD (SIL).rangeP (SIL).rD
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz) gaugeL (SIL).j_d
  have hB := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hca
      (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz) (SIR).rangeD (SIR).rangeP (SIR).rD
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz) gaugeR (SIR).j_d
  have hjA := RangeActual.split_j hpos (SIL).rD (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
  have hjB := RangeActual.split_j hpos (SIR).rD (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
  exact ((hB.tensor hA).adjoint.comp ((hjB.tensor hjA).comp
    (hb.rangeActual_cellPadChart hw c posi posi' hpos))).congr rfl

end Cell

end JointPad

end SymPlGH.Evaluation.Odd.Record
