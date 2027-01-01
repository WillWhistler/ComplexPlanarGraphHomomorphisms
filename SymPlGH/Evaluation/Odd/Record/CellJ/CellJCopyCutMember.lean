module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyChart
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCutMember
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor cut by a member at the fused letters (Lemma 15.17 and Theorem 15.1)

Lemma 15.17 and Theorem 15.1.

The uncut copy of the comparison code (`z = 1`) gives the commutation of the conjugate of
`Σ_(t, h) F_t R(y_J(h)) ⊗ X_(t h)` with the chart of the whole turned left action (`RNatCell.chartCommL_jCopy_zero`).
A central cut `c₀` whose cut of the vacuum projection of the host is its right cut commutes with the twisted pins and
with the chart of the whole turned action, which applies that projection first, so the cut factor
`Σ_(t, h) F_t (L_(c₀) R(y_J(h))) ⊗ X_(t h)` commutes as well (`RNatCell.chartCommL_jCopy_cutMem_zero`); no passage of
the fused letter by `c₀` enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.NN Notation.DtD Notation.Rn Notation.RLaws Notation.LObjY Notation.EActY Notation.Rb_3
  Notation.lawsb_3 Notation.Cfc_2 Notation.dW_2 Notation.HB Notation.wT Notation.wF

set_option hygiene false in
local notation "PkP" s:max => (show Matrix
    (WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (WordIdx (Rb).letterDim ((([dW] : List (Fin (Rb).letters)) ++ cellWord Y (NN) R' X E H) ++
      (cellWord Y (NN) R' X E H ++ [(Rb).dual dW]))) ℂ from
  ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
    (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)) (cellWordEquiv Y (NN) R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim)
      ((congrArg₂ (· ++ ·) (cellWord_tensor Y (NN) R' X E (wT) H) (cellWord_tensor Y (NN) R' X E H (wF))).trans
        (cellWord_tensor Y (NN) R' X E (wT ⊗ H) (H ⊗ wF))))))

set_option hygiene false in
local notation "FkP" k:max s:max =>
  rightMulM (show Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ from Cd.compMul R'.ι)
    (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
  fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ())

open scoped Notation.YB Notation.CBaseY Notation.AlphY Notation.PosEY


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}
  (L : CrossLaws (DtD)) {Cd : (NN).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NN).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NN).charged) (NN).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


open scoped Notation.WHH_Hc0 Notation.YPb Notation.vJ_YzJ_etc

set_option maxHeartbeats 300000 in
/-- **The pinned comparison-code factor at the first fused letter cut by a member** (Lemma 15.17 and Theorem 15.1). -/
theorem chartCommL_jCopy_cutMem_zero (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
    (v : V.V) (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (g : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) (hHw : cellWireWords Y H)
    (hNr : CellNatural Y (NN) R' X E (Y.cellLegRW χ)) (hNl : CellNatural Y (NN) R' X E (Y.cellLegLW χ))
    (hA : (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y (NN) R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y (NN) R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb)
            (legRWO Y (NN) R' X E hK hO g χ hχ (d := dW) (x := cellWord Y (NN) R' X E H) rfl rfl) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb)
          (legRWO Y (NN) R' X E hK hO g χ hχ (d := dW) (x := cellWord Y (NN) R' X E H) rfl rfl)) ≫
        V.wholeTurnedR B ξ v hH)
    (hw : ∀ j, ((DtD) (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hF : SortCopyField Y (NN) R' (diagRho sc Dd 0) (RNatSort.comp 0) (sortsLeftD_G_comp Y L 0) X)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp 0)))))
    (hUW : cellWord Y (NN) R' X E (sc (.comp 0)).U = WHH)
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0))
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (f : YPb → Wp)
    (hU : ∀ x u, U x u = if u = f x then 1 else 0) (hUU : U * Uᴴ = 1) (hiso : Uᴴ * U = 1)
    (e : Wp → Fin q × (Fin q × Unit))
    (hrow : ∀ x : YPb, e (f x) = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, e (f x) =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2)))
    {c₀ : (Rb).Reg → X.L.K} (hc₀ : (Rb).IsCentral c₀)
    (hc₀p : RecordDatum.ocut (Rb) c₀ (V.e v) = RecordDatum.rcut (lawsb) c₀ (V.e v))
    (yJ : (Hc0) → (Rb).Reg → X.L.K)
    (hyJ : ∀ h, yJ h = (Rb).slotAction g *ᵥ (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj U (∑ p : oneSlotPt S × (Hc0), (FkP g p.1 * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit (yJ p.2))).map X.L.complexEmbedding)) ⊗ₖ
        ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 0) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 0) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0) p.2)ᴴ).submatrix
            e e)) := by
  obtain rfl : yJ = fun h => (Rb).slotAction g *ᵥ (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K) :=
    funext hyJ
  have hz : (Rn).IsCentral (Rn).unit := RecordDatum.isCentral_unit (RLaws)
  have hcS : (Rn).SlotComm (wordPassage ((Rn).refPassage (X.adjoinWireDatum_laws E false)) [dW])
      ((Rn).rightMul (Rn).unit) :=
    RecordDatum.slotComm_rightMul_of_letterCentralOn (RLaws) (ls := Set.univ)
      (RecordDatum.letterCentral_unit (laws := RLaws))
      [dW] (fun _ _ => Set.mem_univ _)
  have h0 := chartCommL_jCopy_zero Y L R' X E hK hO V B ξ v hH g χ hχ hHw hNr hNl hA hw hF 1
    (by rw [map_one]; exact one_ne_zero) i hz hcS hUW
    jL jR hjL hjR yL hyL yR hyR hc (cellLegL_cut Y χ) hρ U f hU e hrow hcol
  have hAc : ∀ p : oneSlotPt S × Hc0, FkP g p.1 * (Rb).leftMulC c₀ = (Rb).leftMulC c₀ * FkP g p.1 := by
    intro p
    have e := RecordDatum.leftMulC_comm_frobRight (lawsb) (realize_hm (NN) R' X E) c₀
      (Matrix.of fun k (_ : Unit) => (((Rb).slotAction g).map X.L.complexEmbedding *ᵥ
        fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y p.1)) tP ()) k)
    kernel_exact e.symm
  have r := RecordDatum.chartCommL_pieceConj_member (lawsb) (V.wholeFusedLact B ξ v hH true) c₀
    (RecordDatum.RecordVacua.chartCommL_cut_wholeFused_true B ξ v hH hc₀ hc₀p) U hUU hiso
    (fun p : oneSlotPt S × Hc0 => FkP g p.1)
    (fun p => ((Rb).rightMul ((Rb).prod (Rb).unit ((Rb).slotAction g *ᵥ
      (fun t => (hF.image i p.2 t).choose : (Rb).Reg → X.L.K)))).map X.L.complexEmbedding) hAc
    (fun p => ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 0) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 0) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0) p.2)ᴴ).submatrix
            e e) h0
  kernel_exact r

open scoped Notation.Hc1D

set_option maxHeartbeats 300000 in
/-- **The pinned comparison-code factor at the second fused letter cut by a member** (Lemma 15.17 and Theorem 15.1). -/
theorem chartCommL_jCopy_cutMem_one (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, ((DtD) t).passV m = restrictProbePassage (srcMat D m) (((DtD) t).passW m))
    (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
    (v : V.V) (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (g : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) (hHw : cellWireWords Y H)
    (hNr : CellNatural Y (NN) R' X E (Y.cellLegRW χ)) (hNl : CellNatural Y (NN) R' X E (Y.cellLegLW χ))
    (hA : (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y (NN) R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y (NN) R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb)
            (legRWO Y (NN) R' X E hK hO g χ hχ (d := dW) (x := cellWord Y (NN) R' X E H) rfl rfl) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb)
          (legRWO Y (NN) R' X E hK hO g χ hχ (d := dW) (x := cellWord Y (NN) R' X E H) rfl rfl)) ≫
        V.wholeTurnedR B ξ v hH)
    (hw : ∀ j, ((DtD) (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hF : SortCopyField Y (NN) R' (diagRho sc Dd 1) (RNatSort.comp 1) (sortsLeftD_G_comp Y L 1) X)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp 1)))))
    (hUW : cellWord Y (NN) R' X E (sc (.comp 1)).U = WHH)
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction
      (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1))
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (gU : YPb → Fin q × (Fin q × Unit))
    (e : Wp ≃ Fin q × (Fin q × Unit)) (hU : ∀ x w, U x w = pairOneSrc (period := period) D (gU x) (e w))
    (hUU : U * Uᴴ = 1) (hiso : Uᴴ * U = 1)
    (hrow : ∀ x : YPb, gU x = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, gU x =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2)))
    {c₀ : (Rb).Reg → X.L.K} (hc₀ : (Rb).IsCentral c₀)
    (hc₀p : RecordDatum.ocut (Rb) c₀ (V.e v) = RecordDatum.rcut (lawsb) c₀ (V.e v))
    (yJ : (Hc1D) → (Rb).Reg → X.L.K)
    (hyJ : ∀ h, yJ h = (Rb).slotAction g *ᵥ (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj U (∑ p : oneSlotPt S × (Hc1D), (FkP g p.1 * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit (yJ p.2))).map X.L.complexEmbedding)) ⊗ₖ
        ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 1) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 1) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1) p.2)ᴴ).submatrix
            e e)) := by
  obtain rfl : yJ = fun h => (Rb).slotAction g *ᵥ (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K) :=
    funext hyJ
  have hz : (Rn).IsCentral (Rn).unit := RecordDatum.isCentral_unit (RLaws)
  have hcS : (Rn).SlotComm (wordPassage ((Rn).refPassage (X.adjoinWireDatum_laws E false)) [dW])
      ((Rn).rightMul (Rn).unit) :=
    RecordDatum.slotComm_rightMul_of_letterCentralOn (RLaws) (ls := Set.univ)
      (RecordDatum.letterCentral_unit (laws := RLaws))
      [dW] (fun _ _ => Set.mem_univ _)
  have h0 := chartCommL_jCopy_one Y L R' X E hK hO M hV V B ξ v hH g χ hχ hHw hNr hNl hA hw hF 1
    (by rw [map_one]; exact one_ne_zero) i hz hcS hUW
    jL jR hjL hjR yL hyL yR hyR hc (cellLegL_cut Y χ) hρ U gU e hU hrow hcol
  have hAc : ∀ p : oneSlotPt S × Hc1D, FkP g p.1 * (Rb).leftMulC c₀ = (Rb).leftMulC c₀ * FkP g p.1 := by
    intro p
    have e := RecordDatum.leftMulC_comm_frobRight (lawsb) (realize_hm (NN) R' X E) c₀
      (Matrix.of fun k (_ : Unit) => (((Rb).slotAction g).map X.L.complexEmbedding *ᵥ
        fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y p.1)) tP ()) k)
    kernel_exact e.symm
  have r := RecordDatum.chartCommL_pieceConj_member (lawsb) (V.wholeFusedLact B ξ v hH true) c₀
    (RecordDatum.RecordVacua.chartCommL_cut_wholeFused_true B ξ v hH hc₀ hc₀p) U hUU hiso
    (fun p : oneSlotPt S × Hc1D => FkP g p.1)
    (fun p => ((Rb).rightMul ((Rb).prod (Rb).unit ((Rb).slotAction g *ᵥ
      (fun t => (hF.image i p.2 t).choose : (Rb).Reg → X.L.K)))).map X.L.complexEmbedding) hAc
    (fun p => ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 1) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 1) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1) p.2)ᴴ).submatrix
            e e) h0
  kernel_exact r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
