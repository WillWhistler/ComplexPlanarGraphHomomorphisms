module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsC4Zero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsC4One
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyState
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActMoves
public import SymPlGH.Evaluation.Odd.Record.PlaceImageTwist
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor at the first fused letter from the copy of the comparison code (Lemma 15.17)

Lemmas 15.17, 13.19 and 13.27.

The slot twist moves the image of a point at a slot to its image at the moved slot (`RNatCell.twist_sortImage`).
So the cut twist of the copy of the comparison code of the first fused letter at the slot `i`, recast onto the record
word of `H H`, is a bimodule state read on the twisted pins `F_t` and on the cut images `R(z y_J(h))` of the code at
the moved place (`RNatCell.unitValC_jCopy_legsState`, `RecordDatum.leftMulC_twist_rightMul`); these move through
`d` by the adjoint blocks (`RNatCell.rightCutMat_twistedPin_cutImage`), and the slice identity holds
(`RNatCell.legsSlice_zero`). So the conjugate by a renumbering `U` of `Σ_(t, h) F_t R(z y_J(h)) ⊗ X_(t h)`,
`X_(t h)` the head slices times the adjoint slice of the action of the comparison code by the legs, commutes with the
chart of the whole turned left action (`RNatCell.chartCommL_jCopy_zero`).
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


open scoped Notation.WHH_Hc0 Notation.YPb

/-- **The slot twist moves the image of a point of the comparison code at a slot to its image at the moved slot.** -/
theorem twist_sortImage (j : Fin 2)
    (hF : SortCopyField Y (NN) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) (g : (Rb).Perms)
    (h : ((NN).family.code (Sum.inr (RNatSort.comp j))).H) (t : (Rb).Reg) :
    X.L.complexEmbedding (((Rb).slotAction g *ᵥ fun t => (hF.image i h t).choose) t) =
      R'.image ⟨Sum.inr (RNatSort.comp j), h⟩
        ⟨Sum.inr (RNatSort.comp j), (Fintype.equivFin _).symm (g (Sum.inr (RNatSort.comp j)) i)⟩ t () := by
  have e1 := congrFun (X.bendWire_slotAction_copyImage E g (Sum.inr (RNatSort.comp j)) i h) t
  have hv : (X.L.complexEmbedding ∘ fun t => (hF.image i h t).choose) =
      R'.copyImage (Sum.inr (RNatSort.comp j)) i h := funext fun t => (hF.image i h t).choose_spec
  rw [RingHom.map_mulVec]
  exact (congrArg (fun v => (((Rb).slotAction g).map X.L.complexEmbedding *ᵥ v) t) hv).trans e1

open scoped Notation.vJ_YzJ_etc

set_option maxHeartbeats 300000 in
/-- **The pinned comparison-code factor at the first fused letter from the copy of the comparison code**
(Lemmas 15.17, 13.19 and 13.27): for a chart `χ` with legs natural for the extra words, L2 for its
twisted realized right leg, the copy of the comparison code of the first fused letter at the slot `i` cut by a
central `z` passing `d`, the twisted pins at the places `jL`, `jR` of the corner, the action of the comparison code by
the legs scaled by `c`, and a renumbering `U` matching the record words with the pair word, the conjugate by `U` of
`Σ_(t, h) F_t R(z y_J(h)) ⊗ X_(t h)` commutes with the chart of the whole turned left action, `y_J(h)` the image of the
point `h` at the moved slot and `X_(t h)` the head slices times the adjoint slice of the action. -/
theorem chartCommL_jCopy_zero (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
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
    (root : X.L.K) (hroot : X.L.complexEmbedding root ≠ 0)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp 0))))) {z : (Rn).Reg → X.L.K} (hz : (Rn).IsCentral z)
    (hcS : (Rn).SlotComm (wordPassage ((Rn).refPassage (X.adjoinWireDatum_laws E false)) [dW]) ((Rn).rightMul z))
    (hUW : cellWord Y (NN) R' X E (sc (.comp 0)).U = WHH)
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hzF : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0))
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (f : YPb → Wp)
    (hU : ∀ x u, U x u = if u = f x then 1 else 0) (e : Wp → Fin q × (Fin q × Unit))
    (hrow : ∀ x : YPb, e (f x) = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, e (f x) =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2))) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj U (∑ p : oneSlotPt S × (Hc0), (FkP g p.1 * YzJ p.2) ⊗ₖ
        ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 0) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 0) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0) p.2)ᴴ).submatrix
            e e)) := by
  have hs := RecordDatum.obimod_ocast (laws := RLaws) rfl hUW
    (obimod_ocut_otwist_jCopy Y L R' X E 0 hK hO hF root i g hz)
  have h0 := unitValC_jCopy_legsState Y L R' X E 0 hK hO hw hF root i g z hUW
  have hY : ∀ h : Hc0, (Rn).leftMulC z * (((Rn).slotAction g).map X.L.complexEmbedding *
      ((Rn).rightMul (vJ h)).map X.L.complexEmbedding * ((Rn).slotAction g⁻¹).map X.L.complexEmbedding) = YzJ h :=
    fun h => RecordDatum.leftMulC_twist_rightMul (RLaws) (realize_hm (NN) R' X E) g hz (vJ h)
  have hsS : (Rn).unitValC (RLaws) (RecordDatum.ocast (Rn) rfl hUW
      (RecordDatum.ocut (Rn) z (RecordDatum.otwist (RLaws) g (jCopy E hK hO hF root i)))) =
      ∑ p : (oneSlotPt S × Hc0) × Hc0, (FkP g p.1.1 * YzJ p.1.2) ⊗ₖ EcJ p := by
    refine h0.trans (Finset.sum_congr rfl fun p _ => ?_)
    exact congrArg (fun M => (FkP g p.1.1 * M) ⊗ₖ EcJ p) (hY p.1.2)
  have hB : ∀ (t : oneSlotPt S) (h : Hc0), RecordDatum.rightCutMat ((Rb).wordPassC (lawsb) [dW]) (FkP g t * YzJ h) =
      ∑ q : oneSlotPt S × Hc0, (FkP g q.1 * YzJ q.2) ⊗ₖ
        ((X.letterMoves R' E false dW (Sum.inl false) q.1.1 t.1 *
          X.letterMoves R' E false dW (Sum.inl true) q.1.2 t.2) *
          X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 0)) q.2 h) := fun t h =>
    rightCutMat_twistedPin_cutImage Y (NN) R' X E g jL jR
      ⟨Sum.inr (RNatSort.comp 0), (Fintype.equivFin _).symm (g (Sum.inr (RNatSort.comp 0)) i)⟩ hjL hjR yL hyL yR hyR
      (Sum.inr (RNatSort.comp 0)) (fun h' => (Rb).slotAction g *ᵥ vJ h')
      (fun h' t' => twist_sortImage Y L R' X E 0 hF i g h' t') hcS t h
  have hsl := legsSlice_zero Y L R' X E χ hw hc hχ hHw hzF hρ (X.L.complexEmbedding root) (fun p => EcJ p)
    (fun _ _ _ => rfl) U f hU e hrow hcol
  have hc' : X.L.complexEmbedding root / c ≠ 0 := div_ne_zero hroot hc
  exact chartCommL_legsMidAct_of_slices Y (NN) R' X E hK hO V B ξ v hH g χ hχ hNr hNl hA hs (fun h => YzJ h)
    (fun p => EcJ p) hsS
    (fun a b => X.letterMoves R' E false dW (Sum.inl false) a.1 b.1 *
      X.letterMoves R' E false dW (Sum.inl true) a.2 b.2)
    (fun a b => X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 0)) a b) hB U _ hc' hsl

open scoped Notation.Hc1D Notation.vJ1_YzJ1_etc

set_option maxHeartbeats 300000 in
/-- **The pinned comparison-code factor at the second fused letter from the copy of the comparison code**
(Lemmas 15.17, 13.19 and 13.27): for a chart `χ` with legs natural for the extra words, L2 for its
twisted realized right leg, the copy of the comparison code of the second fused letter at the slot `i` cut by a
central `z` passing `d`, the twisted pins at the places `jL`, `jR` of the corner, the action of the comparison code by
the legs scaled by `c`, and a matrix `U` renumbered from the unitary of the second pair, the conjugate by `U` of
`Σ_(t, h) F_t R(z y_J(h)) ⊗ X_(t h)` commutes with the chart of the whole turned left action, `y_J(h)` the image of the
point `h` at the moved slot and `X_(t h)` the head slices times the adjoint slice of the action. -/
theorem chartCommL_jCopy_one (M : pair.ShoreMatrices C finite S.charts)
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
    (root : X.L.K) (hroot : X.L.complexEmbedding root ≠ 0)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp 1))))) {z : (Rn).Reg → X.L.K} (hz : (Rn).IsCentral z)
    (hcS : (Rn).SlotComm (wordPassage ((Rn).refPassage (X.adjoinWireDatum_laws E false)) [dW]) ((Rn).rightMul z))
    (hUW : cellWord Y (NN) R' X E (sc (.comp 1)).U = WHH)
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hzF : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction
      (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1))
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (gU : YPb → Fin q × (Fin q × Unit))
    (e : Wp ≃ Fin q × (Fin q × Unit)) (hU : ∀ x w, U x w = pairOneSrc (period := period) D (gU x) (e w))
    (hrow : ∀ x : YPb, gU x = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, gU x =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2))) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj U (∑ p : oneSlotPt S × (Hc1D), (FkP g p.1 * YzJ1 p.2) ⊗ₖ
        ((placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) false 1) p.1.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) true 1) p.1.2)ᴴ *
          (placeSlice (openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1) p.2)ᴴ).submatrix
            e e)) := by
  have hs := RecordDatum.obimod_ocast (laws := RLaws) rfl hUW
    (obimod_ocut_otwist_jCopy Y L R' X E 1 hK hO hF root i g hz)
  have h0 := unitValC_jCopy_legsState Y L R' X E 1 hK hO hw hF root i g z hUW
  have hY : ∀ h : Hc1D, (Rn).leftMulC z * (((Rn).slotAction g).map X.L.complexEmbedding *
      ((Rn).rightMul (vJ1 h)).map X.L.complexEmbedding * ((Rn).slotAction g⁻¹).map X.L.complexEmbedding) = YzJ1 h :=
    fun h => RecordDatum.leftMulC_twist_rightMul (RLaws) (realize_hm (NN) R' X E) g hz (vJ1 h)
  have hsS : (Rn).unitValC (RLaws) (RecordDatum.ocast (Rn) rfl hUW
      (RecordDatum.ocut (Rn) z (RecordDatum.otwist (RLaws) g (jCopy E hK hO hF root i)))) =
      ∑ p : (oneSlotPt S × Hc1D) × Hc1D, (FkP g p.1.1 * YzJ1 p.1.2) ⊗ₖ EcJ1 p := by
    refine h0.trans (Finset.sum_congr rfl fun p _ => ?_)
    exact congrArg (fun M => (FkP g p.1.1 * M) ⊗ₖ EcJ1 p) (hY p.1.2)
  have hB : ∀ (t : oneSlotPt S) (h : Hc1D), RecordDatum.rightCutMat ((Rb).wordPassC (lawsb) [dW]) (FkP g t * YzJ1 h) =
      ∑ q : oneSlotPt S × Hc1D, (FkP g q.1 * YzJ1 q.2) ⊗ₖ
        ((X.letterMoves R' E false dW (Sum.inl false) q.1.1 t.1 *
          X.letterMoves R' E false dW (Sum.inl true) q.1.2 t.2) *
          X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 1)) q.2 h) := fun t h =>
    rightCutMat_twistedPin_cutImage Y (NN) R' X E g jL jR
      ⟨Sum.inr (RNatSort.comp 1), (Fintype.equivFin _).symm (g (Sum.inr (RNatSort.comp 1)) i)⟩ hjL hjR yL hyL yR hyR
      (Sum.inr (RNatSort.comp 1)) (fun h' => (Rb).slotAction g *ᵥ vJ h')
      (fun h' t' => twist_sortImage Y L R' X E 1 hF i g h' t') hcS t h
  have hsl := legsSlice_one Y L R' X E M hV χ hw hc hχ hHw hzF hρ (X.L.complexEmbedding root) (fun p => EcJ1 p)
    (fun _ _ _ => rfl) U gU e hU hrow hcol
  have hc' : X.L.complexEmbedding root / c ≠ 0 := div_ne_zero hroot hc
  exact chartCommL_legsMidAct_of_slices Y (NN) R' X E hK hO V B ξ v hH g χ hχ hNr hNl hA hs (fun h => YzJ1 h)
    (fun p => EcJ1 p) hsS
    (fun a b => X.letterMoves R' E false dW (Sum.inl false) a.1 b.1 *
      X.letterMoves R' E false dW (Sum.inl true) a.2 b.2)
    (fun a b => X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 1)) a b) hB U _ hc' hsl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
