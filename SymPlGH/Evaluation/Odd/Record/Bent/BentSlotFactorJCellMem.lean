module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyCutMember
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotTranslation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor of a slot piece cut by a member, in the form of the bent datum
(Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

As `RNatCell.chartCommL_bentJ_zero` and `RNatCell.chartCommL_bentJ_one`, with the cut image `L_(c₀) R(1 y_J(h))` of a
central `c₀` whose cut of the vacuum projection of the host is its right cut, in place of a cut passing the fused
letter: the cut factor of the copy commutes through the vacuum projection (`RNatCell.chartCommL_jCopy_cutMem_zero`,
`RNatCell.chartCommL_jCopy_cutMem_one`), giving `RNatCell.chartCommL_bentJMem_zero`, `RNatCell.chartCommL_bentJMem_one`.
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


open scoped Notation.WHH_Hc0 Notation.YPb Notation.YPs_csd_etc

set_option maxHeartbeats 400000 in
/-- **The pinned comparison-code factor of a slot piece of the first fused letter at the bent
datum** (Lemmas 13.19 and 15.17): for a chart `χ` with legs natural for the extra words and L2 for
its twisted realized right leg, the images
`y_L`, `y_R` of the points of the shores at the places of the corner moved by `g`, the images `y_J` of the points of
the comparison code at a place `j_J`, the leg action `legA` equal to the action of the comparison code by the legs
scaled by `c`, a matrix `P` of the piece on the pair word of a side `s = true` that, renumbered to `true`, is a
unitary selector of `f`, and coordinates `e` undoing `f`, the conjugate by `P` of
`Σ_(t, h) (R(1 y_L(t₁)) R(1 y_R(t₂))) (L_(c₀) R(1 y_J(h))) ⊗ (SL_t legA_h)′` commutes with the chart of the whole
turned left action at the side `s`. -/
theorem chartCommL_bentJMem_zero (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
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
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction (opa0))
    {s : Bool} (hs : s = true) {Wp : Type} [Fintype Wp] [DecidableEq Wp] (Pm : Matrix (YPs s) Wp ℂ)
    (f : YPb → Wp) (hU : ∀ x u, Pm.submatrix (csd).symm id x u = if u = f x then 1 else 0)
    (hUU : Pm.submatrix (csd).symm id * (Pm.submatrix (csd).symm id)ᴴ = 1)
    (hiso : (Pm.submatrix (csd).symm id)ᴴ * Pm.submatrix (csd).symm id = 1)
    (hT : [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      [RecordDatum.wireDual, RecordDatum.wire])
    (e : Wp → Fin q × (Fin q × Unit))
    (hfe : ∀ x : YPb, e (f x) = (show Fin q × (Fin q × Unit) from Equiv.cast (congrArg (WordIdx (Rb).letterDim) hT) x))
    {c₀ : (Rb).Reg → X.L.K} (hc₀ : (Rb).IsCentral c₀)
    (hc₀p : RecordDatum.ocut (Rb) c₀ (V.e v) = RecordDatum.rcut (lawsb) c₀ (V.e v))
    (jJ : Cd.PlaceQ) (yJ : (Hc0) → (Rb).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨Sum.inr (RNatSort.comp 0), h⟩ jJ t ())
    (legA : (Hc0) → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hlegA : ∀ h, legA h = (placeSlice (opa0) h)ᴴ) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH s))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s])
      (RecordDatum.pieceConj Pm (∑ t : oneSlotPt S × (Hc0), ((aYc t.1.1 * bYc t.1.2) * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit (yJ t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SL0 false t.1.1 * SL0 true t.1.2 * legA t.2).submatrix e e)) := by
  refine RecordDatum.RecordVacua.chartCommL_wholeFusedLact_side V B ξ v hH hs Pm _ ?_
  rcases yJ_twisted_or_zero Y L R' X E 0 hF g jJ yJ hyJ with ⟨-, rfl⟩ | ⟨i, hyJ'⟩
  · have h0 : (∑ t : oneSlotPt S × (Hc0), ((aYc t.1.1 * bYc t.1.2) * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit ((0 : (Hc0) → (Rb).Reg → X.L.K) t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SL0 false t.1.1 * SL0 true t.1.2 * legA t.2).submatrix e e) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Pi.zero_apply, RecordDatum.rightMul_prod_zero_map, Matrix.mul_zero, Matrix.mul_zero,
        Matrix.zero_kronecker]
    have hz : RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
        ((Rb).wordPassC (lawsb) (V.host v))
        (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
        (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) 0) := by
      rw [RecordDatum.pieceConj_zero]
      exact RecordDatum.chartCommL_zero _ _ _
    exact (congrArg (fun M => RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb)
      (V.wholeFusedLact B ξ v hH true)) ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) M)) h0).mpr hz
  · have hsum := sum_pins_congr (fun p : oneSlotPt S => aYc p.1 * bYc p.2) (fun p : oneSlotPt S => FkP g p)
      (fun p => placeLifts_mul_eq_twistedPin Y (NN) R' X E g jL jR hjL hjR yL hyL yR hyR p)
      (fun h : Hc0 => (Rb).leftMulC c₀ * ((Rb).rightMul ((Rb).prod (Rb).unit (yJ h))).map X.L.complexEmbedding)
      (fun t : oneSlotPt S × Hc0 => SL0 false t.1.1 * SL0 true t.1.2 * legA t.2)
      (fun t : oneSlotPt S × Hc0 => SL0 false t.1.1 * SL0 true t.1.2 * (placeSlice (opa0) t.2)ᴴ)
      (fun t => by rw [hlegA]) e
    have hUW := cellWord_comp_eq_of_kept Y L R' X E (H := H) 0 (hw 0)
    have r := chartCommL_jCopy_cutMem_zero Y L R' X E hK hO V B ξ v hH g χ hχ hHw hNr hNl hA hw hF i hUW jL jR hjL hjR
      yL hyL yR hyR hc hρ (Pm.submatrix (csd).symm id) f hU hUU hiso e
      (fun x => (hfe x).trans (record_pairCoord_row Y L R' X E hT x))
      (fun x => (hfe x).trans (record_pairCoord_col Y L R' X E hT x)) hc₀ hc₀p yJ hyJ'
    exact (congrArg (fun M => RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb)
      (V.wholeFusedLact B ξ v hH true)) ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) M)) hsum).mpr r

open scoped Notation.Hc1_opa1_etc

set_option maxHeartbeats 400000 in
/-- **The pinned comparison-code factor of a slot piece of the second fused letter at the bent
datum** (Lemmas 13.19 and 15.17): for a chart `χ` with legs natural for the extra words and L2 for
its twisted realized right leg, the images
`y_L`, `y_R` of the points of the shores at the places of the corner moved by `g`, the images `y_J` of the points of
the comparison code at a place `j_J`, the leg action `legA` equal to the action of the comparison code by the legs
scaled by `c`, a matrix `P` of the piece on the pair word of a side `s = true` that, renumbered to `true`, is the
unitary of the second pair read on the wire coordinates `gU` and the coordinates `e` of the slot piece, the conjugate
by `P` of `Σ_(t, h) (R(1 y_L(t₁)) R(1 y_R(t₂))) (L_(c₀) R(1 y_J(h))) ⊗ (SL_t legA_h)′` commutes with the chart of the
whole turned left action at the side `s`. -/
theorem chartCommL_bentJMem_one (M : pair.ShoreMatrices C finite S.charts)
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
    (jL jR : Cd.PlaceQ) (hjL : jL = cellPlace Y (NN) R' X E g 0) (hjR : jR = cellPlace Y (NN) R' X E g 1)
    (yL : ((NN).family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NN).family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    {c : ℂ} (hc : c ≠ 0)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction (opa1))
    {s : Bool} (hs : s = true) {Wp : Type} [Fintype Wp] [DecidableEq Wp] (Pm : Matrix (YPs s) Wp ℂ)
    (gU : YPb → Fin q × (Fin q × Unit)) (e : Wp ≃ Fin q × (Fin q × Unit))
    (hU : ∀ x u, Pm.submatrix (csd).symm id x u = pairOneSrc (period := period) D (gU x) (e u))
    (hUU : Pm.submatrix (csd).symm id * (Pm.submatrix (csd).symm id)ᴴ = 1)
    (hiso : (Pm.submatrix (csd).symm id)ᴴ * Pm.submatrix (csd).symm id = 1)
    (hT : [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      [RecordDatum.wireDual, RecordDatum.wire])
    (hgU : ∀ x : YPb, gU x = (show Fin q × (Fin q × Unit) from Equiv.cast (congrArg (WordIdx (Rb).letterDim) hT) x))
    {c₀ : (Rb).Reg → X.L.K} (hc₀ : (Rb).IsCentral c₀)
    (hc₀p : RecordDatum.ocut (Rb) c₀ (V.e v) = RecordDatum.rcut (lawsb) c₀ (V.e v))
    (jJ : Cd.PlaceQ) (yJ : (Hc1) → (Rb).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨Sum.inr (RNatSort.comp 1), h⟩ jJ t ())
    (legA : (Hc1) → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hlegA : ∀ h, legA h = (placeSlice (opa1) h)ᴴ) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH s))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s])
      (RecordDatum.pieceConj Pm (∑ t : oneSlotPt S × (Hc1), ((aYc t.1.1 * bYc t.1.2) * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit (yJ t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SL1 false t.1.1 * SL1 true t.1.2 * legA t.2).submatrix e e)) := by
  refine RecordDatum.RecordVacua.chartCommL_wholeFusedLact_side V B ξ v hH hs Pm _ ?_
  rcases yJ_twisted_or_zero Y L R' X E 1 hF g jJ yJ hyJ with ⟨-, rfl⟩ | ⟨i, hyJ'⟩
  · have h0 : (∑ t : oneSlotPt S × (Hc1), ((aYc t.1.1 * bYc t.1.2) * ((Rb).leftMulC c₀ *
        ((Rb).rightMul ((Rb).prod (Rb).unit ((0 : (Hc1) → (Rb).Reg → X.L.K) t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SL1 false t.1.1 * SL1 true t.1.2 * legA t.2).submatrix e e) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Pi.zero_apply, RecordDatum.rightMul_prod_zero_map, Matrix.mul_zero, Matrix.mul_zero,
        Matrix.zero_kronecker]
    have hz : RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
        ((Rb).wordPassC (lawsb) (V.host v))
        (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
        (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) 0) := by
      rw [RecordDatum.pieceConj_zero]
      exact RecordDatum.chartCommL_zero _ _ _
    exact (congrArg (fun M => RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb)
      (V.wholeFusedLact B ξ v hH true)) ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) M)) h0).mpr hz
  · have hsum := sum_pins_congr (fun p : oneSlotPt S => aYc p.1 * bYc p.2) (fun p : oneSlotPt S => FkP g p)
      (fun p => placeLifts_mul_eq_twistedPin Y (NN) R' X E g jL jR hjL hjR yL hyL yR hyR p)
      (fun h : Hc1 => (Rb).leftMulC c₀ * ((Rb).rightMul ((Rb).prod (Rb).unit (yJ h))).map X.L.complexEmbedding)
      (fun t : oneSlotPt S × Hc1 => SL1 false t.1.1 * SL1 true t.1.2 * legA t.2)
      (fun t : oneSlotPt S × Hc1 => SL1 false t.1.1 * SL1 true t.1.2 * (placeSlice (opa1) t.2)ᴴ)
      (fun t => by rw [hlegA]) e
    have hUW := cellWord_comp_eq_of_kept Y L R' X E (H := H) 1 (hw 1)
    have r := chartCommL_jCopy_cutMem_one Y L R' X E hK hO M hV V B ξ v hH g χ hχ hHw hNr hNl hA hw hF i hUW jL jR hjL
      hjR yL hyL yR hyR hc hρ (Pm.submatrix (csd).symm id) gU e hU hUU hiso
      (fun x => (hgU x).trans (record_pairCoord_row Y L R' X E hT x))
      (fun x => (hgU x).trans (record_pairCoord_col Y L R' X E hT x)) hc₀ hc₀p yJ hyJ'
    exact (congrArg (fun M => RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb)
      (V.wholeFusedLact B ξ v hH true)) ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj (Pm.submatrix (csd).symm id) M)) hsum).mpr r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
