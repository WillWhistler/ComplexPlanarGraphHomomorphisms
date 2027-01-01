module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedMidActPinsSmul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsTwistPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePinsProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegCommRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor of a slot piece from the middle action of the moved legs of a chart
(Lemma 15.17)

Lemma 15.17.

For a chart `χ : H → W Wᵛ` of the cell the twisted realized right leg `f : d x → d` (`RNatCell.legRWO`) is the twisted
realization of the right leg on `d` (`RNatCell.legRWO_eq_twistedLegR`), so the whole turned left action of vacua with
realized block data commutes with it (`RNatCell.wholeTurnedR_legComm_legRWO`). With the twisted realized left leg `g`,
`U(f ⊗ g)` is read on the twisted pins (`RNatCell.unitValC_legsTwist_pins`), which are orthogonal idempotents. So a
state `s` of the record word `x y` read on the twisted pins and on images `Y_z` moving through `d`, whose middle action
`(f ⊗ g)(1 ⊗ s ⊗ 1)` has slices `c U X_(t z) U†`, gives a factor `Σ_(t, z) F_t Y_z ⊗ X_(t z)` whose conjugate by `U`
commutes with the chart of the whole turned left action (`RNatCell.chartCommL_legsMidAct_of_slices`): the assembly of
the pinned comparison-code factor from the slice identity of Lemma 15.17.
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

open scoped Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3 Notation.Cfc Notation.dW_2
  Notation.HB Notation.wT Notation.wF

set_option hygiene false in
local notation "PkP" s:max => (show Matrix
    (WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (WordIdx (Rb).letterDim ((([dW] : List (Fin (Rb).letters)) ++ cellWord Y N R' X E H) ++
      (cellWord Y N R' X E H ++ [(Rb).dual dW]))) ℂ from
  ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
    (cellWordEquiv Y N R' X E (wT ⊗ wF)) (cellWordEquiv Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim)
      ((congrArg₂ (· ++ ·) (cellWord_tensor Y N R' X E (wT) H) (cellWord_tensor Y N R' X E H (wF))).trans
        (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF))))))

set_option hygiene false in
local notation "FkP" k:max s:max =>
  rightMulM (show Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ from Cd.compMul R'.ι)
    (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
  fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ())

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The twisted realized right leg on `d` is the twisted realization of the right leg.** -/
theorem legRWO_eq_twistedLegR (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) :
    legRWO Y N R' X E hK hO k χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl =
      twistedLegR Y N R' X E hK hO k (Y.cellLegRW χ) (cellLegRW_actual Y hχ) := by
  unfold legRWO twistedLegR
  exact (RecordDatum.otwist_ocast _ k _ _ _).symm

/-- **L2 for the twisted realized right leg of a chart** (Lemma 15.17). -/
theorem wholeTurnedR_legComm_legRWO (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passD v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b true))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocks χ)
    (hχn : Y.LegsNatural χ) (hχ : χ.hom ∈ (EActY).actual) (hNr : CellNatural Y N R' X E (Y.cellLegRW χ)) :
    (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y N R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb) (legRWO Y N R' X E hK hO k χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb)
          (legRWO Y N R' X E hK hO k χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl)) ≫
        V.wholeTurnedR B ξ v hH := by
  rw [legRWO_eq_twistedLegR]
  exact wholeTurnedR_legComm_realNat Y N R' X E hK hO hpiv V B hB k v ξ hH hP hF he he₀ hE χ hχc hχn
    (cellLegRW_actual Y hχ) hNr

/-- **The pinned comparison-code factor from the slices of the middle action of the moved legs** (Lemma 15.17): for a
chart `χ` with legs natural for the extra words, the twisted realized legs `f`, `g`, the whole turned left action
commuting with `f`, a bimodule state `s` on `x y` read on the twisted pins `F_t` and on images `Y_z` moving through
`d`, and the slice identity `P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = c U X_(t z) U†` (`c ≠ 0`, `P_t` the pinned reading of
`cellLegRW χ ⊗ cellLegLW χ`), the conjugate `pieceConj U (Σ_(t, z) F_t Y_z ⊗ X_(t z))` commutes with the chart of the
whole turned left action. -/
theorem chartCommL_legsMidAct_of_slices (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
    (v : V.V) (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχ : χ.hom ∈ (EActY).actual)
    (hNr : CellNatural Y N R' X E (Y.cellLegRW χ)) (hNl : CellNatural Y N R' X E (Y.cellLegLW χ))
    (hA : (α_ (V.rH v) (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨cellWord Y N R' X E H⟩).inv ≫
        (V.wholeTurnedR B ξ v hH ▷ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb))) ≫
          RecordDatum.wordRd (lawsb) (legRWO Y N R' X E hK hO k χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl) =
      (V.rH v ◁ RecordDatum.wordRd (lawsb)
          (legRWO Y N R' X E hK hO k χ hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl)) ≫
        V.wholeTurnedR B ξ v hH)
    {s : (Rb).OMap [] (cellWord Y N R' X E H ++ cellWord Y N R' X E H)} (hs : (Rb).OBimod (lawsb) s)
    {Z K : Type} [Fintype Z] [Fintype K] (Yz : Z → Matrix (Rb).Reg (Rb).Reg ℂ)
    (Ec : (oneSlotPt S × Z) × K →
      Matrix (WordIdx (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H)) (WordIdx (Rb).letterDim []) ℂ)
    (hsS : (Rb).unitValC (lawsb) s = ∑ i, (FkP k i.1.1 * Yz i.1.2) ⊗ₖ Ec i)
    (BF : oneSlotPt S → oneSlotPt S → Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (BY : Z → Z → Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (hB : ∀ t z, RecordDatum.rightCutMat ((Rb).wordPassC (lawsb) [dW]) (FkP k t * Yz z) =
      ∑ q : oneSlotPt S × Z, (FkP k q.1 * Yz q.2) ⊗ₖ (BF q.1 t * BY q.2 z))
    {Wp : Type} [Fintype Wp] [DecidableEq Wp]
    (U : Matrix (WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true]) Wp ℂ)
    (Xs : oneSlotPt S × Z → Matrix Wp Wp ℂ) {c : ℂ} (hc : c ≠ 0)
    (hsl : ∀ q : oneSlotPt S × Z, PkP q.1 * ∑ i,
      ((BF q.1 i.1.1 * BY q.2 i.1.2) ⊗ₖ
        (Ec i ⊗ₖ
          (1 : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW]) (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)).submatrix
          (appendEquiv (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H) [(Rb).dual dW])
          (appendEquiv (Rb).letterDim [] [(Rb).dual dW])).submatrix
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim)
            (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]).symm)).trans
          (appendEquiv (Rb).letterDim [dW] ((cellWord Y N R' X E H ++ cellWord Y N R' X E H) ++ [(Rb).dual dW])))
        (appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])) = c • (U * Xs q * Uᴴ)) :
    RecordDatum.ChartCommL (RecordDatum.wordMatChart (lawsb) (V.wholeFusedLact B ξ v hH true))
      ((Rb).wordPassC (lawsb) (V.host v))
      (appendEquiv (Rb).letterDim (V.host v) [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true])
      (RecordDatum.pieceConj U (∑ q : oneSlotPt S × Z, (FkP k q.1 * Yz q.2) ⊗ₖ Xs q)) := by
  have hf := obimod_legRWO Y N R' X E hK hO k hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl hNr
  have hg := obimod_legLWO Y N R' X E hK hO k hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl hNl
  have hfg := unitValC_legsTwist_pins Y N R' X E hK hO k hχ (d := dW) (e := (Rb).dual dW)
    (x := cellWord Y N R' X E H) (y := cellWord Y N R' X E H) rfl rfl rfl rfl
    ((congrArg₂ (· ++ ·) (cellWord_tensor Y N R' X E (wT) H) (cellWord_tensor Y N R' X E H (wF))).trans
      (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF)))
    (cellWord_tensor Y N R' X E (wT) (wF))
  exact RecordDatum.RecordVacua.chartCommL_pieceConj_of_midAct_slices_smul B ξ v hH hs hf hg hA (fun t => FkP k t)
    (twistedPin_mul_twistedPin Y N R' X E k) Yz Ec hsS BF BY hB _ hfg U Xs hc hsl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
