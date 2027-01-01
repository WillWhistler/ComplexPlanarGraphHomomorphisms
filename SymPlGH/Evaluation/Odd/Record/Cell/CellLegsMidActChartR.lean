module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegCommRealizeR
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedMidActPinsR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor of a slot piece against the whole turned right action (Lemma 15.17)

Lemma 15.17.

The mirror of the left law. The commutation with the chart of a right action does not see a nonzero scale
(`RecordDatum.chartCommR_of_smul`), so the right hM assembly holds with the slice identity up to a scale
(`RecordDatum.RecordVacua.chartCommR_pieceConj_of_midAct_slices_smul`). For a chart `χ : H → W Wᵛ` of the cell the
twisted realized left leg `g : y dᵛ → dᵛ` (`RNatCell.legLWO`) is the twisted realization of the left leg on `dᵛ`
(`RNatCell.legLWO_eq_twistedLegL`), so the whole turned right action of vacua with realized block data commutes with
it (`RNatCell.wholeTurnedL_legComm_legLWO`). With the same slice identity as the left law, the pinned
comparison-code factor commutes with the chart of the whole turned right action
(`RNatCell.chartCommR_legsMidAct_of_slices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section Scale

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

/-- **The right chart of an action is linear in the chart.** -/
theorem chartRightW_smul (e : HV ≃ V × Y) (c : ℂ) (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) :
    chartRightW e (c • X) = c • chartRightW (R := R) e X := by
  unfold chartRightW
  rw [Matrix.smul_kronecker]
  rfl

/-- **The commutation with the chart of a right action does not see a nonzero scale of the chart.** -/
theorem chartCommR_of_smul {Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ} {e : HV ≃ V × Y}
    {X : Matrix (R.Reg × V) (R.Reg × V) ℂ} {c : ℂ} (hc : c ≠ 0) (hX : ChartCommR Wc e (c • X)) :
    ChartCommR Wc e X := by
  unfold ChartCommR at *
  rw [chartRightW_smul, Matrix.mul_smul, Matrix.smul_mul] at hX
  exact smul_right_injective _ hc hX

end Scale

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}
  {d : Fin R.letters}

/-- **A factor of a slot piece commutes with the whole turned right action when its slices are a common nonzero
multiple of those of a pinned middle action** (Lemma 15.17): as
`chartCommR_pieceConj_of_midAct_slices`, with the slice identity `P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = c U X_(t z) U†` for
one `c ≠ 0`. -/
theorem chartCommR_pieceConj_of_midAct_slices_smul (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {x y : List (Fin R.letters)}
    {s : R.OMap [] (x ++ y)} {f : R.OMap ([d] ++ x) [d]} {g : R.OMap (y ++ [R.dual d]) [R.dual d]}
    (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hA : (α_ (⟨y⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        ((⟨y⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH) ≫ wordRd laws g =
      (wordRd laws g ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH)
    {T Z K : Type} [Fintype T] [DecidableEq T] [Fintype Z] [Fintype K] (F : T → Matrix R.Reg R.Reg ℂ)
    (horth : ∀ t t', F t * F t' = if t = t' then F t else 0) (Y : Z → Matrix R.Reg R.Reg ℂ)
    (E : (T × Z) × K → Matrix (WordIdx R.letterDim (x ++ y)) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, (F i.1.1 * Y i.1.2) ⊗ₖ E i)
    (BF : T → T → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (BY : Z → Z → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hB : ∀ t z, rightCutMat (R.wordPassC laws [d]) (F t * Y z) =
      ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (BF q.1 t * BY q.2 z))
    (P : T → Matrix (WordIdx R.letterDim ([d] ++ [R.dual d]))
      (WordIdx R.letterDim (([d] ++ x) ++ (y ++ [R.dual d]))) ℂ)
    (hfg : R.unitValC laws (otensor laws f g) = ∑ t, F t ⊗ₖ P t) {Wp : Type} [Fintype Wp] [DecidableEq Wp]
    (U : Matrix (WordIdx R.letterDim [fusedX R d true, fusedY R d true]) Wp ℂ) (Xs : T × Z → Matrix Wp Wp ℂ)
    {c : ℂ} (hc : c ≠ 0)
    (hsl : ∀ q : T × Z, P q.1 * ∑ i,
      ((BF q.1 i.1.1 * BY q.2 i.1.2) ⊗ₖ
        (E i ⊗ₖ (1 : Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)).submatrix
          (appendEquiv R.letterDim (x ++ y) [R.dual d]) (appendEquiv R.letterDim [] [R.dual d])).submatrix
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (midIns_word [d] x y [R.dual d]).symm)).trans
          (appendEquiv R.letterDim [d] ((x ++ y) ++ [R.dual d])))
        (appendEquiv R.letterDim [d] ([] ++ [R.dual d])) = c • (U * Xs q * Uᴴ)) :
    ChartCommR (wordMatChart laws (wholeFusedRact B ξ v hH true))
      (appendEquiv R.letterDim [fusedX R d true, fusedY R d true] (X.host v))
      (pieceConj U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ Xs q)) := by
  have h := chartCommR_pieceConj_of_midAct_slices B ξ v hH hs hf hg hA F horth Y E hsS BF BY hB P hfg U
    (fun q => c • Xs q) (fun q => (hsl q).trans (by rw [Matrix.mul_smul, Matrix.smul_mul]))
  refine chartCommR_of_smul hc ?_
  have e : pieceConj U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (c • Xs q)) =
      c • pieceConj (R := R) U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ Xs q) := by
    simp only [pieceConj, Matrix.kronecker_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [← e]
  exact h

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record


namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.LObjY Notation.EActY Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.Cfc
  Notation.dW_2 Notation.HB Notation.wT Notation.wF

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

/-- **The twisted realized left leg on `dᵛ` is the twisted realization of the left leg.** -/
theorem legLWO_eq_twistedLegL (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) :
    legLWO Y N R' X E hK hO k χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl =
      twistedLegL Y N R' X E hK hO k (Y.cellLegLW χ) (cellLegLW_actual Y hχ) := by
  unfold legLWO twistedLegL
  exact (RecordDatum.otwist_ocast _ k _ _ _).symm

/-- **The right leg law for the twisted realized left leg of a chart** (Lemma 15.17). -/
theorem wholeTurnedL_legComm_legLWO (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passDv v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b false))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    (hpt : (Rn).OBimod (RLaws) (cellBlockPass Y N R' X E hK hO true false))
    (hct : (Rn).OBimod (RLaws) (cellChartRec Y N R' X E hK hO true))
    (hef : (Rn).OBimod (RLaws) (cellBlockE Y N R' X E hK hO false))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocksL χ)
    (hχ : χ.hom ∈ (EActY).actual) (hNl : CellNatural Y N R' X E (Y.cellLegLW χ)) :
    (α_ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩ (V.rH v)).hom ≫
        ((⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ◁ V.wholeTurnedL B ξ v hH) ≫
          RecordDatum.wordRd (lawsb)
            (legLWO Y N R' X E hK hO k χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) =
      (RecordDatum.wordRd (lawsb)
          (legLWO Y N R' X E hK hO k χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) ▷ V.rH v) ≫
        V.wholeTurnedL B ξ v hH := by
  rw [legLWO_eq_twistedLegL]
  exact wholeTurnedL_legComm_realNat Y N R' X E hK hO hpiv V B hB k v ξ hH hP hF hpt hct hef he he₀ hE χ hχc
    (cellLegLW_actual Y hχ) hNl

/-- **The pinned comparison-code factor commutes with the whole turned right action from the slices of the middle
action of the moved legs** (Lemma 15.17): as `chartCommL_legsMidAct_of_slices`, with the whole
turned right action commuting with the twisted realized left leg `g` (the right leg law) in place of the left one. -/
theorem chartCommR_legsMidAct_of_slices (V : RecordDatum.RecordVacua (lawsb)) (B : V.BlockLetterActs dW) (ξ : X.L.K)
    (v : V.V) (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχ : χ.hom ∈ (EActY).actual)
    (hNr : CellNatural Y N R' X E (Y.cellLegRW χ)) (hNl : CellNatural Y N R' X E (Y.cellLegLW χ))
    (hA : (α_ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩ (V.rH v)).hom ≫
        ((⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ◁ V.wholeTurnedL B ξ v hH) ≫
          RecordDatum.wordRd (lawsb)
            (legLWO Y N R' X E hK hO k χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) =
      (RecordDatum.wordRd (lawsb)
          (legLWO Y N R' X E hK hO k χ hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl) ▷ V.rH v) ≫
        V.wholeTurnedL B ξ v hH)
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
    RecordDatum.ChartCommR (RecordDatum.wordMatChart (lawsb) (V.wholeFusedRact B ξ v hH true))
      (appendEquiv (Rb).letterDim [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] (V.host v))
      (RecordDatum.pieceConj U (∑ q : oneSlotPt S × Z, (FkP k q.1 * Yz q.2) ⊗ₖ Xs q)) := by
  have hf := obimod_legRWO Y N R' X E hK hO k hχ (d := dW) (x := cellWord Y N R' X E H) rfl rfl hNr
  have hg := obimod_legLWO Y N R' X E hK hO k hχ (e := (Rb).dual dW) (y := cellWord Y N R' X E H) rfl rfl hNl
  have hfg := unitValC_legsTwist_pins Y N R' X E hK hO k hχ (d := dW) (e := (Rb).dual dW)
    (x := cellWord Y N R' X E H) (y := cellWord Y N R' X E H) rfl rfl rfl rfl
    ((congrArg₂ (· ++ ·) (cellWord_tensor Y N R' X E (wT) H) (cellWord_tensor Y N R' X E H (wF))).trans
      (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF)))
    (cellWord_tensor Y N R' X E (wT) (wF))
  exact RecordDatum.RecordVacua.chartCommR_pieceConj_of_midAct_slices_smul B ξ v hH hs hf hg hA (fun t => FkP k t)
    (twistedPin_mul_twistedPin Y N R' X E k) Yz Ec hsS BF BY hB _ hfg U Xs hc hsl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
