module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPassLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedRealize
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCouponsFusedPins
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The whole turned actions of the host of the cell on `d ⊗ dᵛ` read on pins at the block data of the host
(Lemma 15.17)

Lemma 15.17 and Section 15 (an old passage can move the points).

At the wire cell of the host of the cell (`cellWireCell`) with the block data of its host (`cellBentLetterActs`: the
slot twists by the shift of each position of the realized passages and charts of the blocks), the chart of the whole
turned left action at every position is `∑_s R'(α_(shift v) K p_s) ⊗ ξ P_s`, with `P_s` the pinned readings of the
single cell map `cellWholeLactT e` for the projection `e` of the whole host code
(`RNatCell.cellWireCell_wholeFusedLact_pins`); likewise the right action
(`RNatCell.cellWireCell_wholeFusedRact_pins`), when the datum with the wire has pivotal bends.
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
open SymPlGH.Evaluation.Symmetric (sepMorW)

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.HostY Notation.KW Notation.PW

variable (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.hW

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y (PW) b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)


variable (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW)))
  (hNm : CellNatural Y N R' X E (CellWordCode.muOf (KW))) (hNu : CellNatural Y N R' X E (CellWordCode.uOf (KW)))
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E (HostY).obj)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO (KW)) (cellHostMul Y N R' X E hK hO (KW))
    (cellHostUnit Y N R' X E hK hO (KW)) (cellWireCross₀ Y N R' X E hK hO (KW) (PW) UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO (KW)) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO (KW)) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO (KW)) =
    cellHostMul Y N R' X E hK hO (KW))
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

open scoped Notation.Cc_CV Notation.dW_2 Notation.BLA

/-- **The chart of the whole turned left action of the host of the cell is pinned** (Lemma 15.17): at every position `v`
of the wire cell of the host, with the block data of the host, the chart is `∑_s R'(α_(shift v) K p_s) ⊗ ξ P_s`, `P_s`
the pinned readings of `cellWholeLactT` at the projection of the host code. -/
theorem cellWireCell_wholeFusedLact_pins (hNB : ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b)) (hpiv : (Rn).PivotalBends') (v : O.V) (ξ : X.L.K)
    (hH : (CV).host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hu : (CV).host v ++ [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      cellWord Y N R' X E ((blockWord Y true ⊗ blockWord Y false) ⊗ (wireListWord Y [true] ⊗ wireListWord Y [false])))
    (hv : [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      cellWord Y N R' X E (wireListWord Y [true] ⊗ wireListWord Y [false])) :
    RecordDatum.wordMatChart (lawsb) (RecordDatum.RecordVacua.wholeFusedLact (BLA) ξ v hH true) =
      ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι) (((Rb).slotAction (O.shift v)).map X.L.complexEmbedding *ᵥ
          fun t => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) ⊗ₖ
        (X.L.complexEmbedding ξ • ((Matrix.of fun z y =>
            pairReadAll Y (cellWholeLactT Y (CellWordCode.eOf (KW))) (s, z) (s, y)).submatrix
          (cellWordEquiv Y N R' X E (wireListWord Y [true] ⊗ wireListWord Y [false]))
          (cellWordEquiv Y N R' X E ((blockWord Y true ⊗ blockWord Y false) ⊗
            (wireListWord Y [true] ⊗ wireListWord Y [false])))).submatrix
            (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv))
            (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu))) := by
  have hcup := cupWire_actual Y
  have heK := CellWordCode.he (KW)
  have hB := cellBentLetterActs_obimod Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root
    slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hNB hNC
  have a := RecordDatum.RecordVacua.wordMatChart_wholeFusedLact_pins_withCoupons (RLaws) (CV) (BLA) hB ξ
    (O.shift v) v hH
    (fun b => cellBlockPass Y N R' X E hK hO b true) (fun b => cellChartRec Y N R' X E hK hO b) (fun _ => rfl)
    (fun _ => rfl) (cellHostE Y N R' X E hK hO (KW)) rfl (by rw [hH]; rfl) rfl rfl
    (cellWord_tensor Y N R' X E (blockWord Y true ⊗ blockWord Y false) (wireListWord Y [true])).symm
    (realNat Y N R' X E hK hO (cellSideRU Y) (cellSideRU_actual Y hcup))
    (heq_realNat_cellSideRU_base Y N R' X E hK hO hcup hpiv)
    (realNat Y N R' X E hK hO (CellWordCode.eOf (KW)) heK) HEq.rfl
    (realNat Y N R' X E hK hO (cellWholeLactT Y (CellWordCode.eOf (KW))) (cellWholeLactT_actual Y hcup heK))
    (heq_realNat_cellWholeLactT Y N R' X E hK hO hcup heK) (realize_hm N R' X E) _ _
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X E hK hO (cellWholeLactT_actual Y hcup heK)) hu hv
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
