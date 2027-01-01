module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireVPassTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Every vacuum of the host of the cell passes the passages of the blocks of every vacuum (Lemma 15.16)

Lemmas 15.16 and 15.17 (the braid relation of the passages of the vacua
through the letters), Lemmas 13.27 and 15.17.

At the host of the cell of the whole host at the positions of a slot orbit, with the passages of the blocks of each
vacuum through `d = W` and `dᵛ = Wᵛ` the slot twists of the realized block passages (`RNatCell.bentPassD`,
`RNatCell.bentPassDv`):

* `RNatCell.vpasses_bentPassD`, `RNatCell.vpasses_bentPassDv`: **every vacuum `w` passes the passages of the blocks
  of every vacuum `p`**, from the naturality of the base cable for every slot twist of the realized block passages;
* `RNatCell.blockChartBent`, `RNatCell.obimod_bentChart`, `RNatCell.vpasses_bentChart`: the slot twists of the realized
  charts of the blocks into the middle pair, bimodule maps passed by every vacuum;
* `RNatCell.cellBentLetterActs`: the passages and the charts of the blocks as the block data of the host of the cell;
  `RNatCell.cellBentLetterActs_obimod`, `RNatCell.cellBentLetterActs_passes`: they are bimodule maps passed by every
  vacuum.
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

open scoped Notation.Cc_CV


/-- **Every vacuum of the host of the cell passes the passage of the block `b` of every vacuum through `d = W`**
(Lemma 15.16), when the passage of the block is natural for the passages of the extra words. -/
theorem vpasses_bentPassD (b : Bool) (hNB : CellNatural Y N R' X E (blockPassMap Y b true)) (w p : O.V) :
    (CV).VPasses w (RecordDatum.wordRd (lawsb) (bentPassD Y N R' X E hK hO O p b)) := by
  have a := cellWireCell_vpasses_mapAt Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z
    dB root slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj
    (obimod_cellBlockPass Y N R' X E hK hO b true hNB)
    (natW_otwist_cellBlockPass Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe b true hNB) w p
  exact a

/-- **Every vacuum of the host of the cell passes the passage of the block `b` of every vacuum through `dᵛ = Wᵛ`**
(Lemma 15.16), when the passage of the block is natural for the passages of the extra words. -/
theorem vpasses_bentPassDv (b : Bool) (hNB : CellNatural Y N R' X E (blockPassMap Y b false)) (w p : O.V) :
    (CV).VPasses w (RecordDatum.wordRd (lawsb) (bentPassDv Y N R' X E hK hO O p b)) := by
  have a := cellWireCell_vpasses_mapAt Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z
    dB root slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj
    (obimod_cellBlockPass Y N R' X E hK hO b false hNB)
    (natW_otwist_cellBlockPass Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe b false hNB) w p
  exact a

/-- **The realized chart of the block `b` into the middle pair `[dᵛ, d]`, read at the bent datum** (`d` the dual wire
letter of the datum). -/
abbrev blockChartBent₀ (b : Bool) :
    (Rb).OMap [RecordDatum.wireDual, RecordDatum.wire, RecordDatum.wireDual, RecordDatum.wire]
      [RecordDatum.wire, RecordDatum.wireDual] :=
  cellChartRec Y N R' X E hK hO b

/-- **The chart of the block `b` of the host of the vacuum `p`**: the slot twist of the realized chart by the
permutation carrying the base to `p` (the field `chart`, as the passages of `p`). -/
abbrev blockChartBent (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool) :=
  O.mapAt (lawsb) (blockChartBent₀ Y N R' X E hK hO b) p

/-- **The realized chart of a block is an opened bimodule map** when the chart is natural. -/
theorem obimod_bentChart (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool)
    (hNC : CellNatural Y N R' X E (cellChart Y b)) :
    (Rb).OBimod (lawsb) (blockChartBent Y N R' X E hK hO O p b) := by
  have a := obimod_toBend N R' X E (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC)
  exact RecordDatum.obimod_otwist (lawsb) _ a

/-- **Every vacuum of the host of the cell passes the chart of the block `b` of every vacuum** (Lemma 15.16), when
the chart is natural and its slot twists are natural for the base cable. -/
theorem vpasses_bentChart (b : Bool) (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hnat : ∀ k : (Rn).Perms, RecordDatum.CabNat (laws := RLaws) (h := (⟨hW⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO (KW)))
      (fun c => RecordDatum.wordRd (RLaws) (cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (cellChartRec Y N R' X E hK hO b)))) (w p : O.V) :
    (CV).VPasses w (RecordDatum.wordRd (lawsb) (blockChartBent Y N R' X E hK hO O p b)) := by
  have a := cellWireCell_vpasses_mapAt Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z
    dB root slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC) hnat w p
  exact a

/-- **The passages and the charts of the blocks of the host of the cell** (Lemma 15.17): at each position the
slot twists of the realized passages of the blocks through `d = W` and `dᵛ = Wᵛ` and of their realized charts into
the middle pair; the actions are the caps of the middle pair after the charts. -/
def cellBentLetterActs :
    (CV).BlockLetterActs (RecordDatum.wireDual (R := X.fusedDatum E) : Fin (Rb).letters) where
  passD p b := bentPassD Y N R' X E hK hO O p b
  passDv p b := bentPassDv Y N R' X E hK hO O p b
  chart p b := blockChartBent Y N R' X E hK hO O p b
  hdd := rfl

/-- **The block data of the host of the cell are bimodule maps**, when the passages of the blocks and their charts
are natural for the passages of the extra words. -/
theorem cellBentLetterActs_obimod (hNB : ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b)) :
    (cellBentLetterActs Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root slotInc
      slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).Obimod where
  passD p b := obimod_bentPassD Y N R' X E hK hO O p b (hNB b true)
  passDv p b := obimod_bentPassDv Y N R' X E hK hO O p b (hNB b false)
  chart p b := obimod_bentChart Y N R' X E hK hO O p b (hNC b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
