module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The inputs of the whole turned laws from the laws of base data (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17.

The premises of the host of the cell have **turned base laws** (`RNatCell.BentCellPremises.TurnedBaseLaws`) when, at
every vacuum, the projection, the product, the passages of the host and the passages and charts of the two blocks are
the slot twists of base data, the braided-opposite product of the base host is `ξ` times a crossed product of
bimodule maps of the blocks, and the base turned actions on `d` and on `dᵛ` are modules for that crossed product.
They give the inputs of the whole turned laws (`RNatCell.BentCellPremises.wholeTurnedInputs_of_baseLaws`, through
`RecordVacua.wholeTurnedInputs_of_base`), and at the cell's own codes `rnatBentWholeTurnedInputs_of_base`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.dW_BW_etc

set_option hygiene false in
local notation "BLK" => [dW, (Rb).dual dW, dW, (Rb).dual dW]

include Np in
/-- **The turned base laws of the premises of the host** (Lemmas 13.27 and 15.17): at every
vacuum the data are the twists of base data whose braided-opposite product is `ξ` times a crossed product of the
blocks, for which the base turned actions on `d` and on `dᵛ` are modules. -/
def BentCellPremises.TurnedBaseLaws (B : BentCellPremises cell Np R' X E) : Prop :=
  ∃ (g : B.Cw.vacua.V → (Rb).Perms) (e₀ : (Rb).OMap B.Cw.host B.Cw.host)
    (mul₀ : (Rb).OMap (B.Cw.host ++ B.Cw.host) B.Cw.host)
    (pass₀ : ∀ c, (Rb).OMap (B.Cw.host ++ [c]) ([c] ++ B.Cw.host))
    (p₀ : Bool → (Rb).OMap (BLK ++ [dW]) ([dW] ++ BLK))
    (q₀ : Bool → (Rb).OMap (BLK ++ [(Rb).dual dW]) ([(Rb).dual dW] ++ BLK))
    (F₀ : Bool → (Rb).OMap BLK [(Rb).dual dW, dW]) (κ₀ : (Rb).OMap (BLK ++ BLK) (BLK ++ BLK))
    (m₁₀ m₂₀ : (Rb).OMap (BLK ++ BLK) BLK),
    (∀ v, B.Cw.vacua.e v = RecordDatum.otwist (lawsb) (g v) e₀) ∧
    (∀ v, B.Cw.vacua.mul v = RecordDatum.otwist (lawsb) (g v) mul₀) ∧
    (∀ v c, B.Cw.vacua.pass v c = RecordDatum.otwist (lawsb) (g v) (pass₀ c)) ∧
    (∀ v b, B.bp.passD v b = RecordDatum.otwist (lawsb) (g v) (p₀ b)) ∧
    (∀ v b, B.bp.passDv v b = RecordDatum.otwist (lawsb) (g v) (q₀ b)) ∧
    (∀ v b, B.bp.chart v b = RecordDatum.otwist (lawsb) (g v) (F₀ b)) ∧
    (Rb).LeftLinear e₀ ∧ (Rb).LeftLinear mul₀ ∧ (∀ b, (Rb).OBimod (lawsb) (p₀ b)) ∧
    (∀ b, (Rb).OBimod (lawsb) (q₀ b)) ∧ (∀ b, (Rb).OBimod (lawsb) (F₀ b)) ∧ (Rb).OBimod (lawsb) κ₀ ∧
    (Rb).OBimod (lawsb) m₁₀ ∧ (Rb).OBimod (lawsb) m₂₀ ∧
    RecordDatum.OCrossedHostLaw (lawsb) (a := BLK) (b := BLK) B.hH B.ξ e₀ mul₀ pass₀ κ₀ m₁₀ m₂₀ ∧
    RecordDatum.OLeftModLaw (lawsb) (RecordDatum.ocrossedMul (lawsb) κ₀ m₁₀ m₂₀)
      (RecordDatum.otensorAct (lawsb) (RecordDatum.baseTurnD (lawsb) dW B.bp.hdd (p₀ true) (F₀ true))
        (RecordDatum.baseTurnD (lawsb) dW B.bp.hdd (p₀ false) (F₀ false))) ∧
    RecordDatum.ORightModLaw (lawsb) (RecordDatum.ocrossedMul (lawsb) κ₀ m₁₀ m₂₀)
      (RecordDatum.otensorActR (lawsb) (RecordDatum.baseTurnDv (lawsb) dW B.bp.hdd (q₀ true) (F₀ true))
        (RecordDatum.baseTurnDv (lawsb) dW B.bp.hdd (q₀ false) (F₀ false)))

include Np in
/-- **The inputs of the whole turned laws from the turned base laws** (Lemmas 13.27 and 15.17). -/
theorem BentCellPremises.wholeTurnedInputs_of_baseLaws (B : BentCellPremises cell Np R' X E)
    (h : B.TurnedBaseLaws) : B.WholeTurnedInputs := by
  obtain ⟨g, e₀, mul₀, pass₀, p₀, q₀, F₀, κ₀, m₁₀, m₂₀, he, hm, hp, hpD, hpDv, hc, he₀, hm₀, hp₀, hq₀, hF₀, hκ₀,
    h₁₀, h₂₀, hN₀, hT₀, hT₀'⟩ := h
  intro v
  exact RecordDatum.RecordVacua.wholeTurnedInputs_of_base (RecordDatum.WireCell.record_laws B.hC) B.hbp B.ξ v B.hH
    (g v) (he v) (hm v) (hp v) (hpD v) (hpDv v) (hc v) he₀ hm₀ hp₀ hq₀ hF₀ hκ₀ h₁₀ h₂₀ hN₀ hT₀ hT₀'

end RNatCell

end Bent

/-! ### At the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.PremC_3

/-- **The turned base laws at the cell's own codes** (Lemmas 13.27 and 15.17): in the setting
of `RNatBentWholeTurnedInputs`, at the premises of the host of the cell
(`RNatCell.BentCellPremises.TurnedBaseLaws`). -/
def RNatBentTurnedBaseLaws : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
    hc).TurnedBaseLaws) (BIX)

/-- **The inputs of the whole turned laws at the cell's own codes from the turned base laws**
(Lemmas 13.27 and 15.17). -/
theorem rnatBentWholeTurnedInputs_of_base (h : RNatBentTurnedBaseLaws) : RNatBentWholeTurnedInputs := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀
  have h' := kapp% (@h) q P Rp D s C @hs finite roots pair inR inL S cell Lc L (@J) @hLc @hNc @hper Hz @hLz Cd
      k' R' X @hmem H HL LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat
      @Rr @rd @hδ @hc @hw @hc₀
  have r := RNatCell.BentCellPremises.wholeTurnedInputs_of_baseLaws _ h'
  kernel_exact r

end SymPlGH.Evaluation.Odd.Record
