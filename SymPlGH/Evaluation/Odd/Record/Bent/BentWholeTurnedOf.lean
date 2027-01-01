module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterLaws
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The module laws of the whole turned actions at the premises of the host from the laws of the blocks

Lemma 15.17 (the crossed product; one module law of the whole host serves every block, for the opposite and the
right trace).

At the premises of the host of the cell, at every vacuum, the braided-opposite product `rX ≫ rM` of its host, read
through the identification of the host word with the two blocks, is a scaled crossed product of the blocks, it
absorbs the projection of the vacuum on both sides, and the two blocks act on `d` and on `dᵛ` by their turned actions
as modules for that crossed product (`RNatCell.BentCellPremises.WholeTurnedInputs`). These give the module laws of
the whole turned actions (`RNatCell.BentCellPremises.wholeTurnedLaws_of_inputs`, from `wholeTurnedR_law` and
`wholeTurnedL_law`), and at the cell's own codes `rnatBentWholeTurnedLaws_of`.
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

include Np in
/-- **The inputs of the whole turned laws at a vacuum** (Lemma 15.17): the braided-opposite
product of the host of `v` is, through the identification of the host word with the two blocks, the crossed product
`crossedMul κ m₁ m₂` at the scale `ξ`; it absorbs the projection of `v` on both sides; and the two blocks act on `d`
by their turned left actions and on `dᵛ` by their turned right actions as modules for the crossed product. -/
def BentCellPremises.WholeTurnedInputsAt (B : BentCellPremises cell Np R' X E) (v : B.Cw.vacua.V)
    (κ : BW ⊗ BW ⟶ BW ⊗ BW) (m₁ m₂ : BW ⊗ BW ⟶ BW) : Prop :=
  B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v = ((HI v).hom ⊗ₘ (HI v).hom) ≫
      ((Ib).L.complexEmbedding B.ξ • Chains.crossedMul κ m₁ m₂) ≫ (HI v).inv ∧
    (B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v) ≫ B.Cw.vacua.rE v = B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v ∧
    (B.Cw.vacua.rE v ⊗ₘ B.Cw.vacua.rE v) ≫ B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v =
      B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v ∧
    (Chains.crossedMul κ m₁ m₂ ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫ TL v =
      (α_ _ _ _).hom ≫ (_ ◁ TL v) ≫ TL v ∧
    ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ Chains.crossedMul κ m₁ m₂) ≫ TR v =
      (α_ _ _ _).inv ≫ (TR v ▷ _) ≫ TR v

include Np in
/-- **The inputs of the whole turned laws at every vacuum** (Lemma 15.17). -/
def BentCellPremises.WholeTurnedInputs (B : BentCellPremises cell Np R' X E) : Prop :=
  ∀ v : B.Cw.vacua.V, ∃ (κ : BW ⊗ BW ⟶ BW ⊗ BW) (m₁ m₂ : BW ⊗ BW ⟶ BW), B.WholeTurnedInputsAt v κ m₁ m₂

include Np in
/-- **The module laws of the whole turned actions from the laws of the blocks** (Lemma 15.17). -/
theorem BentCellPremises.wholeTurnedLaws_of_inputs (B : BentCellPremises cell Np R' X E)
    (h : B.WholeTurnedInputs) : B.WholeTurnedLaws := fun v => by
  obtain ⟨κ, m₁, m₂, hN, hNe, he, hT, hT'⟩ := h v
  exact ⟨RecordDatum.RecordVacua.wholeTurnedR_law B.hbp v B.hH hN hNe he hT,
    RecordDatum.RecordVacua.wholeTurnedL_law B.hbp v B.hH hN hNe he hT'⟩

end RNatCell

end Bent

/-! ### At the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.PremC_3

/-- **The inputs of the whole turned laws at the cell's own codes** (Lemma 15.17): in the setting
of `RNatBentWholeTurnedLaws`, at the premises of the host of the cell
(`RNatCell.BentCellPremises.WholeTurnedInputs`). -/
def RNatBentWholeTurnedInputs : Prop :=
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
    hc).WholeTurnedInputs) (BIX)

/-- **The module laws of the whole turned actions at the cell's own codes from the laws of the blocks**
(Lemma 15.17). -/
theorem rnatBentWholeTurnedLaws_of (h : RNatBentWholeTurnedInputs) : RNatBentWholeTurnedLaws := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀
  have h' := kapp% (@h) q P Rp D s C @hs finite roots pair inR inL S cell Lc L (@J) @hLc @hNc @hper Hz @hLz Cd
      k' R' X @hmem H HL LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat
      @Rr @rd @hδ @hc @hw @hc₀
  have r := RNatCell.BentCellPremises.wholeTurnedLaws_of_inputs _ h'
  kernel_exact r

end SymPlGH.Evaluation.Odd.Record
